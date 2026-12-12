import Std

/-!
# 条件、例外、行為の三値評価

`some true` は真、`some false` は偽、`none` は不明。条件中の原子は外部から
真偽を与える名前であり、文字列から事実や法解釈を推論しない。強クリーネ論理では
偽と不明の連言は偽、真と不明の選言は真となる。既知の値は、矛盾しない情報を
追加しても変化しない。逆に、全補完で真となる式でも三値評価では不明になり得る。

規範の種類、主体、効果の対応付けは入力。履行の判定は義務と禁止だけに限定する。
規範の優先関係、例外の網羅性、相互参照の解決、主体・行為の実質的な同一性、
原文からの変換の妥当性はこのモジュールの証明対象に含まれない。
-/

namespace RoppoLean.Norm

inductive Formula where
  | atom (key : String)
  | top
  | and (a b : Formula)
  | or (a b : Formula)
  | neg (a : Formula)
  deriving Repr, Inhabited, DecidableEq

inductive Mode where
  | duty | ban | permission | power | right | effort | deem | definition | apply
  | exclusion | delegation | sanction | commencement | repeal | declaration
  deriving Repr, DecidableEq

structure Rule where
  guard : Formula
  exceptWhen : Formula
  mode : Mode
  actor : String
  effect : String
  deriving Repr

/-- 三値の否定。 -/
def kNot (v : Option Bool) : Option Bool := v.map Bool.not

/-- 偽が一つでもあれば偽。両方が真のときだけ真。 -/
def kAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def kOr (a b : Option Bool) : Option Bool := kNot (kAnd (kNot a) (kNot b))

def Formula.eval (f : Formula) (facts : String → Option Bool) : Option Bool :=
  match f with
  | .atom key => facts key
  | .top => some true
  | .and a b => kAnd (a.eval facts) (b.eval facts)
  | .or a b => kOr (a.eval facts) (b.eval facts)
  | .neg a => kNot (a.eval facts)

/-- 各原子の真偽が定まっている場合の通常の命題論理。 -/
def Formula.holds (f : Formula) (facts : String → Bool) : Prop :=
  match f with
  | .atom key => facts key = true
  | .top => True
  | .and a b => a.holds facts ∧ b.holds facts
  | .or a b => a.holds facts ∨ b.holds facts
  | .neg a => ¬ a.holds facts

/-- 有効条件は「条件を満たし、かつ例外に該当しない」。例外なしは `.neg .top`。 -/
def Rule.condition (r : Rule) : Formula := .and r.guard (.neg r.exceptWhen)

def Rule.active (r : Rule) (facts : String → Option Bool) : Option Bool :=
  r.condition.eval facts

/-- 義務は「有効なら行為あり」、禁止は「有効なら行為なし」という含意で評価。
無効なときは違反なし。その他の種類では履行の概念を与えず `none` を返す。 -/
def Rule.compliant (r : Rule) (facts : String → Option Bool)
    (performed : Option Bool) : Option Bool :=
  match r.mode with
  | .duty => kOr (kNot (r.active facts)) performed
  | .ban => kOr (kNot (r.active facts)) (kNot performed)
  | _ => none

/-! ## 情報の追加 -/

/-- 既知の結果を変更せず、不明のまま残すか、値を補う。 -/
def Preserves (before after : Option Bool) : Prop := before = none ∨ before = after

def Extends (base more : String → Option Bool) : Prop :=
  ∀ k, Preserves (base k) (more k)

def total (facts : String → Bool) (key : String) : Option Bool := some (facts key)

theorem Preserves.known {a b : Option Bool} {v : Bool} (h : Preserves a b)
    (hv : a = some v) : b = some v := by
  rcases h with h | h
  · simp [h] at hv
  · exact h.symm.trans hv

theorem Preserves.neg {a b : Option Bool} (h : Preserves a b) :
    Preserves (kNot a) (kNot b) := by
  rcases h with h | h
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (congrArg kNot h)

theorem Preserves.conj {a b a' b' : Option Bool}
    (ha : Preserves a a') (hb : Preserves b b') :
    Preserves (kAnd a b) (kAnd a' b') := by
  rcases ha with h | h <;> rcases hb with k | k <;> rw [h, k]
  · exact Or.inl rfl
  · rcases a' with _ | (_ | _) <;> rcases b' with _ | (_ | _) <;> simp [Preserves, kAnd]
  · rcases a' with _ | (_ | _) <;> rcases b' with _ | (_ | _) <;> simp [Preserves, kAnd]
  · exact Or.inr rfl

theorem Preserves.disj {a b a' b' : Option Bool}
    (ha : Preserves a a') (hb : Preserves b b') :
    Preserves (kOr a b) (kOr a' b') :=
  (ha.neg.conj hb.neg).neg

theorem Formula.eval_mono (f : Formula) {base more : String → Option Bool}
    (h : Extends base more) : Preserves (f.eval base) (f.eval more) := by
  induction f with
  | atom key => exact h key
  | top => exact Or.inr rfl
  | and _ _ ha hb => exact ha.conj hb
  | or _ _ ha hb => exact ha.disj hb
  | neg _ ha => exact ha.neg

theorem Rule.active_mono (r : Rule) {base more : String → Option Bool}
    (h : Extends base more) : Preserves (r.active base) (r.active more) :=
  r.condition.eval_mono h

theorem Rule.compliant_mono (r : Rule) {base more : String → Option Bool}
    {a b : Option Bool} (h : Extends base more) (hp : Preserves a b) :
    Preserves (r.compliant base a) (r.compliant more b) := by
  unfold compliant
  cases r.mode
  · exact (r.active_mono h).neg.disj hp
  · exact (r.active_mono h).neg.disj hp.neg
  all_goals exact Or.inr rfl

/-! ## 全ての事実が既知の場合と、既知の事実に矛盾しない補完 -/

/-- どの部分評価にも全補完が存在する。不明値を真または偽のどちらで補ってもよい。 -/
theorem has_completion (base : String → Option Bool) (fallback : Bool) :
    Extends base (total (fun k => (base k).getD fallback)) := by
  intro k
  cases h : base k <;> simp [Preserves, total, h]

private def Formula.truth (f : Formula) (facts : String → Bool) : Bool :=
  match f with
  | .atom key => facts key
  | .top => true
  | .and a b => a.truth facts && b.truth facts
  | .or a b => a.truth facts || b.truth facts
  | .neg a => !(a.truth facts)

private theorem Formula.eval_total (f : Formula) (facts : String → Bool) :
    f.eval (total facts) = some (f.truth facts) := by
  induction f with
  | atom _ | top => rfl
  | and a b ha hb | or a b ha hb =>
    simp only [eval, truth, ha, hb]
    cases a.truth facts <;> cases b.truth facts <;> rfl
  | neg a ha =>
    simp only [eval, truth, ha]
    cases a.truth facts <;> rfl

private theorem Formula.truth_iff (f : Formula) (facts : String → Bool) :
    f.truth facts = true ↔ f.holds facts := by
  induction f with
  | atom _ => rfl
  | top => simp [truth, holds]
  | and _ _ ha hb | or _ _ ha hb => simp [truth, holds, ha, hb]
  | neg _ ha => simp [truth, holds, ← ha]

theorem Formula.eval_true_iff (f : Formula) (facts : String → Bool) :
    f.eval (total facts) = some true ↔ f.holds facts := by
  simp [eval_total, truth_iff]

theorem Formula.eval_false_iff (f : Formula) (facts : String → Bool) :
    f.eval (total facts) = some false ↔ ¬ f.holds facts := by
  simp [eval_total, ← truth_iff]

/-- 既知の評価結果は、すべての整合的な補完による通常の真偽と一致する。 -/
theorem Formula.sound (f : Formula) {base : String → Option Bool} {facts : String → Bool}
    {v : Bool} (hv : f.eval base = some v) (h : Extends base (total facts)) :
    f.holds facts ↔ v = true := by
  rw [← f.eval_true_iff, (f.eval_mono h).known hv]
  simp

/-! ## 例外と履行 -/

theorem Rule.active_iff (r : Rule) (facts : String → Option Bool) :
    r.active facts = some true ↔
      r.guard.eval facts = some true ∧ r.exceptWhen.eval facts = some false := by
  simp only [active, condition, Formula.eval]
  rcases r.guard.eval facts with _ | (_ | _) <;>
    rcases r.exceptWhen.eval facts with _ | (_ | _) <;> decide

theorem Rule.inactive_iff (r : Rule) (facts : String → Option Bool) :
    r.active facts = some false ↔
      r.guard.eval facts = some false ∨ r.exceptWhen.eval facts = some true := by
  simp only [active, condition, Formula.eval]
  rcases r.guard.eval facts with _ | (_ | _) <;>
    rcases r.exceptWhen.eval facts with _ | (_ | _) <;> decide

theorem Rule.active_sound (r : Rule) {base : String → Option Bool} {facts : String → Bool}
    {v : Bool} (hv : r.active base = some v) (h : Extends base (total facts)) :
    (r.guard.holds facts ∧ ¬ r.exceptWhen.holds facts) ↔ v = true :=
  r.condition.sound hv h

theorem Rule.duty_violation_iff (r : Rule) (facts : String → Option Bool)
    (performed : Option Bool) (hd : r.mode = .duty) :
    r.compliant facts performed = some false ↔
      r.active facts = some true ∧ performed = some false := by
  simp only [compliant, hd]
  rcases r.active facts with _ | (_ | _) <;> rcases performed with _ | (_ | _) <;> decide

theorem Rule.ban_violation_iff (r : Rule) (facts : String → Option Bool)
    (performed : Option Bool) (hb : r.mode = .ban) :
    r.compliant facts performed = some false ↔
      r.active facts = some true ∧ performed = some true := by
  simp only [compliant, hb]
  rcases r.active facts with _ | (_ | _) <;> rcases performed with _ | (_ | _) <;> decide

theorem Rule.other_mode (r : Rule) (facts : String → Option Bool) (performed : Option Bool)
    (hd : r.mode ≠ .duty) (hb : r.mode ≠ .ban) : r.compliant facts performed = none := by
  unfold compliant
  cases h : r.mode <;> simp_all

/-- 文字列が同じ主体・行為への義務と禁止が同時に有効な場合の形式的な衝突。
実際の法令間に矛盾があると結論するには、同一性や優先関係等の追加検討が必要。 -/
def Rule.conflict (d b : Rule) (facts : String → Option Bool) : Prop :=
  d.mode = .duty ∧ b.mode = .ban ∧ d.actor = b.actor ∧ d.effect = b.effect ∧
  d.active facts = some true ∧ b.active facts = some true

theorem Rule.conflict_mono {d b : Rule} {base more : String → Option Bool}
    (hc : d.conflict b base) (h : Extends base more) : d.conflict b more := by
  obtain ⟨hd, hb, ha, he, hda, hba⟩ := hc
  exact ⟨hd, hb, ha, he, (d.active_mono h).known hda, (b.active_mono h).known hba⟩

/-- 同一の行為をしたかどうかが確定すれば、衝突する二規範の少なくとも一方に違反。 -/
theorem Rule.conflict_unavoidable {d b : Rule} {facts : String → Option Bool}
    (hc : d.conflict b facts) (performed : Bool) :
    d.compliant facts (some performed) = some false ∨
      b.compliant facts (some performed) = some false := by
  obtain ⟨hd, hb, _, _, hda, hba⟩ := hc
  rw [d.duty_violation_iff _ _ hd, b.ban_violation_iff _ _ hb]
  cases performed <;> simp [hda, hba]

/-! 三値評価の限界と、既知の例外・未知の例外の違い。 -/

example : (Formula.or (.atom "A") (.neg (.atom "A"))).eval (fun _ => none) = none := rfl
example (f : String → Bool) :
    (Formula.or (.atom "A") (.neg (.atom "A"))).holds f := by
  simp only [Formula.holds]
  exact Classical.em _

example : (Rule.mk (.atom "A") .top .duty "X" "Y").active (fun _ => none) = some false := rfl
example : (Rule.mk .top (.atom "B") .duty "X" "Y").compliant (fun _ => none)
    (some false) = none := rfl
example : (Rule.mk .top (.neg .top) .permission "X" "Y").compliant (fun _ => none)
    (some false) = none := rfl

end RoppoLean.Norm
