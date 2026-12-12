import Std

/-!
# 附則の施行期日

「公布の日から施行する」「指定された暦日から施行する」の二形式について、
照会日が起点に達したかを判定する。比較単位は日。時刻、経過措置、廃止・失効、
個別の事件への適用や、既に公布されたかどうかは別の条件である。
改正法の附則なら、公布日はその改正法の公布日を指す。
-/

namespace RoppoLean.Commencement

inductive Trigger where
  | publication
  | fixed (day : Nat)
  deriving Repr, DecidableEq

def start (t : Trigger) (promulgated : Nat) : Nat :=
  match t with
  | .publication => promulgated
  | .fixed day => day

def reached (t : Trigger) (promulgated query : Nat) : Prop :=
  start t promulgated ≤ query

instance (t : Trigger) (promulgated query : Nat) : Decidable (reached t promulgated query) :=
  inferInstanceAs (Decidable (start t promulgated ≤ query))

@[simp] theorem publication_iff (pub q : Nat) : reached .publication pub q ↔ pub ≤ q :=
  Iff.rfl

@[simp] theorem fixed_iff (d pub q : Nat) : reached (.fixed d) pub q ↔ d ≤ q :=
  Iff.rfl

/-- いったん起点に達したという事実は照会日を進めても変わらない。 -/
theorem reached_mono {t : Trigger} {pub q q' : Nat}
    (h : reached t pub q) (hle : q ≤ q') : reached t pub q' :=
  Nat.le_trans h hle

/-- 起点は条件を満たす最初の日であり、当日を含む。 -/
theorem start_minimal (t : Trigger) (pub : Nat) :
    reached t pub (start t pub) ∧ ∀ q, reached t pub q → start t pub ≤ q :=
  ⟨Nat.le_refl _, fun _ h => h⟩

theorem before_start (t : Trigger) (pub q : Nat) :
    ¬ reached t pub q ↔ q < start t pub :=
  Nat.not_le

/-- 二つの起点が同じことと、すべての照会日で同じ判定を返すことは同値。 -/
theorem same_threshold_iff (s t : Trigger) (p₁ p₂ : Nat) :
    (∀ q, reached s p₁ q ↔ reached t p₂ q) ↔ start s p₁ = start t p₂ := by
  constructor
  · intro h
    exact Nat.le_antisymm ((h _).mpr (start_minimal t p₂).1)
      ((h _).mp (start_minimal s p₁).1)
  · intro h q
    unfold reached
    rw [h]

/-- 公布日が閉区間内とだけ判明している場合。照会日が最も遅い候補日以降なら確実に起点に達している。 -/
theorem publication_certain_iff {early late : Nat} (hne : early ≤ late) (q : Nat) :
    (∀ pub, early ≤ pub → pub ≤ late → reached .publication pub q) ↔ late ≤ q :=
  ⟨fun h => h late hne (Nat.le_refl _), fun h _ _ hle => Nat.le_trans hle h⟩

/-- 公布日候補の少なくとも一つについて起点に達している条件。 -/
theorem publication_possible_iff (early late q : Nat) :
    (∃ pub, early ≤ pub ∧ pub ≤ late ∧ reached .publication pub q) ↔
      early ≤ late ∧ early ≤ q := by
  constructor
  · rintro ⟨_, he, hl, h⟩
    exact ⟨Nat.le_trans he hl, Nat.le_trans he h⟩
  · rintro ⟨hne, he⟩
    exact ⟨early, Nat.le_refl _, hne, he⟩

/-! ## 和暦から西暦への数値変換

元年は 1 とする。入力はグレゴリオ暦で解釈できる年月日とし、元号の境界、
暦の妥当性、原文からの数値の読み取りはこの算術証明の対象外。
-/

inductive Era where
  | meiji | taisho | showa | heisei | reiwa
  deriving Repr, DecidableEq

def Era.offset : Era → Nat
  | .meiji => 1867
  | .taisho => 1911
  | .showa => 1925
  | .heisei => 1988
  | .reiwa => 2018

structure DateRow where
  era : Era
  year : Nat
  month : Nat
  day : Nat
  stamp : Nat
  deriving Repr, DecidableEq

def DateRow.computed (r : DateRow) : Nat :=
  (r.era.offset + r.year) * 10000 + r.month * 100 + r.day

def DateRow.correct (r : DateRow) : Prop :=
  r.stamp = r.computed ∧
  ∀ pub q : Nat, reached (.fixed r.stamp) pub q ↔ r.computed ≤ q

def batchCheck (rows : List DateRow) : Bool :=
  rows.all (fun r => r.stamp == r.computed)

/-- 一括照合に成功した全行の西暦表記と閾値判定を保証する。 -/
theorem certified (rows : List DateRow) (h : batchCheck rows = true) :
    ∀ r ∈ rows, r.correct := by
  intro r hr
  have he : r.stamp = r.computed := eq_of_beq (List.all_eq_true.mp h r hr)
  refine ⟨he, fun pub q => ?_⟩
  rw [fixed_iff, he]

/-- 公布日として使ったときも、同一の照合結果を利用できる。 -/
theorem DateRow.publication_correct {r : DateRow} (h : r.correct) (q : Nat) :
    reached .publication r.stamp q ↔ r.computed ≤ q := by
  rw [publication_iff, h.1]

example : batchCheck [⟨.heisei, 31, 4, 30, 20190430⟩, ⟨.reiwa, 1, 5, 1, 20190501⟩]
    = true := by decide

example : batchCheck [⟨.showa, 42, 6, 1, 19670602⟩] = false := by decide

end RoppoLean.Commencement
