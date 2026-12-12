import RoppoLean.Corpus

/-!
# 一つの条文・資料を、位置を保持した命題の集合に変換する

各命題の識別子には版、法令、資料、行、原文中の区間を含める。
同文字列・同一人物・同一行為の対応は自動で決めない。解釈は項目ごとに与える。

* 義務と禁止では、適用条件を満たすなら当該行為をした、又はしなかったことを求める。
* その他の規範は条件つきの効果を表す。許可の成立を行為の実行と混同しない。
* 翻訳を保留した文と表は、独立した未解決命題。人がその意味を補うまで未確定とする。
* 表題、空行、削除表示等には命題を付与しない。空の文書の評価を真にしない。

「充足」は上記の式と入力モデルに相対的な概念であり、法的な適法性を意味しない。
-/

namespace RoppoLean.Theory
open Norm Corpus

structure Location where
  lawId : String
  file : String
  oid : String
  line : Nat
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

inductive Body where
  | candidate (r : Rule)
  | pending (text : String)
  deriving Repr

structure Entry where
  place : Location
  body : Body
  deriving Repr

/-- キーの先頭の単一のコロンは内部専用。原文由来のキーは Corpus.atomKey で区別済み。 -/
def consequence : Mode → Formula
  | .duty => .atom ":performed"
  | .ban => .neg (.atom ":performed")
  | _ => .atom ":effect"

def Body.formula : Body → Formula
  | .candidate r => .or (.neg r.condition) (consequence r.mode)
  | .pending _ => .atom ":pending"

theorem candidate_iff (r : Rule) (f : String → Bool) :
    (Body.candidate r).formula.holds f ↔
    (r.guard.holds f ∧ ¬ r.exceptWhen.holds f → (consequence r.mode).holds f) := by
  simp only [Body.formula, Formula.holds, Rule.condition]
  grind

/-- 義務・禁止については個別の履行判定と全く同じ三値を返す。 -/
theorem agrees_with_compliance (r : Rule) (f : String → Option Bool)
    (hm : r.mode = .duty ∨ r.mode = .ban) :
    (Body.candidate r).formula.eval f = r.compliant f (f ":performed") := by
  rcases hm with hm | hm <;>
    simp only [Body.formula, Formula.eval, Rule.compliant, Rule.active, hm, consequence]

def entries (d : Document) : List Entry :=
  d.lines.toList.zipIdx.flatMap fun (l, i) =>
    let place := fun a b => Location.mk d.lawId d.file d.oid (i + 1) a b
    if l.role == .table then [⟨place 0 l.raw.length, .pending l.raw⟩]
    else l.clauses.toList.map fun c =>
      let body := match c.rule? with
        | some r => Body.candidate r
        | none => Body.pending ((l.raw.drop c.start).take (c.stop - c.start))
      ⟨place c.start c.stop, body⟩

abbrev Evidence := Entry → String → Option Bool
abbrev Model := Entry → String → Bool

def Completes (v : Evidence) (m : Model) : Prop :=
  ∀ e, Extends (v e) (total (m e))

theorem completion_exists (v : Evidence) : ∃ m, Completes v m :=
  ⟨fun e k => (v e k).getD false, fun e => has_completion (v e) false⟩

def Satisfies (xs : List Entry) (m : Model) : Prop :=
  ∀ e ∈ xs, e.body.formula.holds (m e)

def value (xs : List Entry) (v : Evidence) : Option Bool :=
  xs.foldr (fun e acc => kAnd (e.body.formula.eval (v e)) acc) (some true)

def assess (d : Document) (v : Evidence) : Option Bool :=
  let xs := entries d
  if xs.isEmpty then none else value xs v

private theorem conj_true (a b : Option Bool) :
    kAnd a b = some true ↔ a = some true ∧ b = some true := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

private theorem conj_false (a b : Option Bool) :
    kAnd a b = some false ↔ a = some false ∨ b = some false := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

theorem value_true (xs : List Entry) (v : Evidence) :
    value xs v = some true ↔ ∀ e ∈ xs, e.body.formula.eval (v e) = some true := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    change kAnd _ (value xs v) = some true ↔ _
    rw [conj_true, ih]
    simp

/-- 否定的な判定から、必ず原文の位置を持つ反証箇所が得られる。 -/
theorem value_false (xs : List Entry) (v : Evidence) :
    value xs v = some false ↔ ∃ e ∈ xs, e.body.formula.eval (v e) = some false := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    change kAnd _ (value xs v) = some false ↔ _
    rw [conj_false, ih]
    simp

theorem assess_sound {d : Document} {v : Evidence} {m : Model} {b : Bool}
    (h : assess d v = some b) (hc : Completes v m) :
    Satisfies (entries d) m ↔ b = true := by
  unfold assess at h
  dsimp only at h
  split at h
  · contradiction
  cases b with
  | true =>
    refine iff_of_true ?_ rfl
    intro e he
    exact (e.body.formula.sound ((value_true _ _).mp h e he) (hc e)).mpr rfl
  | false =>
    obtain ⟨e, he, ne⟩ := (value_false _ _).mp h
    exact iff_of_false (fun hs => Bool.false_ne_true
      ((e.body.formula.sound ne (hc e)).mp (hs e he))) Bool.false_ne_true

theorem pending_blocks_success (d : Document) (v : Evidence) (e : Entry)
    (he : e ∈ entries d) (s : String) (hp : e.body = .pending s)
    (hu : v e ":pending" = none) : assess d v ≠ some true := by
  intro h
  unfold assess at h
  dsimp only at h
  split at h
  · contradiction
  have ht := (value_true _ _).mp h e he
  simp [hp, Body.formula, Formula.eval, hu] at ht

end RoppoLean.Theory
