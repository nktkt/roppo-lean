import RoppoLean.Theory

/-!
# 列挙された各号の三値評価

一つの資料の中で、各号を原文の行番号で識別する。評価値はその号の条件に
事案が該当するかどうかを表す。どの行がどの列挙に属するか、各号をどのように
読むかは入力とし、この評価から条文全体の法的効果を推論しない。

空の列挙では全称と「いずれにも該当しない」が真、存在が偽となる。
抽出漏れや行番号の欠落を空の列挙と解釈してよいという意味ではない。
-/

namespace RoppoLean.Enumeration

open Norm

inductive Reading where
  | allOf  -- すべてに該当
  | anyOf  -- いずれかに該当（複数も可）
  | noneOf -- いずれにも該当しない
  deriving Repr, DecidableEq

def evaluate (r : Reading) (items : List Nat) (v : Nat → Option Bool) : Option Bool :=
  match r with
  | .allOf => items.foldr (fun i a => kAnd (v i) a) (some true)
  | .anyOf => items.foldr (fun i a => kOr (v i) a) (some false)
  | .noneOf => kNot (items.foldr (fun i a => kOr (v i) a) (some false))

def Holds (r : Reading) (items : List Nat) (m : Nat → Bool) : Prop :=
  match r with
  | .allOf => ∀ i ∈ items, m i = true
  | .anyOf => ∃ i ∈ items, m i = true
  | .noneOf => ∀ i ∈ items, m i = false

private theorem and_true (a b : Option Bool) :
    kAnd a b = some true ↔ a = some true ∧ b = some true := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

private theorem and_false (a b : Option Bool) :
    kAnd a b = some false ↔ a = some false ∨ b = some false := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

private theorem or_true (a b : Option Bool) :
    kOr a b = some true ↔ a = some true ∨ b = some true := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

private theorem or_false (a b : Option Bool) :
    kOr a b = some false ↔ a = some false ∧ b = some false := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

theorem allOf_true (items : List Nat) (v : Nat → Option Bool) :
    evaluate .allOf items v = some true ↔ ∀ i ∈ items, v i = some true := by
  induction items with
  | nil => simp [evaluate]
  | cons i is ih =>
    change kAnd (v i) (evaluate .allOf is v) = some true ↔ _
    rw [and_true, ih, List.forall_mem_cons]

theorem allOf_false (items : List Nat) (v : Nat → Option Bool) :
    evaluate .allOf items v = some false ↔ ∃ i ∈ items, v i = some false := by
  induction items with
  | nil => simp [evaluate]
  | cons i is ih =>
    change kAnd (v i) (evaluate .allOf is v) = some false ↔ _
    rw [and_false, ih]
    simp

theorem anyOf_true (items : List Nat) (v : Nat → Option Bool) :
    evaluate .anyOf items v = some true ↔ ∃ i ∈ items, v i = some true := by
  induction items with
  | nil => simp [evaluate]
  | cons i is ih =>
    change kOr (v i) (evaluate .anyOf is v) = some true ↔ _
    rw [or_true, ih]
    simp

theorem anyOf_false (items : List Nat) (v : Nat → Option Bool) :
    evaluate .anyOf items v = some false ↔ ∀ i ∈ items, v i = some false := by
  induction items with
  | nil => simp [evaluate]
  | cons i is ih =>
    change kOr (v i) (evaluate .anyOf is v) = some false ↔ _
    rw [or_false, ih, List.forall_mem_cons]

theorem noneOf_true (items : List Nat) (v : Nat → Option Bool) :
    evaluate .noneOf items v = some true ↔ ∀ i ∈ items, v i = some false := by
  rw [← anyOf_false]
  change kNot (evaluate .anyOf items v) = some true ↔ _
  rcases evaluate .anyOf items v with _ | (_ | _) <;> decide

theorem noneOf_false (items : List Nat) (v : Nat → Option Bool) :
    evaluate .noneOf items v = some false ↔ ∃ i ∈ items, v i = some true := by
  rw [← anyOf_true]
  change kNot (evaluate .anyOf items v) = some false ↔ _
  rcases evaluate .anyOf items v with _ | (_ | _) <;> decide

/-- 列挙に関係する行の既知値を維持すれば、確定済みの結論は変わらない。 -/
theorem evaluate_mono (r : Reading) (items : List Nat) {v w : Nat → Option Bool}
    (h : ∀ i ∈ items, Preserves (v i) (w i)) :
    Preserves (evaluate r items v) (evaluate r items w) := by
  have ha : Preserves (evaluate .anyOf items v) (evaluate .anyOf items w) := by
    induction items with
    | nil => exact Or.inr rfl
    | cons i is ih =>
      rw [List.forall_mem_cons] at h
      exact h.1.disj (ih h.2)
  cases r with
  | anyOf => exact ha
  | noneOf => exact ha.neg
  | allOf =>
    clear ha
    induction items with
    | nil => exact Or.inr rfl
    | cons i is ih =>
      rw [List.forall_mem_cons] at h
      exact h.1.conj (ih h.2)

theorem total_true_iff (r : Reading) (items : List Nat) (m : Nat → Bool) :
    evaluate r items (fun i => some (m i)) = some true ↔ Holds r items m := by
  cases r <;> simp [allOf_true, anyOf_true, noneOf_true, Holds]

theorem total_false_iff (r : Reading) (items : List Nat) (m : Nat → Bool) :
    evaluate r items (fun i => some (m i)) = some false ↔ ¬ Holds r items m := by
  cases r <;> simp [allOf_false, anyOf_false, noneOf_false, Holds]

/-- 既に確定した結論は、未知の各号を矛盾なく補完したどのモデルでも正しい。 -/
theorem sound {r : Reading} {items : List Nat} {v : Nat → Option Bool} {m : Nat → Bool}
    {b : Bool} (hv : evaluate r items v = some b)
    (hm : ∀ i ∈ items, Preserves (v i) (some (m i))) :
    Holds r items m ↔ b = true := by
  have he := (evaluate_mono r items (w := fun i => some (m i)) hm).known hv
  rw [← total_true_iff, he]
  simp

/-- 全称なら不該当、存在または不存在なら該当で、単独で判定を決める。 -/
def witness? (r : Reading) (items : List Nat) (v : Nat → Option Bool) : Option Nat :=
  let target := match r with | .allOf => false | _ => true
  items.find? (fun i => v i == some target)

theorem witness_iff (r : Reading) (items : List Nat) (v : Nat → Option Bool) :
    (witness? r items v).isSome = true ↔
      evaluate r items v = some (match r with | .anyOf => true | _ => false) := by
  cases r <;> simp [witness?, List.find?_isSome, allOf_false, anyOf_true, noneOf_false]

/-- 特定した原文行だけでも同じ判定が成立する。 -/
theorem witness_decides {r : Reading} {items : List Nat} {v : Nat → Option Bool} {i : Nat}
    (h : witness? r items v = some i) :
    i ∈ items ∧ evaluate r [i] v = evaluate r items v := by
  have he := (witness_iff r items v).mp (by rw [h]; rfl)
  unfold witness? at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have hi := List.find?_some h
  rw [he]
  cases r <;> simp [allOf_false, anyOf_true, noneOf_false] at hi ⊢ <;> exact hi

example : evaluate .anyOf [4, 7] (fun i => if i == 7 then some true else none) =
    some true := by decide
example : evaluate .allOf [4, 7] (fun i => if i == 7 then some true else none) =
    none := by decide
example : witness? .noneOf [4, 7] (fun i => if i == 7 then some true else none) =
    some 7 := by decide

end RoppoLean.Enumeration
