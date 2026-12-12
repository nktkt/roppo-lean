import Std

/-!
# 個別の数量表現とその共通範囲

「以上」「以下」「未満」「を超える」の単独の比較を扱う。境界値と実測値は
同じ単位で数えた非負の整数とする。例えば 3 以下を 4 未満に変換できるのは
整数に限る。端数の切捨て、連続量の丸め、単位の自動換算は行わない。

複数の比較の共通範囲を取るには、同じ変数に対して全条件が同時に課されることを
別途確認する必要がある。条文中の否定、選択、例外、適用対象や法的効果は推論しない。
-/

namespace RoppoLean.Threshold

inductive Op where
  | ge  -- 以上
  | le  -- 以下
  | lt  -- 未満
  | gt  -- を超える
  deriving Repr, DecidableEq

def accepts (op : Op) (bound x : Nat) : Prop :=
  match op with
  | .ge => bound ≤ x
  | .le => x ≤ bound
  | .lt => x < bound
  | .gt => bound < x

instance (op : Op) (bound x : Nat) : Decidable (accepts op bound x) := by
  cases op <;> unfold accepts <;> infer_instance

/-- 境界値自体を許すのは「以上」と「以下」に限る。 -/
theorem at_bound_iff (op : Op) (bound : Nat) :
    accepts op bound bound ↔ op = .ge ∨ op = .le := by
  cases op <;> simp [accepts]

/-- 整数の半開区間。下端を含み、上端は含まない。`none` は上限なし。 -/
structure Interval where
  lower : Nat
  upper : Option Nat
  deriving Repr, DecidableEq

namespace Interval

def below (upper : Option Nat) (x : Nat) : Prop :=
  match upper with
  | none => True
  | some u => x < u

instance (upper : Option Nat) (x : Nat) : Decidable (below upper x) := by
  cases upper <;> unfold below <;> infer_instance

def contains (i : Interval) (x : Nat) : Prop :=
  i.lower ≤ x ∧ below i.upper x

instance (i : Interval) (x : Nat) : Decidable (i.contains x) :=
  inferInstanceAs (Decidable (i.lower ≤ x ∧ below i.upper x))

private def minUpper (a b : Option Nat) : Option Nat :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

def inter (a b : Interval) : Interval :=
  ⟨max a.lower b.lower, minUpper a.upper b.upper⟩

private theorem below_minUpper (a b : Option Nat) (x : Nat) :
    below (minUpper a b) x ↔ below a x ∧ below b x := by
  cases a <;> cases b <;> simp [minUpper, below] <;> omega

theorem inter_iff (a b : Interval) (x : Nat) :
    (a.inter b).contains x ↔ a.contains x ∧ b.contains x := by
  simp only [contains, inter, Nat.max_le, below_minUpper]
  exact ⟨fun ⟨⟨al, bl⟩, au, bu⟩ => ⟨⟨al, au⟩, bl, bu⟩,
    fun ⟨⟨al, au⟩, bl, bu⟩ => ⟨⟨al, bl⟩, au, bu⟩⟩

/-- 許される値が一つでもあれば、下端が最小の実例となる。 -/
theorem lower_iff (i : Interval) : i.contains i.lower ↔ ∃ x, i.contains x := by
  refine ⟨fun h => ⟨i.lower, h⟩, ?_⟩
  rintro ⟨x, hle, hx⟩
  refine ⟨Nat.le_refl _, ?_⟩
  cases hu : i.upper with
  | none => trivial
  | some u =>
    rw [hu] at hx
    exact Nat.lt_of_le_of_lt hle hx

theorem empty_iff (i : Interval) :
    (¬ ∃ x, i.contains x) ↔ ∃ u, i.upper = some u ∧ u ≤ i.lower := by
  rw [← lower_iff]
  cases hu : i.upper <;> simp [contains, hu, below]

/-- 解があれば最小の解を返す。空区間では下端も不適合となる。 -/
def witness (i : Interval) : Option Nat :=
  if i.contains i.lower then some i.lower else none

theorem witness_none_iff (i : Interval) :
    i.witness = none ↔ ¬ ∃ x, i.contains x := by
  rw [← lower_iff]
  simp [witness]

theorem witness_some_iff (i : Interval) (x : Nat) :
    i.witness = some x ↔ i.contains x ∧ ∀ y, i.contains y → x ≤ y := by
  constructor
  · intro hw
    unfold witness at hw
    split at hw
    · rename_i h
      cases hw
      exact ⟨h, fun _ hy => hy.1⟩
    · contradiction
  · rintro ⟨hx, hmin⟩
    have hlo := i.lower_iff.mpr ⟨x, hx⟩
    have he := Nat.le_antisymm hx.1 (hmin i.lower hlo)
    exact (if_pos hlo : i.witness = some i.lower).trans (congrArg some he)

end Interval

def normalized (op : Op) (bound : Nat) : Interval :=
  match op with
  | .ge => ⟨bound, none⟩
  | .le => ⟨0, some (bound + 1)⟩
  | .lt => ⟨0, some bound⟩
  | .gt => ⟨bound + 1, none⟩

theorem normalized_iff (op : Op) (bound x : Nat) :
    (normalized op bound).contains x ↔ accepts op bound x := by
  cases op <;> simp [normalized, Interval.contains, Interval.below, accepts] <;> omega

/-- 同じ量に対する比較の連言。空リストでは全自然数を許す。 -/
def conjunction : List (Op × Nat) → Interval
  | [] => ⟨0, none⟩
  | (op, bound) :: rest => (normalized op bound).inter (conjunction rest)

theorem conjunction_iff (cs : List (Op × Nat)) (x : Nat) :
    (conjunction cs).contains x ↔ ∀ c ∈ cs, accepts c.1 c.2 x := by
  induction cs with
  | nil => simp [conjunction, Interval.contains, Interval.below]
  | cons c cs ih =>
    obtain ⟨op, bound⟩ := c
    rw [conjunction, Interval.inter_iff, normalized_iff, ih, List.forall_mem_cons]

/-- 全てを満たす値が存在しないことは、有限の上端が下端以下になることと同値。 -/
theorem unsat_iff (cs : List (Op × Nat)) :
    (¬ ∃ x, ∀ c ∈ cs, accepts c.1 c.2 x) ↔
      ∃ u, (conjunction cs).upper = some u ∧ u ≤ (conjunction cs).lower := by
  simp only [← conjunction_iff, Interval.empty_iff]

theorem least_witness_iff (cs : List (Op × Nat)) (x : Nat) :
    (conjunction cs).witness = some x ↔
      (∀ c ∈ cs, accepts c.1 c.2 x) ∧ ∀ y, (∀ c ∈ cs, accepts c.1 c.2 y) → x ≤ y := by
  simp only [Interval.witness_some_iff, conjunction_iff]

example : (conjunction [(.ge, 18), (.lt, 20)]).witness = some 18 := by decide
example : (conjunction [(.gt, 18), (.le, 18)]).witness = none := by decide
example : (conjunction [(.gt, 18), (.le, 19)]).witness = some 19 := by decide
example : (normalized .lt 0).witness = none := by decide
example : (conjunction []).witness = some 0 := by decide

end RoppoLean.Threshold
