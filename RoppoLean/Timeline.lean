import Std

/-!
# 収録された施行日の選択

有効な暦日を YYYYMMDD 形式の自然数に直すと、大小関係は日付順と一致する。
ここでは任意の自然数列に対し、基準日以前で最も遅い収録日を求める。
入力の順番や重複の有無は問わない。日付自体の妥当性、改正履歴の完全性、
同日内での改正の適用順序や経過措置、個々の事件への適用は判定しない。
-/

namespace RoppoLean.Timeline

private def step (day d : Nat) (best : Option Nat) : Option Nat :=
  if d ≤ day then
    match best with
    | none => some d
    | some b => if b ≤ d then some d else some b
  else best

/-- 基準日を含む。それ以前の収録日がなければ `none` を返す。 -/
def select (day : Nat) (days : List Nat) : Option Nat :=
  days.foldr (step day) none

/-- 選択結果に必要な三条件。実際に収録され、基準日以下で、その範囲の最大値。 -/
def Latest (day : Nat) (days : List Nat) (x : Nat) : Prop :=
  x ∈ days ∧ x ≤ day ∧ ∀ d ∈ days, d ≤ day → d ≤ x

private theorem spec (day : Nat) (days : List Nat) :
    match select day days with
    | none => ∀ d ∈ days, day < d
    | some x => Latest day days x := by
  induction days with
  | nil => simp [select]
  | cons d ds ih =>
    change (match step day d (select day ds) with
            | none => ∀ x ∈ d :: ds, day < x
            | some x => Latest day (d :: ds) x)
    cases h : select day ds with
    | none =>
      rw [h] at ih
      change ∀ x ∈ ds, day < x at ih
      by_cases hd : d ≤ day
      · simp only [step, if_pos hd, Latest, List.forall_mem_cons]
        exact ⟨List.mem_cons_self .., hd, fun _ => Nat.le_refl _,
          fun x hx hle => False.elim (Nat.not_lt_of_le hle (ih x hx))⟩
      · simp only [step, if_neg hd, List.forall_mem_cons]
        exact ⟨Nat.lt_of_not_ge hd, ih⟩
    | some b =>
      rw [h] at ih
      change Latest day ds b at ih
      obtain ⟨hb, hle, hmax⟩ := ih
      by_cases hd : d ≤ day
      · by_cases hbd : b ≤ d
        · simp only [step, if_pos hd, if_pos hbd, Latest, List.forall_mem_cons]
          exact ⟨List.mem_cons_self .., hd, fun _ => Nat.le_refl _,
            fun x hx hxle => Nat.le_trans (hmax x hx hxle) hbd⟩
        · simp only [step, if_pos hd, if_neg hbd, Latest, List.forall_mem_cons]
          exact ⟨List.mem_cons_of_mem _ hb, hle, fun _ => Nat.le_of_lt (Nat.lt_of_not_ge hbd), hmax⟩
      · simp only [step, if_neg hd, Latest, List.forall_mem_cons]
        exact ⟨List.mem_cons_of_mem _ hb, hle, fun hle' => False.elim (hd hle'), hmax⟩

theorem sound {day x : Nat} {days : List Nat} (h : select day days = some x) :
    Latest day days x := by
  have hs := spec day days
  rw [h] at hs
  exact hs

theorem unique {day x y : Nat} {days : List Nat}
    (hx : Latest day days x) (hy : Latest day days y) : x = y :=
  Nat.le_antisymm (hy.2.2 x hx.1 hx.2.1) (hx.2.2 y hy.1 hy.2.1)

theorem select_none_iff (day : Nat) (days : List Nat) :
    select day days = none ↔ ∀ d ∈ days, day < d := by
  constructor
  · intro h
    have hs := spec day days
    rw [h] at hs
    exact hs
  · intro h
    cases he : select day days with
    | none => rfl
    | some x =>
      obtain ⟨hx, hle, _⟩ := sound he
      exact False.elim (Nat.not_lt_of_le hle (h x hx))

theorem select_some_iff (day : Nat) (days : List Nat) (x : Nat) :
    select day days = some x ↔ Latest day days x := by
  refine ⟨sound, fun hx => ?_⟩
  cases h : select day days with
  | none =>
    have hlt := (select_none_iff day days).mp h x hx.1
    exact False.elim (Nat.not_lt_of_le hx.2.1 hlt)
  | some y => exact congrArg some (unique (sound h) hx)

/-- 基準日を先に進めても、既に選択できた日付より前には戻らない。 -/
theorem select_mono {day₁ day₂ x : Nat} {days : List Nat}
    (hle : day₁ ≤ day₂) (hx : select day₁ days = some x) :
    ∃ y, select day₂ days = some y ∧ x ≤ y := by
  have hs := sound hx
  have hle' := Nat.le_trans hs.2.1 hle
  cases h : select day₂ days with
  | none =>
    have hlt := (select_none_iff day₂ days).mp h x hs.1
    exact False.elim (Nat.not_lt_of_le hle' hlt)
  | some y => exact ⟨y, rfl, (sound h).2.2 x hs.1 hle'⟩

/-- 基準日までの収録日の集合が同じなら、順序、重複や将来の収録日によらず結果は同じ。 -/
theorem select_congr {day : Nat} {xs ys : List Nat}
    (h : ∀ d, d ≤ day → (d ∈ xs ↔ d ∈ ys)) :
    select day xs = select day ys := by
  cases hx : select day xs with
  | none =>
    apply Eq.symm
    apply (select_none_iff day ys).mpr
    intro d hd
    apply Nat.lt_of_not_ge
    intro hle
    exact Nat.not_lt_of_le hle ((select_none_iff day xs).mp hx d ((h d hle).mpr hd))
  | some x =>
    obtain ⟨hmem, hle, hmax⟩ := sound hx
    apply Eq.symm
    apply (select_some_iff day ys x).mpr
    exact ⟨(h x hle).mp hmem, hle, fun d hd hle' => hmax d ((h d hle').mpr hd) hle'⟩

def check (day expected : Nat) (days : List Nat) : Bool :=
  select day days == some expected

/-- 個別の法令について、計算結果の一致から三条件の証明を取り出す。 -/
theorem checked (day expected : Nat) (days : List Nat) (h : check day expected days = true) :
    expected ∈ days ∧ expected ≤ day ∧ ∀ d ∈ days, d ≤ day → d ≤ expected := by
  exact sound (eq_of_beq h)

example : check 20261210 20260525 [20270101, 20260525, 20240101, 20260525] = true := by decide
example : select 20261210 [20270101] = none := by decide
example : select 0 [1, 0] = some 0 := by decide

end RoppoLean.Timeline
