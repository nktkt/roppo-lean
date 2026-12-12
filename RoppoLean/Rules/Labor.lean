import Std

/-!
# 労働基準法（昭和二十二年法律第四十九号）の数値要件

* 法令 ID 322AC0000000049
* 厚生労働省「労働基準法」 https://www.mhlw.go.jp/web/t_doc?dataId=73022000&dataType=0
* 対応する lexifina/japan-law のファイルを各節に記す。

個々の規定が適用されること、時間・日数の法的な算定が済んでいることを前提とする。
時間の入力は正確に整数分で表せる場合に限る。分未満の切り捨てを仮定しない。
-/

namespace RoppoLean.Labor

/-! ## 第32条第1・2項（act/1947/049/art-032.md）

休憩を除く各日の労働時間。変形労働時間制、災害時の措置、時間外労働の協定、
特例や適用除外等を考慮せず、原則の二つの上限だけを検査する。
-/

/-- 週の起算日から連続する7日分。休日で労働がなければ0を入れる。 -/
def OrdinaryHours (days : List Nat) : Prop :=
  days.length = 7 ∧ days.sum ≤ 40 * 60 ∧ ∀ m ∈ days, m ≤ 8 * 60

/-- 他の6日で上限を超えていないとき、残る1日に割り当てられる最大の分数。 -/
def headroom (otherSix : List Nat) : Nat :=
  min (8 * 60) (40 * 60 - otherSix.sum)

/-- 他の6日が既に週の上限を超える場合は、残る1日を0分にしても回復できない。 -/
theorem ordinaryHours_iff (day : Nat) (rest : List Nat) (hlen : rest.length = 6) :
    OrdinaryHours (day :: rest) ↔
      rest.sum ≤ 2400 ∧ (∀ m ∈ rest, m ≤ 480) ∧ day ≤ headroom rest := by
  simp only [OrdinaryHours, headroom, List.length_cons, hlen, List.sum_cons,
    List.forall_mem_cons]
  constructor
  · rintro ⟨_, week, daily, others⟩
    exact ⟨by omega, others, by omega⟩
  · rintro ⟨week, others, room⟩
    exact ⟨trivial, by omega, by omega, others⟩

/-- 日の上限だけでは週の上限は保証されない。逆も同じ。 -/
theorem independent_limits :
    (∃ ds : List Nat, ds.length = 7 ∧ (∀ m ∈ ds, m ≤ 480) ∧ ds.sum > 2400) ∧
    (∃ ds : List Nat, ds.length = 7 ∧ ds.sum ≤ 2400 ∧ ∃ m ∈ ds, m > 480) := by
  constructor
  · exact ⟨[480, 480, 480, 480, 480, 1, 0], by decide⟩
  · exact ⟨[481, 0, 0, 0, 0, 0, 0], by decide⟩

/-! ## 第34条第1項（act/1947/049/art-034.md）

休憩時間の長さだけを扱う。労働時間の途中にあること、一斉付与とその例外、
自由利用、手待時間との区別、業種別の特例等の判定は含まない。
-/

/-- 6時間超と8時間超の各条件を独立に課す。 -/
def BreakDurationOK (work rest : Nat) : Prop :=
  (6 * 60 < work → 45 ≤ rest) ∧ (8 * 60 < work → 60 ≤ rest)

def minimumBreak (work : Nat) : Nat :=
  if 480 < work then 60 else if 360 < work then 45 else 0

/-- 二つの条件の連言と、計算した下限による判定は同値。 -/
theorem minimumBreak_spec (work rest : Nat) :
    BreakDurationOK work rest ↔ minimumBreak work ≤ rest := by
  unfold BreakDurationOK minimumBreak
  split
  · omega
  · split <;> omega

theorem minimumBreak_mono {x y : Nat} (h : x ≤ y) : minimumBreak x ≤ minimumBreak y := by
  have hy := (minimumBreak_spec y (minimumBreak y)).mpr (Nat.le_refl _)
  apply (minimumBreak_spec x (minimumBreak y)).mp
  unfold BreakDurationOK at *
  omega

/-- 第32条の原則の範囲では、第34条第1項の最低時間は45分を超えない。 -/
theorem minimumBreak_under_ordinary {days : List Nat} (h : OrdinaryHours days)
    {work : Nat} (hw : work ∈ days) : minimumBreak work ≤ 45 := by
  have hday := h.2.2 work hw
  apply (minimumBreak_spec work 45).mp
  unfold BreakDurationOK
  omega

example : (minimumBreak 360, minimumBreak 361, minimumBreak 480, minimumBreak 481) =
    (0, 45, 45, 60) := by decide

/-! ## 第39条（act/1947/049/art-039.md）

第1・2項の通常付与。初回は継続勤務6か月、以後1年ごとの基準日時点だけを扱う。
`years` は初回基準日からの満年数。前倒し、比例付与（第3項）、繰越、
消滅時効、法定日数を超える上乗せは扱わない。
-/

/-- 当該基準日に対応する直前の算定期間。全労働日が0の事例を除く。
`present` は第10項のみなし出勤等を反映済みで、実出勤との重複はないものとする。 -/
structure Attendance where
  total : Nat
  present : Nat
  nonzero : 0 < total
  valid : present ≤ total

/-- 出勤率8割の判定に必要な最小の整数日数。 -/
def requiredAttendance (total : Nat) : Nat := (4 * total + 4) / 5

theorem requiredAttendance_iff (a : Attendance) :
    requiredAttendance a.total ≤ a.present ↔ 4 * a.total ≤ 5 * a.present := by
  unfold requiredAttendance
  omega

/-- 出勤要件を充足した場合の法定付与日数。 -/
def normalLeave (years : Nat) : Nat :=
  min 20 (10 + years + (years - 2))

/-- 閉じた計算式を初回と第2項の表の全区分に照合する。 -/
theorem normalLeave_table :
    normalLeave 0 = 10 ∧ normalLeave 1 = 11 ∧ normalLeave 2 = 12 ∧
    normalLeave 3 = 14 ∧ normalLeave 4 = 16 ∧ normalLeave 5 = 18 ∧
    ∀ y, 6 ≤ y → normalLeave y = 20 := by
  unfold normalLeave
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro y hy
  omega

theorem normalLeave_mono {x y : Nat} (h : x ≤ y) : normalLeave x ≤ normalLeave y := by
  unfold normalLeave
  omega

/-- その基準日に新たに付与を要する法定日数。 -/
def normalGrant (years : Nat) (a : Attendance) : Nat :=
  if requiredAttendance a.total ≤ a.present then normalLeave years else 0

theorem normalGrant_bounds (years : Nat) (a : Attendance) :
    normalGrant years a ≤ 20 ∧ (10 ≤ normalGrant years a ↔ 4 * a.total ≤ 5 * a.present) := by
  have h := requiredAttendance_iff a
  unfold normalGrant normalLeave
  split <;> omega

theorem normalGrant_twenty_iff (years : Nat) (a : Attendance) :
    normalGrant years a = 20 ↔ 6 ≤ years ∧ 4 * a.total ≤ 5 * a.present := by
  have h := requiredAttendance_iff a
  unfold normalGrant normalLeave
  split <;> omega

/-- 第7・8項。通常の基準日から1年の期間に、さらに時季を指定して与えるべき日数。
`grant` は当期法定付与日数、`credited` は第5・6項で与え控除できる日数。
1日単位に限り、半日・時間単位や基準日前付与の特例は扱わない。 -/
def designationRemaining (grant credited : Nat) : Nat :=
  if 10 ≤ grant then 5 - credited else 0

theorem designationRemaining_iff (grant credited additional : Nat) :
    designationRemaining grant credited ≤ additional ↔
      (10 ≤ grant → 5 ≤ credited + additional) := by
  unfold designationRemaining
  split <;> omega

/-- 通常付与では8割の出勤要件と既取得日数から時季指定の要否を判定できる。 -/
theorem designation_for_normalGrant (years : Nat) (a : Attendance) (credited : Nat) :
    0 < designationRemaining (normalGrant years a) credited ↔
      4 * a.total ≤ 5 * a.present ∧ credited < 5 := by
  have h := (normalGrant_bounds years a).2
  unfold designationRemaining
  split <;> omega

/-- 第9項ただし書。適法な書面協定により標準報酬月額を使う方式での1日分。
月額（円）の30分の1を10円単位で四捨五入。通常賃金・平均賃金や時間単位の方式は除く。 -/
def roundedDaily (monthly : Nat) : Nat :=
  10 * ((monthly + 150) / 300)

/-- 10円の倍数を選ぶ区間を、分母30を払って記述。ちょうど5円なら上に丸める。 -/
theorem roundedDaily_iff (monthly k : Nat) :
    roundedDaily monthly = 10 * k ↔
      300 * k ≤ monthly + 150 ∧ monthly + 150 < 300 * (k + 1) := by
  unfold roundedDaily
  omega

end RoppoLean.Labor
