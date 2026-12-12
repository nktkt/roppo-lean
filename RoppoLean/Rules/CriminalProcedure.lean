import Std

/-!
# 刑法総則の一部と刑事上訴

* 刑法 (act/1907/045) https://laws.e-gov.go.jp/law/140AC0000000045
* 刑事訴訟法 (act/1948/131) https://laws.e-gov.go.jp/law/323AC0000000131

固定した本文の各条件だけを扱う。構成要件、事実認定、特別法、他の加重・減軽、
少年法上の扱い、手続の適法性全体は扱わない。期間の例は抽象的な通算日番号による。
-/

namespace RoppoLean.CriminalProcedure

/-! ## 刑法 -/

inductive Responsibility
  | absent | diminished | full
  deriving DecidableEq, Repr

/-- exempt はここで検討した不処罰、reduce は39条2項による減軽、
pass はこの3条文による障害がないことだけを示す。 -/
inductive Result
  | exempt | reduce | pass
  deriving DecidableEq, Repr

/-- 刑法38条1項・39条・41条。special は故意なしでも特別の規定が適用され、
その規定の要件が充足されたことを表す。責任能力と満年齢は行為時のもの。 -/
def assess (age : Nat) (intent special : Bool) (state : Responsibility) : Result :=
  if age < 14 then .exempt
  else if !(intent || special) then .exempt
  else match state with
    | .absent => .exempt
    | .diminished => .reduce
    | .full => .pass

theorem exempt_iff (age : Nat) (intent special : Bool) (state : Responsibility) :
    assess age intent special state = .exempt ↔
      age < 14 ∨ (intent = false ∧ special = false) ∨ state = .absent := by
  by_cases h : age < 14
  · simp [assess, h]
  · cases state <;> cases intent <;> cases special <;> simp [assess, h]

theorem reduction_iff (age : Nat) (intent special : Bool) (state : Responsibility) :
    assess age intent special state = .reduce ↔
      14 ≤ age ∧ (intent = true ∨ special = true) ∧ state = .diminished := by
  by_cases h : age < 14
  · simp [assess, h, Nat.not_le.mpr h]
  · cases state <;> cases intent <;> cases special <;> simp [assess, h, Nat.le_of_not_gt h]

/-- 刑法15条本文、17条。減軽や特則のない金額範囲。単位は円。 -/
def ordinaryFine (yen : Nat) : Bool := decide (10000 ≤ yen)
def pettyFine (yen : Nat) : Bool := decide (1000 ≤ yen ∧ yen < 10000)

theorem amountPartition (yen : Nat) :
    ((ordinaryFine yen = true ∨ pettyFine yen = true) ↔ 1000 ≤ yen) ∧
    ¬(ordinaryFine yen = true ∧ pettyFine yen = true) := by
  simp only [ordinaryFine, pettyFine, decide_eq_true_eq]
  omega

/-- 刑法18条6項。一部納付後の残額と1日相当額が整数円で後者は正と仮定。
日額の決定と同条1〜5項の制約適合性は外部で判定済みとする。 -/
def remainingDays (balance daily : Nat) : Nat := (balance + daily - 1) / daily

/-- 端数を切り上げた日数は、残額に達する最小の日数である。 -/
theorem remainingDays_le_iff (balance daily n : Nat) (h : 0 < daily) :
    remainingDays balance daily ≤ n ↔ balance ≤ n * daily := by
  unfold remainingDays
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h, Nat.succ_mul]
  omega

theorem paymentMonotone (low high daily : Nat) (h : 0 < daily) (hle : low ≤ high) :
    remainingDays low daily ≤ remainingDays high daily := by
  apply (remainingDays_le_iff _ _ _ h).mpr
  exact Nat.le_trans hle ((remainingDays_le_iff _ _ _ h).mp (Nat.le_refl _))

/-- 刑法12条1項。月数で指定された、加重・減軽前の有期拘禁刑の範囲。 -/
def ordinaryTerm (months : Nat) : Bool := decide (1 ≤ months ∧ months ≤ 20 * 12)

/-- 刑法14条2項・47条。併合罪のうち2個以上で有期拘禁刑を科す場合。
heaviest は最も重い罪の長期、others はその他の長期の合計（いずれも整数月）。
出力は長期を月で表した数の2倍。分数のまま比較し、日数に換算しない。 -/
def combinedLimitTwice (heaviest others : Nat) : Nat :=
  min (3 * heaviest) (min (2 * (heaviest + others)) (2 * 30 * 12))

theorem combinedLimit_iff (heaviest others proposed : Nat) :
    2 * proposed ≤ combinedLimitTwice heaviest others ↔
    proposed ≤ heaviest + heaviest / 2 ∧ proposed ≤ heaviest + others ∧
      proposed ≤ 30 * 12 := by
  unfold combinedLimitTwice
  omega

theorem combinedNeverShorter (heaviest others : Nat) (h : ordinaryTerm heaviest = true) :
    2 * heaviest ≤ combinedLimitTwice heaviest others := by
  rw [combinedLimit_iff]
  simp only [ordinaryTerm, decide_eq_true_eq] at h
  omega

/-- 併合罪の長期が30年になる必要十分条件。通常の長期の上限20年を使う。 -/
theorem combinedCeiling_iff (heaviest others : Nat) (h : ordinaryTerm heaviest = true) :
    combinedLimitTwice heaviest others = 2 * 30 * 12 ↔
      heaviest = 20 * 12 ∧ 10 * 12 ≤ others := by
  simp only [ordinaryTerm, decide_eq_true_eq] at h
  unfold combinedLimitTwice
  omega

/-- 刑法14条2項・57条・59条。再犯該当性は認定済みとし、再犯加重のみを適用。 -/
def repeatLimit (months : Nat) : Nat := min (2 * months) (30 * 12)

theorem repeatCeiling_iff (months : Nat) :
    repeatLimit months = 30 * 12 ↔ 15 * 12 ≤ months := by
  unfold repeatLimit
  omega

/-- 同一の長期について、各加重を単独で適用した数値の比較。 -/
theorem combinedBoundByRepeat (heaviest others : Nat) :
    combinedLimitTwice heaviest others ≤ 2 * repeatLimit heaviest := by
  unfold combinedLimitTwice repeatLimit
  omega

/-! ## 刑事訴訟法 -/

/-- 351条1項・353条・355条の上訴主体。354条の勾留関係などは対象外。 -/
inductive Appellant
  | prosecutor | accused | legalRepresentative | curator | originalAgent | originalCounsel
  deriving DecidableEq, Repr

/-- 356・361条。barred は当該人による有効な放棄・取下げ又は被告人による
その同意について、361条の要件が成立済みとの入力。opposed は被告人の明示の反対。
主体・意思に関する条件だけを検査する。 -/
def standing (who : Appellant) (opposed barred : Bool) : Bool :=
  if barred then false
  else match who with
    | .prosecutor | .accused => true
    | _ => !opposed

theorem opposition_iff (who : Appellant) (barred : Bool) :
    standing who true barred = true ↔
      barred = false ∧ (who = .prosecutor ∨ who = .accused) := by
  cases who <;> cases barred <;> decide

theorem oppositionCanOnlyRestrict (who : Appellant) (barred : Bool) :
    standing who true barred = true → standing who false barred = true := by
  cases who <;> cases barred <;> decide

/-- 刑訴法373条の控訴、414条により準用する上告、422条の即時抗告。
特則のない通常の期間。上告は同法上の上告を指し、他の申立てを含まない。 -/
inductive Appeal
  | intermediate | finalAppeal | immediate
  deriving DecidableEq, Repr

def period : Appeal → Nat
  | .intermediate | .finalAppeal => 14
  | .immediate => 3

/-- 刑訴法55条3項の末日から除かれる日（土日、祝日法の休日、1月2〜3日、
12月29〜31日）を closed とする。連続する休日を飛ばす。fuel は調べられる日数。
none は検索範囲内で末日が未確定であることを示す。 -/
def nextOpen (closed : Nat → Bool) (start : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 => if closed start then nextOpen closed (start + 1) fuel else some start

/-- 任意の休日列で、検索範囲内の最初の算入可能日をちょうど返す。 -/
theorem nextOpen_iff (closed : Nat → Bool) (start fuel last : Nat) :
    nextOpen closed start fuel = some last ↔
      start ≤ last ∧ last < start + fuel ∧ closed last = false ∧
        ∀ d, start ≤ d → d < last → closed d = true := by
  induction fuel generalizing start with
  | zero => simp [nextOpen]; omega
  | succ n ih =>
    cases h : closed start with
    | true =>
      simp only [nextOpen, h, ↓reduceIte, ih]
      constructor
      · rintro ⟨lo, hi, ok, prev⟩
        refine ⟨by omega, by omega, ok, ?_⟩
        intro d hd lt
        by_cases eq : d = start
        · exact eq.symm ▸ h
        · exact prev d (by omega) lt
      · rintro ⟨lo, hi, ok, prev⟩
        have ne : last ≠ start := by intro eq; subst last; simp [h] at ok
        exact ⟨by omega, by omega, ok, fun d hd => prev d (by omega)⟩
    | false =>
      simp only [nextOpen, h, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega, by omega, h, fun d lo hi => by omega⟩
      · rintro ⟨lo, _, _, prev⟩
        have notBefore : ¬ start < last := by
          intro lt
          have := prev start (Nat.le_refl _) lt
          simp [h] at this
        omega

/-- 刑訴法55条1・3項、358条。裁判の告知日は算入せず、中間の休日も数える。
期間の延長・上訴権の回復・時効期間は対象外。 -/
def deadline (kind : Appeal) (closed : Nat → Bool) (notice fuel : Nat) : Option Nat :=
  nextOpen closed (notice + period kind) fuel

theorem deadlineSpec (kind : Appeal) (closed : Nat → Bool) (notice fuel last : Nat) :
    deadline kind closed notice fuel = some last ↔
      notice + period kind ≤ last ∧ last < notice + period kind + fuel ∧
      closed last = false ∧ ∀ d, notice + period kind ≤ d → d < last → closed d = true :=
  nextOpen_iff _ _ _ _

/-- 同じ告知日と暦なら、どれほど連休が続いても即時抗告の末日が控訴の末日より
後になることはない。両方の探索が成功する限り、探索日数は独立に選べる。 -/
theorem immediateNotLater (closed : Nat → Bool) (notice f g i j : Nat)
    (hi : deadline .immediate closed notice f = some i)
    (hj : deadline .intermediate closed notice g = some j) : i ≤ j := by
  obtain ⟨_, _, _, prev⟩ := (deadlineSpec _ _ _ _ _).mp hi
  obtain ⟨lo, _, ok, _⟩ := (deadlineSpec _ _ _ _ _).mp hj
  simp only [period] at prev lo
  apply Nat.le_of_not_gt
  intro h
  have := prev j (by omega) (by omega)
  simp [ok] at this

example : assess 13 true false .full = .exempt ∧
    assess 14 true false .diminished = .reduce := by decide
example : remainingDays 10000 5000 = 2 ∧ remainingDays 10001 5000 = 3 := by decide
example : combinedLimitTwice 240 119 = 718 ∧ combinedLimitTwice 240 120 = 720 := by decide
example : deadline .intermediate (fun d => decide (d = 14 ∨ d = 15)) 0 3 = some 16 := by decide
example : deadline .finalAppeal (fun _ => true) 0 20 = none := by decide
example : deadline .immediate (fun d => decide (d = 1)) 0 1 = some 3 := by decide

end RoppoLean.CriminalProcedure
