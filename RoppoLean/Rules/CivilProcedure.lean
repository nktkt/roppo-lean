import Std

/-!
# 民事訴訟法（平成八年法律第百九号）

* 法令 ID 408AC0000000109 https://laws.e-gov.go.jp/law/408AC0000000109
* 裁判所「少額訴訟」 https://www.courts.go.jp/saiban/syurui/syurui_minzi/minzi_25_02/index.html
* 民事訴訟規則第223条 https://www.courts.go.jp/assets/080521minnsokisoku.pdf
* 民法 https://laws.e-gov.go.jp/law/129AC0000000089

以下、民訴法の各条の出典は lexifina/japan-law の act/1996/109/。
規則第223条の回数は上記の最高裁判所公表の規則から補う。
-/

namespace RoppoLean.CivilProcedure

/-! ## 少額訴訟の利用と通常手続への移行（art-368.md, art-373.md）

管轄のある簡易裁判所で、訴え提起と同時に少額訴訟を求めた場面。
訴額の算定と同一人の特定は済んでいるとし、回数の届出内容の真偽は扱わない。
-/

/-- 第368条第1項。`prior` は同じ簡易裁判所で同一年に既に求めた実際の回数。 -/
structure Request where
  monetary : Bool
  valueYen : Nat
  prior : Nat
  deriving Repr

def eligible (r : Request) : Bool :=
  r.monetary && decide (r.valueYen ≤ 600000) && decide (r.prior < 10)

/-- 今回を含めて10回まで。60万円ちょうどの金銭支払請求を含む。 -/
theorem eligible_iff (r : Request) :
    eligible r = true ↔ r.monetary = true ∧ r.valueYen ≤ 600000 ∧ r.prior + 1 ≤ 10 := by
  simp [eligible, and_assoc]
  omega

/-- 第373条第1〜3項。第3項第2号は第368条第3項の届出につき、
相当な期間を定めて命じても届出がないことをいう。
第3号は最初の口頭弁論期日への被告の呼出しに限る。 -/
structure TransferFacts where
  defendantRequested : Bool := false
  arguedAtFirstHearing : Bool := false
  firstHearingOver : Bool := false
  noReportAfterOrder : Bool := false
  publicNoticeOnly : Bool := false
  courtFindsUnsuitable : Bool := false
  deriving Repr

/-- 申述時点で既に弁論をした場合と、期日が終了した場合は除外。 -/
def effectiveRequest (f : TransferFacts) : Bool :=
  f.defendantRequested && !f.arguedAtFirstHearing && !f.firstHearingOver

inductive Transfer
  | byDefendant
  | courtOrderRequired
  | noGround
  deriving Repr, DecidableEq

/-- 通常手続への移行前を起点とする。適時の被告申述による即時移行と、
まだ移行していない場合に裁判所が負う決定義務を区別する。 -/
def transfer (r : Request) (f : TransferFacts) : Transfer :=
  if effectiveRequest f then .byDefendant
  else if !eligible r || f.noReportAfterOrder || f.publicNoticeOnly || f.courtFindsUnsuitable
       then .courtOrderRequired
       else .noGround

theorem transfer_by_defendant_iff (r : Request) (f : TransferFacts) :
    transfer r f = .byDefendant ↔
      f.defendantRequested = true ∧ f.arguedAtFirstHearing = false ∧
      f.firstHearingOver = false := by
  suffices transfer r f = .byDefendant ↔ effectiveRequest f = true by
    simpa [effectiveRequest, and_assoc] using this
  unfold transfer
  split
  · simp [*]
  · split <;> simp [*]

/-- 被告の申述が効力を持たない場合、第3項の四つの事由のいずれかが必要十分。 -/
theorem transfer_order_iff (r : Request) (f : TransferFacts) (h : effectiveRequest f = false) :
    transfer r f = .courtOrderRequired ↔
      eligible r = false ∨ f.noReportAfterOrder = true ∨
      f.publicNoticeOnly = true ∨ f.courtFindsUnsuitable = true := by
  simp [transfer, h, or_assoc]
  grind

/-- 訴額超過か同一年同一裁判所で11回目以降なら、どの申述状況でも移行事由がある。 -/
theorem over_limit_forces_transfer (r : Request) (f : TransferFacts)
    (h : 600000 < r.valueYen ∨ 10 ≤ r.prior) : transfer r f ≠ .noGround := by
  have he : eligible r ≠ true := by
    intro yes
    obtain ⟨_, amount, uses⟩ := (eligible_iff r).mp yes
    omega
  cases hreq : effectiveRequest f <;> simp [transfer, hreq, Bool.eq_false_iff.mpr he]

example : transfer ⟨true, 600000, 9⟩ {} = .noGround := by decide
example : transfer ⟨true, 600000, 10⟩ {} = .courtOrderRequired := by decide
example : transfer ⟨true, 600000, 9⟩
    { defendantRequested := true, arguedAtFirstHearing := true } = .noGround := by decide

/-! ## 末日の繰下げ（art-095.md 第1・3項）

民法第140・141・143条（act/1896/089/）の初日不算入・末日終了・暦週を前提とする。
暦日は連続する通し番号。曜日と祝日法上の休日（振替休日等を含む）は外部で確定する。
`closed d` には通し番号 d の暦日に `excluded` を適用した真偽値を渡す。
-/

/-- 正しい月日を入力したときの第95条第3項の末日除外判定。 -/
def excluded (weekend statutoryHoliday : Bool) (month day : Nat) : Bool :=
  weekend || statutoryHoliday ||
    decide (month = 1 ∧ (day = 2 ∨ day = 3)) ||
    decide (month = 12 ∧ 29 ≤ day ∧ day ≤ 31)

/-- 週末でも祝日法上の休日でもない日の年末年始の境界。 -/
theorem excluded_year_end (d : Nat) (h : 1 ≤ d) (h' : d ≤ 31) :
    (excluded false false 12 d = true ↔ 29 ≤ d) ∧
    (excluded false false 1 d = true ↔ 2 ≤ d ∧ d ≤ 3) := by
  simp [excluded]
  omega

/-- 候補日から連続する `count` 日間を調べる。none は暦の確認範囲不足を示す。 -/
def roll (closed : Nat → Bool) (start : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if closed start then roll closed (start + 1) n else some start

/-- 計算が返すのは対象期間中の最初の除外されない日であり、その日を飛ばさない。 -/
theorem roll_iff (closed : Nat → Bool) (start count last : Nat) :
    roll closed start count = some last ↔
      start ≤ last ∧ last < start + count ∧ closed last = false ∧
      ∀ d, start ≤ d → d < last → closed d = true := by
  induction count generalizing start with
  | zero =>
    rw [roll]
    constructor
    · intro h; contradiction
    · rintro ⟨_, _, _⟩; omega
  | succ n ih =>
    by_cases h : closed start = true
    · rw [roll, if_pos h, ih]
      constructor
      · rintro ⟨lo, hi, op, all⟩
        refine ⟨by omega, by omega, op, ?_⟩
        intro d hd hlt
        by_cases heq : d = start
        · exact heq.symm ▸ h
        · exact all d (by omega) hlt
      · rintro ⟨lo, hi, op, all⟩
        have ne : start ≠ last := by
          intro heq
          subst last
          simp [h] at op
        exact ⟨by omega, by omega, op, fun d hd => all d (by omega)⟩
    · rw [roll, if_neg h, Option.some.injEq]
      constructor
      · intro heq
        subst last
        exact ⟨by omega, by omega, Bool.eq_false_iff.mpr h, fun d hd hlt => by omega⟩
      · rintro ⟨lo, _, _, all⟩
        apply Classical.byContradiction
        intro ne
        exact h (all start (by omega) (by omega))

/-- 期限が不明になるのは、確認した日がすべて除外されたときに限る。 -/
theorem roll_none_iff (closed : Nat → Bool) (start count : Nat) :
    roll closed start count = none ↔
      ∀ d, start ≤ d → d < start + count → closed d = true := by
  induction count generalizing start with
  | zero =>
    rw [roll]
    exact ⟨fun _ d hd hlt => by omega, fun _ => rfl⟩
  | succ n ih =>
    by_cases h : closed start = true
    · rw [roll, if_pos h, ih]
      constructor
      · intro all d hd hlt
        by_cases heq : d = start
        · exact heq.symm ▸ h
        · exact all d (by omega) (by omega)
      · exact fun all d hd hlt => all d (by omega) (by omega)
    · rw [roll, if_neg h]
      constructor
      · intro eq
        contradiction
      · exact fun all => (h (all start (by omega) (by omega))).elim

/-- 暦をさらに先まで確認しても、確定した末日は変わらない。 -/
theorem roll_stable (closed : Nat → Bool) {start count more last : Nat}
    (h : roll closed start count = some last) (le : count ≤ more) :
    roll closed start more = some last := by
  obtain ⟨lo, hi, op, all⟩ := (roll_iff ..).mp h
  exact (roll_iff ..).mpr ⟨lo, by omega, op, all⟩

/-! ## 送達後の二週間と不服申立て（art-285.md, art-377.md, art-378.md, art-380.md）

第285条・第378条第1項所定の電子判決書又は電子調書の送達日を `served` とする。
午前零時に始まる期間、付加期間（第96条第2項）、追完（第97条）、手続の中断・中止、
改正法の経過措置は除く。期間の途中の休日は算入し、末日だけを繰り下げる。
-/

def twoWeekDeadline (closed : Nat → Bool) (served count : Nat) : Option Nat :=
  roll closed (served + 2 * 7) count

/-- 通常の控訴可能な第一審終局判決、少額訴訟終局判決、第380条第1項所定の終局判決。 -/
inductive Judgment
  | ordinaryAppealable
  | smallClaim
  | afterObjection
  deriving Repr, DecidableEq

inductive Remedy
  | appeal
  | objection
  deriving Repr, DecidableEq

/-- 控訴と第378条の異議だけを比較する。第380条第2項の特別上告等は射程外。 -/
def route : Judgment → Option Remedy
  | .ordinaryAppealable => some .appeal
  | .smallClaim => some .objection
  | .afterObjection => none

/-- 判決言渡し後に所定の裁判所への提出があったと仮定し、手段と終期だけを検査。
異議は判決をした裁判所に申し立てる。放棄、対象の限定、書式等は別途判定する。
暦が不足する場合は期限内とも期限後とも判定しない。 -/
def reviewCheck (j : Judgment) (r : Remedy) (closed : Nat → Bool)
    (served filed count : Nat) : Option Bool :=
  (twoWeekDeadline closed served count).map fun last =>
    decide (route j = some r ∧ filed ≤ last)

/-- 期間前の申立ても期間だけを理由に排除しない。 -/
theorem early_filing (j : Judgment) (r : Remedy) (hr : route j = some r)
    (closed : Nat → Bool) {served filed count last : Nat}
    (h : twoWeekDeadline closed served count = some last) (hf : filed ≤ served) :
    reviewCheck j r closed served filed count = some true := by
  have lo := ((roll_iff closed (served + 2 * 7) count last).mp h).1
  have hle : filed ≤ last := by omega
  simp [reviewCheck, h, hr, hle]

theorem deadline_inclusive (j : Judgment) (r : Remedy) (hr : route j = some r)
    (closed : Nat → Bool) {served count last : Nat}
    (h : twoWeekDeadline closed served count = some last) :
    reviewCheck j r closed served last count = some true ∧
    reviewCheck j r closed served (last + 1) count = some false := by
  simp [reviewCheck, h, hr]

/-- 少額訴訟判決と異議後の所定の判決は、期間内であっても控訴できない。 -/
theorem no_small_appeal (j : Judgment) (hj : j = .smallClaim ∨ j = .afterObjection)
    (closed : Nat → Bool) (served filed count : Nat) :
    reviewCheck j .appeal closed served filed count ≠ some true := by
  unfold reviewCheck
  cases twoWeekDeadline closed served count <;> rcases hj with rfl | rfl <;> simp [route]

/-- 仮の通し日番号で、14・15日目が連続して除外され、16日目に満了する例。 -/
example : reviewCheck .smallClaim .objection (fun d => decide (d = 14 ∨ d = 15))
    0 16 3 = some true := by decide

example : twoWeekDeadline (fun _ => true) 0 30 = none := by decide

end RoppoLean.CivilProcedure
