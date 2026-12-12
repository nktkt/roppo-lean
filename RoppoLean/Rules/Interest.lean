import Std

/-!
# 利息制限法の数値規則

* 利息制限法（昭和29年法律第100号）https://laws.e-gov.go.jp/law/329AC0000000100
  原文は lexifina/japan-law の act/1954/100/art-001.md ～ art-009.md。
* 同施行令（平成19年政令第330号）https://laws.e-gov.go.jp/law/419CO0000000330
  原文は cabinet-order/2007/330/art-001.md ～ art-005.md。

元本が正の整数円で、期間がちょうど1年、途中の元本変動がない金銭消費貸借を想定。
利率は年率、金額の計算結果の単位は1万分の1円。円未満の端数を切り捨てず計算する。
日割り、返済経過、他法令、附則、契約の事実認定は対象外。
定理は入力の分類と以下の形式化を前提とする。個別の契約の有効性全体を判定しない。
-/

namespace RoppoLean.Interest

/-- 1条各号。区分判定用の元本額（円）から上限年率（%）を選ぶ。 -/
def ratePct (principal : Nat) : Nat :=
  if principal < 100000 then 20 else if principal < 1000000 then 18 else 15

theorem rateBands (p : Nat) :
    (ratePct p = 20 ↔ p < 100000) ∧
    (ratePct p = 18 ↔ 100000 ≤ p ∧ p < 1000000) ∧
    (ratePct p = 15 ↔ 1000000 ≤ p) := by
  unfold ratePct
  repeat' split
  all_goals omega

theorem rateAntitone {p q : Nat} (h : p ≤ q) : ratePct q ≤ ratePct p := by
  unfold ratePct
  repeat' split
  all_goals omega

/-- 1・5条。年額（1万分の1円）。actual は対象貸付けの元本、basis は区分判定用。 -/
def annualCap (actual basis : Nat) : Nat := actual * ratePct basis * 100

/-- 1条。1年分の約定利息と上限額を同じ単位で与えたときの無効となる超過額。 -/
def excess (agreed cap : Nat) : Nat := agreed - cap

theorem excessPartition (agreed cap : Nat) :
    min agreed cap + excess agreed cap = agreed ∧
    (0 < excess agreed cap ↔ cap < agreed) := by
  unfold excess
  omega

/-- 端点を1円ずつまたぐと利率も年額の上限も下がる。年額は元本の単調関数ではない。 -/
theorem capDrops :
    annualCap 100000 100000 < annualCap 99999 99999 ∧
    annualCap 1000000 1000000 < annualCap 999999 999999 := by decide

/-- 2条。単独の貸付けで実際の受領額と天引額（ともに円）から求める元本充当額。 -/
def withheldCredit (received withheld : Nat) : Nat :=
  excess (withheld * 10000) (annualCap received received)

theorem creditPositive (received withheld : Nat) :
    0 < withheldCredit received withheld ↔
      received * ratePct received < withheld * 100 := by
  unfold withheldCredit excess annualCap
  omega

theorem creditBound (received withheld : Nat) :
    withheldCredit received withheld ≤ withheld * 10000 := by
  exact Nat.sub_le _ _

/-- 4条1・2項と7条1・2項。違約金を含む賠償額の予定に対する上限年率（万分率）。
営業的とは債権者が業として行う場合。 -/
def damagesBps (commercial : Bool) (p : Nat) : Nat :=
  if commercial then 2000 else ratePct p * 146

theorem damagesRates (p : Nat) :
    damagesBps false p =
      (if p < 100000 then 2920 else if p < 1000000 then 2628 else 2190) := by
  simp only [damagesBps, ratePct, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals rfl

/-- 7条の特則はどの元本区分でも4条の計算値より厳しく、1条の率を下回らない。 -/
theorem commercialBounds (p : Nat) :
    ratePct p * 100 ≤ damagesBps true p ∧ damagesBps true p < damagesBps false p := by
  simp only [damagesBps, ratePct, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals omega

/-- 5条1号の追加貸付け又は2号の同時貸付けの各1件。
other は同一債権者に対する既存の残元本又は他の同時貸付元本の合計（円）。
両号の重複適用や過去の貸付けへの遡及を仮定しない。 -/
def aggregatedCap (loan other : Nat) : Nat := annualCap loan (loan + other)

theorem aggregateNeverRaises (loan other : Nat) :
    aggregatedCap loan other ≤ annualCap loan loan := by
  exact Nat.mul_le_mul_right 100
    (Nat.mul_le_mul_left loan (rateAntitone (Nat.le_add_right loan other)))

/-- 2件同時の場合、同一の率で各貸付けに配分した上限額の和は一括時に一致する。 -/
theorem simultaneousSum (a b : Nat) :
    aggregatedCap a b + aggregatedCap b a = annualCap (a + b) (a + b) := by
  unfold aggregatedCap annualCap
  rw [Nat.add_comm b a, Nat.add_mul a b, Nat.add_mul]

/-- 3条。債権者が受ける元本以外の金銭。一般則では契約締結・弁済費用を除く。
金銭の名目は入力としない。第6条の特則は別に扱う。 -/
def deemedInterest (payment : Nat) (contractOrRepaymentCost : Bool) : Nat :=
  if contractOrRepaymentCost then 0 else payment

theorem deemedPositive (payment : Nat) (cost : Bool) :
    0 < deemedInterest payment cost ↔ 0 < payment ∧ cost = false := by
  cases cost <;> simp [deemedInterest]

/-- 施行令2・4条。機械での1回の受払額（円）に応じた税込利用料の上限（円）。 -/
def machineFeeLimit (transaction : Nat) : Nat :=
  if transaction ≤ 10000 then 110 else 220

/-- 6条2項3号における債務者の受領・弁済、8条7項1号ハにおける主たる債務者の
弁済について、既に用途を確認した機械利用料が全額で金額要件を満たすか。
上限を超えた際の部分的な扱いは対象外。 -/
def machineFeeWithin (transaction fee : Nat) : Prop :=
  fee ≤ machineFeeLimit transaction

theorem feeCriterion (transaction fee : Nat) :
    machineFeeWithin transaction fee ↔
      fee ≤ 110 ∨ (10000 < transaction ∧ fee ≤ 220) := by
  unfold machineFeeWithin machineFeeLimit
  split <;> omega

theorem feeBoundary :
    machineFeeLimit 10000 = 110 ∧ machineFeeLimit 10001 = 220 := by decide

/-! ### 保証のある営業的金銭消費貸借
業として行う保証で、主たる債務者が支払う保証料のみ。根保証を除く。
以下の cap は1・5条から求めた法定上限額で、すべての金額を同一単位にそろえる。
-/

/-- 8条1・6項。固定利率の場合の追加保証料の上限。prior は既存の保証料。 -/
def feeRoom (cap interest prior : Nat) : Nat := cap - interest - prior

theorem feeRoomIff {cap interest prior : Nat} (h : interest + prior ≤ cap) (fee : Nat) :
    fee ≤ feeRoom cap interest prior ↔ interest + prior + fee ≤ cap := by
  unfold feeRoom
  omega

/-- 9条1項。保証料の契約後に当事者の合意で利息を増額する場合の固定利息の上限。 -/
def raisedInterestCap (cap fees : Nat) : Nat := cap - fees

/-- 固定利率で双方が単独の上限内なら、8条の保証料の判定と9条の増額後の利息の判定は同値。 -/
theorem fixedDuality {cap interest fees : Nat} (hi : interest ≤ cap) (hf : fees ≤ cap) :
    fees ≤ feeRoom cap interest 0 ↔ interest ≤ raisedInterestCap cap fees := by
  unfold feeRoom raisedInterestCap
  omega

/-- 8条2項、9条2項。変動利率の場合の保証料・利息の各上限をこの順で返す。
some s は保証契約時の特約と必要な通知が共にある場合の特約上限利息額。
none はそれ以外。二等分で丸めないよう結果は両方とも元の単位の2倍の数値。 -/
def variableCapsTwice (cap : Nat) (special : Option Nat) : Nat × Nat :=
  match special with
  | some s => (2 * (cap - s), 2 * s)
  | none => (cap, cap)

/-- 特約上限利息額が法定上限額以内なら、いずれの分岐でも両上限の和が一致する。 -/
theorem variableConservation (cap : Nat) (special : Option Nat)
    (h : ∀ s, special = some s → s ≤ cap) :
    (variableCapsTwice cap special).1 + (variableCapsTwice cap special).2 = 2 * cap := by
  cases special with
  | none => simp only [variableCapsTwice]; omega
  | some s =>
    have := h s rfl
    simp only [variableCapsTwice]
    omega

/-- 8条8項。営業的貸付けの債権者が保証契約を締結しようとするときの事前通知の要件。
other は5条の対象額（適用なしなら0）。損害の因果関係・賠償額は扱わない。 -/
def noticeRequired (loan other : Nat) (withheld priorGuarantee : Bool) : Prop :=
  ratePct (loan + other) ≠ ratePct loan ∨ withheld = true ∨ priorGuarantee = true

theorem noticeThresholds (loan other : Nat) :
    noticeRequired loan other false false ↔
      (loan < 100000 ∧ 100000 ≤ loan + other) ∨
      (loan < 1000000 ∧ 1000000 ≤ loan + other) := by
  unfold noticeRequired ratePct
  simp only [Bool.false_eq_true, or_false]
  repeat' split
  all_goals omega

/-- 施行令1・5条。要請を受けた事務の種類。
カードは債権者側では貸付けと弁済、保証人側では弁済のため交付済みのもの。
書面等は貸金業法上の交付書面又は代替電子データ、再振替は弁済期の不履行後。 -/
inductive Service where
  | cardReissue
  | documentOrDataReissue
  | debitRetry
  | other
  deriving DecidableEq

/-- 6条1項。債権者が業として適法に貸し付けられる者で、その業務として貸し付けた
場合を authorized とする。これらの事務費用には税額等相当額を含める。 -/
def lenderServiceExcluded (authorized : Bool) (service : Service) : Prop :=
  authorized = true ∧ service ≠ .other

/-- 8条7項2号。authorized は主債務の貸付けに関する同じ条件。 -/
def guarantorServiceExcluded (authorized : Bool) (service : Service) : Prop :=
  authorized = true ∧ (service = .cardReissue ∨ service = .debitRetry)

/-- 2つの列挙を比較する。書面等の再発行だけが債権者側にのみ現れる。 -/
theorem serviceDifference (authorized : Bool) (service : Service) :
    (lenderServiceExcluded authorized service ∧ ¬guarantorServiceExcluded authorized service) ↔
      authorized = true ∧ service = .documentOrDataReissue := by
  cases service <;> cases authorized <;>
    simp [lenderServiceExcluded, guarantorServiceExcluded]

/-- 施行令3条各号の表記順。法令上の区分名で、個別の会社名の検索には使えない。
出典は e-Gov 法令検索（デジタル庁）の施行令を Lexifina が分割した本文。 -/
def supervisedClasses : List String := [
  "銀行", "信用金庫", "信用金庫連合会",
  "労働金庫", "労働金庫連合会", "信用協同組合",
  "信用協同組合連合会", "農業協同組合", "農業協同組合連合会",
  "漁業協同組合", "漁業協同組合連合会", "水産加工業協同組合",
  "水産加工業協同組合連合会", "農林中央金庫", "株式会社商工組合中央金庫",
  "保険会社", "保険業法（平成七年法律第百五号）第二条第七項に規定する外国保険会社等", "沖縄振興開発金融公庫",
  "株式会社国際協力銀行", "食品等持続的供給推進機構", "米穀安定供給確保支援機構",
  "独立行政法人農林漁業信用基金", "農業信用基金協会", "森林組合",
  "森林組合連合会", "漁業信用基金協会", "輸出水産業組合",
  "独立行政法人情報処理推進機構", "株式会社日本政策金融公庫", "信用保証協会",
  "独立行政法人中小企業基盤整備機構", "商工組合", "商工組合連合会",
  "独立行政法人奄美群島振興開発基金", "独立行政法人住宅金融支援機構", "内航海運組合",
  "内航海運組合連合会", "事業協同組合", "事業協同小組合"]

theorem supervisedCount : supervisedClasses.length = 39 := by decide

/-- 8条4・5項。ここだけは業として行う根保証を扱う。元本極度額と確定日の定めが
あり、貸付けの資格要件を満たすと仮定する。法人以外は個人に限り、区分名は確認済み。
declined は保証契約時の保証人から債権者への不適用の意思表示、notified はその旨の
主たる債務者への通知。4項の適用可否だけを扱い、根保証の保証料計算は含まない。 -/
def revolvingSpecial (corporate : Bool) (category : String)
    (declined notified : Bool) : Prop :=
  (corporate = true ∨ category ∈ supervisedClasses) ∧
    ¬(declined = true ∧ notified = true)

/-- 個人の主債務者について、適用除外の意思表示だけでは監督対象の要件が残る。 -/
theorem individualCondition (category : String) :
    (revolvingSpecial false category true false ↔ category ∈ supervisedClasses) ∧
    ¬revolvingSpecial false category true true := by
  simp [revolvingSpecial]

end RoppoLean.Interest
