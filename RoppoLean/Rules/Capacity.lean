import Std

/-!
# 年齢をめぐる民事・選挙上の要件

* 民法 (act/1896/089) https://laws.e-gov.go.jp/law/129AC0000000089
* 公職選挙法 (act/1950/100) https://laws.e-gov.go.jp/law/325AC1000000100

各行為・選挙の基準日における満年齢を入力する。暦の計算と改正時の経過措置は扱わない。
条件の成立を示す判定関数ごとに対象を限定する。例えば、成年でも意思能力があるとは限らない。
-/

namespace RoppoLean.Capacity

/-- 民法4条。 -/
def adult (age : Nat) : Bool := decide (18 ≤ age)

/-- 民法731条。双方について年齢要件だけを調べる。 -/
def marriageAges (a b : Nat) : Bool := decide (18 ≤ min a b)

theorem marriageAges_iff (a b : Nat) :
    marriageAges a b = true ↔ adult a = true ∧ adult b = true := by
  simp [marriageAges, adult, Nat.le_min]

/-- 民法5条3項。処分の許可がなければ noGrant。目的の適合性は外部で認定する。 -/
inductive Disposal
  | noGrant
  | unrestricted
  | forPurpose (withinPurpose : Bool)
  deriving DecidableEq, Repr

def Disposal.permitted : Disposal → Bool
  | .noGrant => false
  | .unrestricted => true
  | .forPurpose withinPurpose => withinPurpose

/-- 本人が行った一般の財産上の法律行為。意思能力があり、特則がない場合を扱う。
benefitOnly は単に権利を得るか義務を免れる行為。inBusiness は6条1項の許可の
有効範囲内での行為。deception は21条の詐術の要件が満たされた旨の認定結果。 -/
structure Act where
  ageAtAct : Nat
  consent : Bool := false
  benefitOnly : Bool := false
  disposal : Disposal := .noGrant
  inBusiness : Bool := false
  deception : Bool := false
  deriving Repr

/-- 民法5条1・3項、6条1項。個別の同意を要するか。 -/
def requiresConsent (a : Act) : Bool :=
  !(adult a.ageAtAct || a.inBusiness || a.benefitOnly || a.disposal.permitted)

/-- 民法5条2項、21条。未成年を理由とする取消しの可否を行為直後に限って判定。 -/
def initiallyVoidable (a : Act) : Bool :=
  requiresConsent a && !a.consent && !a.deception

/-- 許可の目的外である場合と許可がない場合が同じ分岐に入ることも含む完全な条件。 -/
theorem initiallyVoidable_iff (a : Act) :
    initiallyVoidable a = true ↔
      a.ageAtAct < 18 ∧ a.inBusiness = false ∧ a.benefitOnly = false ∧
      (a.disposal = .noGrant ∨ a.disposal = .forPurpose false) ∧
      a.consent = false ∧ a.deception = false := by
  cases a with
  | mk age consent benefit disposal business fraud =>
    cases disposal <;>
      simp [initiallyVoidable, requiresConsent, adult, Disposal.permitted, and_assoc]

theorem protectedExceptions (a : Act)
    (h : a.benefitOnly = true ∨ a.inBusiness = true ∨ a.disposal.permitted = true) :
    requiresConsent a = false ∧ initiallyVoidable a = false := by
  rcases h with h | h | h <;> simp [initiallyVoidable, requiresConsent, h]

/-- 詐術の効果は取消しの阻止。もとの同意要件を変えない。 -/
theorem deceptionBlocks (a : Act) :
    requiresConsent {a with deception := true} = requiresConsent a ∧
    initiallyVoidable {a with deception := true} = false := by
  simp [initiallyVoidable, requiresConsent]

/- 取消権者・相手方への表示等の要件は満たしたと仮定し、明示の取消しと追認を
時系列順に処理する。同一の取消原因だけを追う。催告、法定追認、期間制限は扱わない。 -/

/-- 民法124条。exception は同条2項各号の認定結果。 -/
structure Ratification where
  knowsRight : Bool
  causeEnded : Bool
  exceptionApplies : Bool
  deriving Repr

def ratificationEffective (r : Ratification) : Bool :=
  r.knowsRight && (r.causeEnded || r.exceptionApplies)

inductive Event
  | cancel
  | ratify (r : Ratification)
  deriving Repr

/-- noGround はこの取消原因がないことだけを表す。 -/
inductive Status
  | noGround
  | pending
  | voidFromStart
  | ratified
  deriving DecidableEq, Repr

def initial (a : Act) : Status :=
  if initiallyVoidable a then .pending else .noGround

/-- 民法121・122・124条。効力を生じた取消しと追認を区別。 -/
def step : Status → Event → Status
  | .pending, .cancel => .voidFromStart
  | .pending, .ratify r => if ratificationEffective r then .ratified else .pending
  | s, _ => s

theorem terminal (s : Status) (h : s ≠ .pending) (events : List Event) :
    events.foldl step s = s := by
  induction events with
  | nil => rfl
  | cons e tail ih =>
    have stable : step s e = s := by cases s <;> simp_all [step]
    rw [List.foldl_cons, stable, ih]

/-- 最初に有効な取消しがあれば、その後のどんな列でも遡及的な無効のまま。 -/
theorem cancellationFinal (a : Act) (h : initiallyVoidable a = true) (events : List Event) :
    (Event.cancel :: events).foldl step (initial a) = .voidFromStart := by
  simp only [List.foldl_cons, initial, h, ↓reduceIte, step]
  exact terminal _ (by decide) events

/-- 原因消滅の例外に当たっても、取消権を知らなければ追認の効力は生じない。 -/
theorem ratification_iff (r : Ratification) (events : List Event) :
    (Event.ratify r :: .cancel :: events).foldl step .pending = .ratified ↔
      r.knowsRight = true ∧ (r.causeEnded = true ∨ r.exceptionApplies = true) := by
  by_cases h : ratificationEffective r = true
  · rw [List.foldl_cons, step, if_pos h, terminal _ (by decide)]
    simpa [ratificationEffective] using h
  · rw [List.foldl_cons, step, if_neg h, List.foldl_cons, step, terminal _ (by decide)]
    simpa [ratificationEffective] using h

/-- 民法961〜963条。遺言時の能力を別に入力する。5条の同意判定を適用しない。
方式、受遺者に関する制限等は対象外。 -/
def willCapacity (age : Nat) (capableAtMaking : Bool) : Bool :=
  decide (15 ≤ age) && capableAtMaking

theorem minorWillWindow (age : Nat) (capable : Bool) :
    (adult age = false ∧ willCapacity age capable = true) ↔
    (15 ≤ age ∧ age ≤ 17 ∧ capable = true) := by
  simp [adult, willCapacity, show age < 18 ↔ age ≤ 17 by omega, and_left_comm]

/-- 同じ年齢で財産上の行為に5条の同意が必要でも、遺言にその要件は及ばない。
15〜17歳という年齢帯で二つの判定が併存し得ることを、両方向に証明する。 -/
theorem consentAndWill_iff (age : Nat) :
    (∃ a : Act, a.ageAtAct = age ∧ requiresConsent a = true ∧
      willCapacity a.ageAtAct true = true) ↔ 15 ≤ age ∧ age < 18 := by
  constructor
  · rintro ⟨a, rfl, hc, hw⟩
    simp [requiresConsent, adult] at hc
    simp [willCapacity] at hw
    exact ⟨hw, hc.1.1.1⟩
  · rintro ⟨lo, hi⟩
    exact ⟨{ageAtAct := age}, rfl, by simp [requiresConsent, adult, Disposal.permitted, hi],
      by simp [willCapacity, lo]⟩

/-- 公選法9条。引き続き住所を有した月数（4・5項を反映済み）と、
同一都道府県内での3項の住所特例の成立を入力する。
11条等による権利の停止・欠格がない場合を扱い、名簿登録や投票手続を含めない。 -/
structure Elector where
  age : Nat
  japanese : Bool
  localMonths : Nat
  prefectureContinuity : Bool
  deriving Repr

def nationalVote (e : Elector) : Bool := e.japanese && decide (18 ≤ e.age)
def municipalVote (e : Elector) : Bool := nationalVote e && decide (3 ≤ e.localMonths)
def prefecturalVote (e : Elector) : Bool :=
  nationalVote e && (decide (3 ≤ e.localMonths) || e.prefectureContinuity)

theorem nationalVote_iff (e : Elector) :
    nationalVote e = true ↔ e.japanese = true ∧ adult e.age = true := by
  simp [nationalVote, adult]

theorem prefectureOnly_iff (e : Elector) :
    (prefecturalVote e = true ∧ municipalVote e = false) ↔
    (nationalVote e = true ∧ e.localMonths < 3 ∧ e.prefectureContinuity = true) := by
  by_cases h : 3 ≤ e.localMonths
  · simp [prefecturalVote, municipalVote, h, Nat.not_lt.mpr h]
  · simp [prefecturalVote, municipalVote, h, Nat.lt_of_not_ge h]

/-- 公選法10条1項各号。年齢は同条2項の選挙期日に算定。 -/
inductive Office
  | representatives | councillors | prefecturalAssembly | governor | municipalAssembly | mayor
  deriving DecidableEq, Repr

def candidateAge : Office → Nat
  | .councillors | .governor => 30
  | _ => 25

def candidate (e : Elector) (o : Office) : Bool :=
  e.japanese && decide (candidateAge o ≤ e.age) &&
    match o with
    | .prefecturalAssembly => prefecturalVote e
    | .municipalAssembly => municipalVote e
    | _ => true

/-- 公職6種のどの被選挙要件を満たしても、国政の選挙要件を満たす。 -/
theorem candidateImpliesNationalVote (e : Elector) (o : Office) (h : candidate e o = true) :
    nationalVote e = true := by
  have bound : 25 ≤ candidateAge o := by cases o <;> decide
  simp only [candidate, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (nationalVote_iff e).mpr ⟨h.1.1, by simp only [adult, decide_eq_true_eq]; omega⟩

/-- 全6職の積集合を、年齢と市町村の選挙要件の二つに簡約。 -/
theorem allOffices_iff (e : Elector) :
    (∀ o, candidate e o = true) ↔ 30 ≤ e.age ∧ municipalVote e = true := by
  constructor
  · intro h
    have age := h .councillors
    have vote := h .municipalAssembly
    simp [candidate, candidateAge] at age vote
    exact ⟨age.2, vote.2⟩
  · rintro ⟨h, hv⟩ o
    simp [municipalVote, nationalVote] at hv
    have h25 : 25 ≤ e.age := by omega
    cases o <;> simp [candidate, candidateAge, municipalVote, prefecturalVote,
      nationalVote, hv.1.1, hv.1.2, hv.2, h, h25]

example : initiallyVoidable {ageAtAct := 17, disposal := .forPurpose false} = true := by decide
example : initiallyVoidable {ageAtAct := 17, disposal := .forPurpose true} = false := by decide
example : initiallyVoidable {ageAtAct := 18} = false := by decide
example : marriageAges 18 17 = false ∧ marriageAges 18 18 = true := by decide
example : willCapacity 14 true = false ∧ willCapacity 15 true = true := by decide
example : candidate ⟨25, true, 2, true⟩ .prefecturalAssembly = true ∧
    candidate ⟨25, true, 2, true⟩ .municipalAssembly = false := by decide
example : candidate ⟨29, true, 0, false⟩ .governor = false ∧
    candidate ⟨30, true, 0, false⟩ .governor = true := by decide

end RoppoLean.Capacity
