import Std

/-!
# 各号の適用条件と後続項への参照

* 民法 https://laws.e-gov.go.jp/law/129AC0000000089
  act/1896/089/art-037.md、act/1896/089/art-688.md
* 商法 https://laws.e-gov.go.jp/law/132AC0000000048
  act/1899/048/art-023.md

各号を順に列挙する。登記は該当する全項目を必要とし、清算人の権限や支配人の
禁止は該当する号が一つでもあれば検出する。法的評価を要する事実は入力に限る。
-/

namespace RoppoLean.ListedActs

/-! ## 民法第37条　外国法人の登記

第35条1項ただし書により法律又は条約で認許された外国法人に限定する。
日数は起算と期間計算を反映済みの値。例として3週間を21日、4週間を28日で表せる
場合を扱う。休日による伸長、他法の特例、申請と登記完了の関係は判定しない。
-/

inductive Particular where
  | governingLaw | purpose | name | officeLocation | duration | representative
  deriving DecidableEq

/-- 第1項5号は存続期間の定めがある場合のみ。第6号は氏名・住所をともに含む。 -/
def requiredParticular (fixedTerm : Bool) : Particular → Bool
  | .duration => fixedTerm
  | _ => true

structure Filing where
  day : Nat
  atOfficeLocation : Bool
  recorded : Particular → Bool

/-- 第1項と第6項の新所在地で共通する登記内容。 -/
def detailsComplete (fixedTerm : Bool) (f : Filing) : Prop :=
  ∀ item, requiredParticular fixedTerm item = true → f.recorded item = true

theorem details_iff (fixedTerm : Bool) (f : Filing) :
    detailsComplete fixedTerm f ↔
      f.recorded .governingLaw = true ∧ f.recorded .purpose = true ∧
      f.recorded .name = true ∧ f.recorded .officeLocation = true ∧
      (fixedTerm = true → f.recorded .duration = true) ∧ f.recorded .representative = true := by
  constructor
  · intro h
    exact ⟨h .governingLaw rfl, h .purpose rfl, h .name rfl, h .officeLocation rfl,
      h .duration, h .representative rfl⟩
  · rintro ⟨law, purpose, name, address, term, rep⟩ item h
    cases item <;> simp [requiredParticular] at h <;> solve | assumption | exact term h

/-- 第1項。日本で事務所を設けた場合に一件の登記の所在地・時期・内容を検査。 -/
def openingCheck (fixedTerm : Bool) (f : Filing) : Prop :=
  f.atOfficeLocation = true ∧ f.day ≤ 21 ∧ detailsComplete fixedTerm f

/-- 存続期間の有無だけで判定が変わるのは、他の全条件が整い5号だけを欠く場合。 -/
theorem duration_decisive (f : Filing) :
    (openingCheck false f ∧ ¬ openingCheck true f) ↔
      openingCheck false f ∧ f.recorded .duration = false := by
  simp only [openingCheck, details_iff]
  grind

/-- 第2・3項。変更には1項各号の事項の変更（期間の設定・廃止を含む）を入力。
第3項の変更・取消しの対象は同項の仮処分命令。 -/
inductive RegistryEvent where
  | change (item : Particular)
  | suspensionOrder | substituteOrder | orderModification | orderRevocation

/-- 登記を要する上記事由について第2・3項で明記した期限だけを返す。
none はこの二項から具体的な日数を算出しないことを示す。 -/
def explicitLimit : RegistryEvent → Option Nat
  | .change _ => some 21
  | _ => none

/-- 第4項。外国で生じた場合の通知到達前には起算日を返さない。 -/
def periodStart (foreign : Bool) (occurred : Nat) (notice : Option Nat) : Option Nat :=
  if foreign then notice else some occurred

/-- 第2項後段、第3項後段。履歴上の登記時を境にした第三者対抗の制限のみを扱う。
第5項の法人の成立否認とは区別。番号は同日内でも前後を区別する。 -/
def opposabilityBar (event : RegistryEvent) (registered : Option Nat) (now : Nat) : Prop :=
  match event with
  | .change _ | .suspensionOrder | .substituteOrder | .orderModification | .orderRevocation =>
    ¬ ∃ d, registered = some d ∧ d ≤ now

theorem registration_limit_iff (event : RegistryEvent) :
    explicitLimit event = some 21 ↔ ∃ item, event = .change item := by
  cases event <;> simp [explicitLimit]

/-- 具体的な登記期間の規定が違っても、登記前の対抗制限は同じ。 -/
theorem opposability_cutoff (event : RegistryEvent) (d t : Nat) :
    opposabilityBar event (some d) t ↔ t < d := by
  cases event <;> simp [opposabilityBar]

theorem foreign_start_iff (occurred t : Nat) (notice : Option Nat) :
    periodStart true occurred notice = some t ↔ ∃ d, notice = some d ∧ t = d := by
  simp [periodStart]

/-- 第5項。初めて国内に事務所を設けた場合の第三者による成立否認の可能性。 -/
def formationChallenge (firstOffice : Bool) (localRegistration : Option Nat) (now : Nat) : Prop :=
  firstOffice = true ∧ ¬ ∃ d, localRegistration = some d ∧ d ≤ now

theorem challenge_ends (first : Bool) (d t : Nat) :
    formationChallenge first (some d) t ↔ first = true ∧ t < d := by
  simp [formationChallenge]

/-- 第6・7項。移転の登記を旧所在地又は同一管轄で行った日を与える。
同一管轄なら移転登記で足りる。別管轄なら新所在地にも第1項各号の登記が必要。 -/
def moveCheck (sameRegistry fixedTerm : Bool) (moveDay : Nat) (newFiling : Option Filing) : Prop :=
  moveDay ≤ 21 ∧ (sameRegistry = false →
    ∃ f, newFiling = some f ∧ f.atOfficeLocation = true ∧ f.day ≤ 28 ∧ detailsComplete fixedTerm f)

theorem no_new_filing_iff (same fixedTerm : Bool) (day : Nat) :
    moveCheck same fixedTerm day none ↔ day ≤ 21 ∧ same = true := by
  cases same <;> simp [moveCheck]

theorem additional_week (fixedTerm : Bool) (f : Filing) (moveDay : Nat)
    (timely : moveDay ≤ 21) :
    (moveCheck false fixedTerm moveDay (some f) ∧ ¬ openingCheck fixedTerm f) ↔
      f.atOfficeLocation = true ∧ 21 < f.day ∧ f.day ≤ 28 ∧ detailsComplete fixedTerm f := by
  simp [moveCheck, openingCheck, timely]
  grind

/-- 第8項。代表者による登記懈怠が認定された場合の過料の上限だけを検査する。 -/
def penaltyCeiling (neglected : Bool) (yen : Nat) : Prop :=
  neglected = true → yen ≤ 500000

theorem ceiling_breach (neglected : Bool) (yen : Nat) :
    ¬ penaltyCeiling neglected yen ↔ neglected = true ∧ 500000 < yen := by
  cases neglected <;> simp [penaltyCeiling]

/-! ## 民法第688条　組合の清算 -/

inductive LiquidationDuty where
  | concludeBusiness | collectAndPay | deliverResidue
  deriving DecidableEq

/-- 第1項2号は取立てと弁済の双方を含む。各入力は当該職務の履行の認定結果。 -/
def dutyDone (closed collected paid delivered : Bool) : LiquidationDuty → Bool
  | .concludeBusiness => closed
  | .collectAndPay => collected && paid
  | .deliverResidue => delivered

theorem all_duties_iff (c r p d : Bool) :
    (∀ k, dutyDone c r p d k = true) ↔ c = true ∧ r = true ∧ p = true ∧ d = true := by
  constructor
  · intro h
    have both := (Bool.and_eq_true _ _).mp (h .collectAndPay)
    exact ⟨h .concludeBusiness, both.1, both.2, h .deliverResidue⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩ k
    cases k <;> rfl

/-- 第2項。行為ごとの必要性を受け取る。三職務の全部に必要であることは要しない。 -/
def liquidationPower {Action : Type} (necessary : Action → LiquidationDuty → Prop)
    (a : Action) : Prop := ∃ task, necessary a task

theorem power_iff {A : Type} (n : A → LiquidationDuty → Prop) (a : A) :
    liquidationPower n a ↔ n a .concludeBusiness ∨ n a .collectAndPay ∨ n a .deliverResidue := by
  constructor
  · rintro ⟨k, h⟩
    cases k <;> simp [h]
  · rintro (h | h | h)
    · exact ⟨.concludeBusiness, h⟩
    · exact ⟨.collectAndPay, h⟩
    · exact ⟨.deliverResidue, h⟩

/-- 第3項。同一単位で評価した各組合員の出資価額を順に与える。
残余財産の額に出資価額を乗じて分子とし、出資総額を共通分母とする。
総額ゼロの場合の分割、現物分割、端数処理は扱わない。 -/
def proportionalShares (residue : Nat) (values : List Nat) : Option (List Nat × Nat) :=
  if values.sum = 0 then none else some (values.map (fun v => residue * v), values.sum)

theorem shares_conserved (residue : Nat) (values nums : List Nat) (den : Nat)
    (h : proportionalShares residue values = some (nums, den)) :
    0 < den ∧ nums.length = values.length ∧ nums.sum = residue * den := by
  unfold proportionalShares at h
  split at h
  · contradiction
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by omega, by simp, ?_⟩
    have total (vs : List Nat) : (vs.map (fun v => residue * v)).sum = residue * vs.sum := by
      induction vs with
      | nil => simp
      | cons x xs ih => simp [ih, Nat.mul_add]
    exact total values

/-! ## 商法第23条　支配人の競業禁止

支配人の一つの行為について複数の号が重なることを許し、商人の許可が
どの行為に及ぶかは各号ごとに外部で認定する。 -/

inductive Restriction where
  | ownBusiness | competingTrade | employee | officer
  deriving DecidableEq

structure ManagerAct where
  carriesOnBusiness : Bool
  sameLineTrade : Bool
  forSelf : Bool
  forThirdParty : Bool
  otherMerchantEmployee : Bool
  companyEmployee : Bool
  foreignCompanyEmployee : Bool
  director : Bool
  executiveOfficer : Bool
  managingMember : Bool

def covered (a : ManagerAct) : Restriction → Bool
  | .ownBusiness => a.carriesOnBusiness
  | .competingTrade => a.sameLineTrade && (a.forSelf || a.forThirdParty)
  | .employee => a.otherMerchantEmployee || a.companyEmployee || a.foreignCompanyEmployee
  | .officer => a.director || a.executiveOfficer || a.managingMember

def violation (a : ManagerAct) (permission : Restriction → Bool) (k : Restriction) : Bool :=
  covered a k && !permission k

def anyViolation (a : ManagerAct) (permission : Restriction → Bool) : Bool :=
  [Restriction.ownBusiness, .competingTrade, .employee, .officer].any (violation a permission)

theorem any_violation_iff (a : ManagerAct) (p : Restriction → Bool) :
    anyViolation a p = true ↔ ∃ k, covered a k = true ∧ p k = false := by
  simp only [anyViolation, List.any_eq_true, violation, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨k, _, h⟩
    exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    exact ⟨k, by cases k <;> simp, h⟩

/-- 第2項。支配人又は第三者が当該取引で得たと認定された利益額。
推定額と最終認容額は別で、none は第2項の推定が働かないことだけを表す。 -/
def presumedLoss (a : ManagerAct) (permission : Restriction → Bool) (gain : Nat) : Option Nat :=
  if violation a permission .competingTrade then some gain else none

theorem presumption_iff (a : ManagerAct) (p : Restriction → Bool) (gain amount : Nat) :
    presumedLoss a p gain = some amount ↔
      a.sameLineTrade = true ∧ (a.forSelf = true ∨ a.forThirdParty = true) ∧
      p .competingTrade = false ∧ gain = amount := by
  simp [presumedLoss, violation, covered, and_assoc]

theorem violation_without_presumption (a : ManagerAct) (p : Restriction → Bool) (gain : Nat)
    (h : anyViolation a p = true) (none : presumedLoss a p gain = Option.none) :
    ∃ k, k ≠ Restriction.competingTrade ∧ violation a p k = true := by
  obtain ⟨k, hc, hp⟩ := (any_violation_iff a p).mp h
  have hv : violation a p k = true := by simp [violation, hc, hp]
  refine ⟨k, ?_, hv⟩
  rintro rfl
  simp [presumedLoss, hv] at none

end RoppoLean.ListedActs
