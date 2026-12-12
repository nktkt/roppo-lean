import Std

/-!
# 日本国憲法第87～94条・第97～103条の条件と効果

* 原文は lexifina/japan-law の constitution/1946/art-087.md ～ art-094.md と
  art-097.md ～ art-103.md。第95・96条は Constitution.lean で扱う。
* 衆議院掲載本文及び公布日・施行日
  https://www.shugiin.go.jp/internet/itdb_annai.nsf/html/statics/shiryo/dl-constitution.htm

各条のうち明示した要件を対象とする。事実認定や「公の支配」「地方自治の本旨」
「憲法に反する」等の法的評価は入力として与える。許容・禁止・義務の範囲は
当該規定に限る。現実に義務が守られているとは仮定しない。
一覧を渡す箇所で全件について結論するには、対象が漏れなく入力される必要がある。
-/

namespace RoppoLean.ConstitutionV

/-! ## 財政 -/

/-- 第87条。時点は出来事の順序番号。同日中でも異なる出来事を区別する。 -/
structure ReservePayment where
  unexpectedShortfall : Bool
  establishedByDietVote : Bool
  cabinetResponsible : Bool
  spentAt : Nat
  dietApprovalsForThisPayment : List Nat

/-- 予備費の設置・支出についての第1項の条件。 -/
def ReserveUse (p : ReservePayment) : Prop :=
  p.unexpectedShortfall ∧ p.establishedByDietVote ∧ p.cabinetResponsible

/-- 第2項は個々の支出について別途課す。事後承諾がない場合の支出の効力は扱わない。 -/
def ReserveApproved (ps : List ReservePayment) : Prop :=
  ∀ p ∈ ps, ∃ t ∈ p.dietApprovalsForThisPayment, p.spentAt < t

/-- 第1項を満たしていても、当該支出に対する事前の承諾だけでは全件の事後承諾を満たせない。 -/
theorem priorVoteInsufficient (p : ReservePayment) (ps : List ReservePayment)
    (h : ReserveUse p) (early : ∀ t ∈ p.dietApprovalsForThisPayment, t ≤ p.spentAt) :
    ReserveUse p ∧ ¬ ReserveApproved (p :: ps) := by
  refine ⟨h, fun ok => ?_⟩
  obtain ⟨t, ht, later⟩ := ok p (by simp)
  exact Nat.not_lt_of_ge (early t ht) later

theorem reserveAppend (xs ys : List ReservePayment) :
    ReserveApproved (xs ++ ys) ↔ ReserveApproved xs ∧ ReserveApproved ys := by
  simp [ReserveApproved, or_imp, forall_and]

/-- 第88条。皇室財産の各要素は国に属するか、皇室費用の各要素は
予算計上・国会議決の両方を経たかを記録する。 -/
structure ImperialAccounts where
  stateOwned : List Bool
  expenses : List (Bool × Bool)

def imperialCheck (a : ImperialAccounts) : Bool :=
  a.stateOwned.all id && a.expenses.all (fun e => e.1 && e.2)

theorem imperialCheck_iff (a : ImperialAccounts) :
    imperialCheck a = true ↔
      (∀ b ∈ a.stateOwned, b = true) ∧
      (∀ e ∈ a.expenses, e.1 = true ∧ e.2 = true) := by
  simp [imperialCheck, List.all_eq_true]

/-- 第89条。公金等の支出又は利用への提供について、宗教上の組織・団体の
使用・便益・維持という目的と、慈善・教育・博愛の事業への提供は重なり得る。 -/
structure PublicProvision where
  religiousPurpose : Bool
  charityEducationOrBenevolence : Bool
  underPublicControl : Bool

def ProhibitedProvision (p : PublicProvision) : Prop :=
  p.religiousPurpose ∨ (p.charityEducationOrBenevolence ∧ ¬p.underPublicControl)

/-- 公の支配の有無が結論を変えるのは、宗教目的がなく、列挙された事業に当たる場合。 -/
theorem controlDecisive (religion project : Bool) :
    (ProhibitedProvision ⟨religion, project, false⟩ ∧
      ¬ ProhibitedProvision ⟨religion, project, true⟩) ↔
    religion = false ∧ project = true := by
  cases religion <;> cases project <;> simp [ProhibitedProvision]

/-- 第90条。検査対象となる各年度の国の収入支出の決算。提出先は国会。
検査報告は同じ決算についてのもの。 -/
structure AnnualAccount where
  fiscalYear : Nat
  examinedByBoard : Bool
  cabinetFiledIn : Nat
  accompaniedByReport : Bool

def AccountsDuty (accounts : List AnnualAccount) (organizationByLaw powersByLaw : Bool) : Prop :=
  organizationByLaw ∧ powersByLaw ∧ ∀ a ∈ accounts,
    a.examinedByBoard ∧ a.cabinetFiledIn = a.fiscalYear + 1 ∧ a.accompaniedByReport

/-- 別年度の決算を単一年度にまとめて提出するだけでは、両方の「次の年度」を満たせない。 -/
theorem distinctFilingYears {xs : List AnnualAccount} {org powers : Bool}
    (h : AccountsDuty xs org powers) {a b : AnnualAccount}
    (ha : a ∈ xs) (hb : b ∈ xs) (earlier : a.fiscalYear < b.fiscalYear) :
    a.cabinetFiledIn < b.cabinetFiledIn := by
  rw [(h.2.2 a ha).2.1, (h.2.2 b hb).2.1]
  omega

/-- 第91条。内閣の財政報告を年別・相手別に数える。兼用の報告は双方に数える。
定期性は回数とは別に外部で確認する。 -/
structure FiscalReports where
  regular : Bool
  toDiet : Nat → Nat
  toPublic : Nat → Nat

def ReportingDuty (r : FiscalReports) (first stop : Nat) : Prop :=
  r.regular ∧ ∀ y, first ≤ y → y < stop → 1 ≤ r.toDiet y ∧ 1 ≤ r.toPublic y

/-- 連続する二期間の検査は全期間の検査と同値。別年の報告で欠落を埋めることはできない。 -/
theorem reportingSplit (r : FiscalReports) {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    ReportingDuty r a c ↔ ReportingDuty r a b ∧ ReportingDuty r b c := by
  constructor
  · rintro ⟨reg, h⟩
    exact ⟨⟨reg, fun y h₁ h₂ => h y h₁ (by omega)⟩,
      ⟨reg, fun y h₁ h₂ => h y (by omega) h₂⟩⟩
  · rintro ⟨⟨reg, left⟩, ⟨_, right⟩⟩
    refine ⟨reg, fun y lo hi => ?_⟩
    by_cases h : y < b
    · exact left y lo h
    · exact right y (by omega) hi

/-! ## 地方自治 -/

/-- 第92条。組織・運営の対象事項ごとに、法律による規律と自治の本旨の両条件を課す。 -/
structure LocalMatter where
  governedByAct : Bool
  groundedInAutonomy : Bool

def LocalBasis (matters : List LocalMatter) : Prop :=
  ∀ m ∈ matters, m.governedByAct ∧ m.groundedInAutonomy

/-- 全件に法律の根拠があっても、自治の本旨に基づかない事項が一つあれば要件を欠く。 -/
theorem autonomyStillRequired (xs : List LocalMatter)
    (law : ∀ m ∈ xs, m.governedByAct = true) :
    ¬LocalBasis xs ↔ ∃ m ∈ xs, m.groundedInAutonomy = false := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hnone
    apply h
    intro m hm
    refine ⟨law m hm, ?_⟩
    cases ha : m.groundedInAutonomy with
    | true => rfl
    | false => exact False.elim (hnone ⟨m, hm, ha⟩)
  · rintro ⟨m, hm, bad⟩ all
    have good := (all m hm).2
    simp [bad] at good

/-- 第93条。対象の地方公共団体ごとに役職を分類する。 -/
inductive LocalOffice where
  | chief
  | assemblyMember
  | otherOfficer (designatedByAct : Bool)

/-- 同一団体の住民による直接選挙を要する役職。 -/
def requiresDirectVote : LocalOffice → Bool
  | .chief | .assemblyMember => true
  | .otherOfficer designated => designated

/-- 第93条。directByResidents は該当する役職の全在職者をその団体の住民が
直接選挙したこととする。在職者がいない役職については真となる。 -/
def LocalInstitutions (assemblyByLaw : Bool) (directByResidents : LocalOffice → Prop) : Prop :=
  assemblyByLaw ∧ ∀ role, requiresDirectVote role → directByResidents role

/-- 法律に従った議事機関の設置に加え、直接選挙を必須とする類型をちょうど抽出する。 -/
theorem localElections_iff (assembly : Bool) (vote : LocalOffice → Prop) :
    LocalInstitutions assembly vote ↔
      assembly ∧ vote .chief ∧ vote .assemblyMember ∧ vote (.otherOfficer true) := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨a, h .chief rfl, h .assemblyMember rfl, h (.otherOfficer true) rfl⟩
  · rintro ⟨a, c, m, o⟩
    refine ⟨a, ?_⟩
    intro role h
    cases role with
    | chief => exact c
    | assemblyMember => exact m
    | otherOfficer designated =>
      cases designated
      · contradiction
      · exact o

/-- 第94条。一般的な権能の列挙。個別の行政行為の適法性は別問題。 -/
inductive LocalPower where
  | propertyManagement
  | localAffairs
  | administration
  | ordinance
  deriving DecidableEq

def enumeratedPower (p : LocalPower) (ordinanceWithinLaw : Bool) : Bool :=
  match p with
  | .ordinance => ordinanceWithinLaw
  | _ => true

theorem ordinanceQualification (p : LocalPower) :
    enumeratedPower p true ≠ enumeratedPower p false ↔ p = .ordinance := by
  cases p <;> simp [enumeratedPower]

/-! ## 最高法規 -/

/-- 第97条。保障された基本的人権について、現在を0、将来を正の番号として、
永久性と不可侵性の規範的側面を表現する。実際の歴史的経緯や侵害の認定は扱わない。 -/
def Entrusted (guaranteed : Nat → Prop) (mustRespect : Nat → Nat → Prop) : Prop :=
  ∀ right, guaranteed right → ∀ generation, mustRespect right generation

/-- 将来のどこかで保護義務がすべて消えるという期限を置くことはできない。 -/
theorem noExpiry {rights : Nat → Prop} {respect : Nat → Nat → Prop}
    (h : Entrusted rights respect) {r : Nat} (hr : rights r) :
    ¬∃ cutoff, ∀ g, cutoff < g → ¬respect r g := by
  rintro ⟨c, claims⟩
  exact claims (c + 1) (Nat.lt_succ_self c) (h r hr (c + 1))

/-- 第98条1項。法律・命令・詔勅その他の国務行為を部分に分けて扱う。
個々の部分の抵触は外部で判定する。非抵触部分の有効性はこの条項だけから推論しない。 -/
def Supremacy {Part : Type} (conflicts effective : Part → Prop) : Prop :=
  ∀ p, conflicts p → ¬effective p

/-- ある行為全体の抵触と部分的な抵触の双方に適用できる。 -/
theorem invalidOnConflict {Part : Type} {bad valid : Part → Prop}
    (h : Supremacy bad valid) (scope : Part → Prop) (allBad : ∀ p, scope p → bad p) :
    ¬∃ p, scope p ∧ valid p := by
  rintro ⟨p, hp, hv⟩
  exact h p (allBad p hp) hv

/-- 第98条2項。条約と国際法規の分類が重なる場合も含める。 -/
def InternationalDuty {Rule : Type} (concludedByJapan establishedLaw faithful : Rule → Prop) :
    Prop := ∀ r, concludedByJapan r ∨ establishedLaw r → faithful r

theorem internationalDuty_iff {Rule : Type} (treaty law faithful : Rule → Prop) :
    InternationalDuty treaty law faithful ↔
      (∀ r, treaty r → faithful r) ∧ (∀ r, law r → faithful r) := by
  simp [InternationalDuty, or_imp, forall_and]

/-- 第99条。列挙された資格を複数兼ねることを許す。対象外の者の他の義務には触れない。 -/
inductive ConstitutionalRole where
  | emperor | regent | minister | legislator | judge | otherPublicOfficial

def DefenseDuty (roles : List ConstitutionalRole) (respect defend : Prop) : Prop :=
  ∀ _ ∈ roles, respect ∧ defend

/-- 義務の対象となる資格を一つでも持てば、尊重と擁護の一方だけでは履行にならない。 -/
theorem defenseBreach (roles : List ConstitutionalRole) (respect defend : Prop) :
    ¬DefenseDuty roles respect defend ↔ roles ≠ [] ∧ (¬respect ∨ ¬defend) := by
  cases roles with
  | nil => simp [DefenseDuty]
  | cons r rs =>
    classical
    constructor
    · intro h
      exact ⟨by simp, Classical.or_iff_not_imp_left.mpr fun hn hd =>
        h (fun _ _ => ⟨Classical.byContradiction hn, hd⟩)⟩
    · rintro ⟨_, h⟩ ok
      exact h.elim (fun no => no (ok r (by simp)).1) (fun no => no (ok r (by simp)).2)

/-! ## 補則 -/

/-- 第100条1項。公布日と同じ日付（3日）を持つ月を年月の通し番号で扱う。
月は1から12とし、年月日の妥当性や一般的な月末の期間計算は扱わない。 -/
def constitutionStartMonth : Nat := 1946 * 12 + (11 - 1) + 6

theorem startInMay (year month : Nat) (hm : 1 ≤ month) (hm' : month ≤ 12) :
    year * 12 + (month - 1) = constitutionStartMonth ↔ year = 1947 ∧ month = 5 := by
  unfold constitutionStartMonth
  omega

/-- 第100条2項。必要性は施行のためのもの。elapsed は公布日から満何か月が経過したかを表す。 -/
inductive Preparation where
  | legislation (needed : Bool)
  | councillorsElection
  | dietConvocationProcedure
  | otherProcedure (needed : Bool)

def earlyPreparation (elapsed : Nat) (step : Preparation) : Bool :=
  decide (elapsed < 6) &&
    match step with
    | .legislation needed | .otherProcedure needed => needed
    | .councillorsElection | .dietConvocationProcedure => true

theorem earlyWindow (elapsed : Nat) :
    (∃ step, earlyPreparation elapsed step = true) ↔ elapsed ≤ 5 := by
  constructor
  · rintro ⟨step, h⟩
    have lt := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
    omega
  · intro le
    exact ⟨.councillorsElection, by simp [earlyPreparation, show elapsed < 6 by omega]⟩

/-- 第101条。時点は同じ基準から数える。成立時点が判明している履歴に対し、
施行から参議院の成立までの間に限り衆議院が国会の権限を行う。 -/
def LowerActsAsDiet (start formed query : Nat) : Prop :=
  start < formed ∧ start ≤ query ∧ query < formed

theorem interimWindow (start formed : Nat) :
    (∃ query, LowerActsAsDiet start formed query) ↔ start < formed := by
  constructor
  · rintro ⟨_, h⟩
    exact h.1
  · intro lt
    exact ⟨start, lt, Nat.le_refl _, lt⟩

/-- 施行と成立が同時又は成立が先なら、代行日数は自然数の差で0となる。 -/
theorem interimDays (start formed query : Nat) :
    LowerActsAsDiet start formed query ↔
      ∃ elapsed, elapsed < formed - start ∧ query = start + elapsed := by
  unfold LowerActsAsDiet
  constructor
  · intro h
    exact ⟨query - start, by omega, by omega⟩
  · rintro ⟨e, bound, he⟩
    omega

theorem interimEnds {start formed query : Nat} (passed : formed ≤ query) :
    ¬LowerActsAsDiet start formed query := by
  exact fun h => Nat.not_lt_of_ge passed h.2.2

/-- 第102条。第1期参議院の法定の選定方法による短期組を人数で表す。
短期組以外の任期の長さや具体的な選定方法はこの条からは決めない。 -/
def FirstCohort (total short termYears : Nat) (selectedUnderLaw : Bool) : Prop :=
  2 * short = total ∧ termYears = 3 ∧ selectedUnderLaw

theorem firstCohort_iff (total short years : Nat) (legal : Bool) :
    FirstCohort total short years legal ↔
      total % 2 = 0 ∧ short = total / 2 ∧ years = 3 ∧ legal = true := by
  cases legal <;> simp [FirstCohort] <;> omega

/-- 第103条。施行時に在職し、新憲法に対応する地位がある公務員に限定。
後任者の選挙・任命は新憲法によるもの。後任決定時の判定ではその直前まで在職して
いる場合に限る。特別法の内容や他の退職原因は判定しない。 -/
inductive Successor where
  | none | elected | appointed
  deriving DecidableEq

inductive OfficeEffect where
  | noAutomaticLoss | automaticLoss | consultSpecialAct
  deriving DecidableEq

def transitionEffect (specialLaw : Bool) (successor : Successor) : OfficeEffect :=
  match successor with
  | .elected | .appointed => .automaticLoss
  | .none => if specialLaw then .consultSpecialAct else .noAutomaticLoss

/-- 施行自体による当然失職を否定できるのは、特別の定めも後任者もない場合。
特別法の定めと後任者の有無は別の条件として扱う。 -/
theorem transitionCases (special : Bool) (s : Successor) :
    (transitionEffect special s = .noAutomaticLoss ↔ special = false ∧ s = .none) ∧
    (transitionEffect special s = .automaticLoss ↔ s ≠ .none) ∧
    (transitionEffect special s = .consultSpecialAct ↔ special = true ∧ s = .none) := by
  cases s <;> cases special <;> simp [transitionEffect]

end RoppoLean.ConstitutionV
