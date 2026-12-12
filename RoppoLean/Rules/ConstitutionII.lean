import Std

/-!
# 日本国憲法第21条から第40条まで

出典は固定した constitution/1946/art-021.md 〜 art-040.md と衆議院掲載の日本国憲法。
https://www.shugiin.go.jp/internet/itdb_annai.nsf/html/statics/shiryo/dl-constitution.htm

個々の条文から取り出した条件を、義務・保障の対象とその充足、禁止、請求の契機に
分ける。Bool の入力は事実や法的評価が確定している場合を表す。未確定を false
と扱ってはいけない。限定のある規定で条件が成立しない場合、他の条文・法律による
保障については結論しない。個々の制約の合憲性や救済の成否を決めるものではない。
-/

namespace RoppoLean.ConstitutionII

/-! ### 第21条 -/

inductive Expression
  | assembly | association | speech | press | other
  deriving DecidableEq, Repr

/-- 1項の各表現類型での保障、2項の検閲禁止と通信の秘密を別々に検査する。
「その他」は列挙外のすべての表現に対する保障の集約値。 -/
def expressionGuarantees (secure : Expression → Bool) (censorship secretBreach : Bool) : Bool :=
  [Expression.assembly, .association, .speech, .press, .other].all secure &&
    !censorship && !secretBreach

theorem expression_iff (secure : Expression → Bool) (c s : Bool) :
    expressionGuarantees secure c s = true ↔
      (∀ k, secure k = true) ∧ c = false ∧ s = false := by
  simp only [expressionGuarantees, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨⟨h, hc⟩, hs⟩
    exact ⟨fun k => h k (by cases k <;> simp), hc, hs⟩
  · rintro ⟨h, hc, hs⟩
    exact ⟨⟨fun k _ => h k, hc⟩, hs⟩

/-! ### 第22条 -/

inductive Choice
  | residence | relocation | occupation | emigration | expatriation
  deriving DecidableEq, Repr

/-- 第1項に明記された公共の福祉の留保だけを表す。第2項に同じ留保を追加しない。 -/
def choiceCovered (choice : Choice) (welfareConflict : Bool) : Bool :=
  match choice with
  | .residence | .relocation | .occupation => !welfareConflict
  | .emigration | .expatriation => true

theorem welfareIndependent_iff (k : Choice) :
    (∀ c, choiceCovered k c = true) ↔ k = .emigration ∨ k = .expatriation := by
  cases k <;> decide

/-! ### 第23条 -/

/-- 一つの学問上の活動に複数の制約があるとき、各制約が学問の自由を侵害するかを
外部で評価する。どの活動が学問に当たるかや、大学の自治の範囲は仮定しない。 -/
def academicFreedom {α : Type} (infringes : α → Bool) (measures : List α) : Bool :=
  !(measures.any infringes)

/-- 活動ごとの検査をまとめて実行しても、どちらかの活動への侵害は埋没しない。 -/
theorem academicFailure_iff {α : Type} (f : α → Bool) (xs ys : List α) :
    academicFreedom f (xs ++ ys) = false ↔
    (∃ x ∈ xs, f x = true) ∨ (∃ y ∈ ys, f y = true) := by
  simp only [academicFreedom, Bool.not_eq_false', List.any_append, Bool.or_eq_true, List.any_eq_true]

/-! ### 第24条 -/

/-- 当事者双方の合意、第三者の意思による支配の排除と、維持段階での同権・協力。
当事者の範囲や届出等の成立要件の解釈はこの検査に含めない。 -/
def marriagePrinciples (a b thirdPartyVeto equalRights cooperate : Bool) : Bool :=
  a && b && !thirdPartyVeto && equalRights && cooperate

inductive FamilyMatter
  | choiceOfSpouse | property | succession | home | divorce | other
  deriving DecidableEq, Repr

/-- 各分野の立法が個人の尊厳と両性の本質的平等に立脚すること。 -/
def familyLegislation (dignity equality : FamilyMatter → Bool) : Prop :=
  ∀ k, dignity k = true ∧ equality k = true

theorem familyPrinciples_iff (a b veto eq co : Bool) (d e : FamilyMatter → Bool) :
    (marriagePrinciples a b veto eq co = true ∧ familyLegislation d e) ↔
    (marriagePrinciples b a veto eq co = true ∧
      (∀ k, d k = true) ∧ (∀ k, e k = true)) := by
  have swap : marriagePrinciples a b veto eq co = marriagePrinciples b a veto eq co := by
    simp only [marriagePrinciples, Bool.and_comm a b]
  rw [swap]
  simp only [familyLegislation, forall_and]

/-! ### 第25条 -/

/-- 健康で文化的な最低限度の生活への権利の保障。水準の評価は入力。 -/
def subsistenceRight (citizen healthy cultural minimum : Bool) : Bool :=
  !citizen || (healthy && cultural && minimum)

inductive PublicEffort
  | welfare | socialSecurity | publicHealth
  deriving DecidableEq, Repr

/-- 国の努力義務。改善の結果と努力の有無を区別する。α は生活部面の集合。 -/
def stateEfforts {α : Type} (effort : α → PublicEffort → Bool) : Prop :=
  ∀ a k, effort a k = true

/-- 国民について個人の権利の検査を通っても、一部門の努力欠如は残り得る。
全生活部面を調べた場合に限り、2項の不充足と具体的な欠落の存在が同値になる。 -/
theorem effortsGap {α : Type} (effort : α → PublicEffort → Bool) (h c m : Bool) :
    (subsistenceRight true h c m = true ∧ ¬ stateEfforts effort) ↔
      h = true ∧ c = true ∧ m = true ∧ ∃ a k, effort a k = false := by
  simp [subsistenceRight, stateEfforts, and_assoc]

/-! ### 第26条 -/

/-- 法律に従い、本人の能力に応じてひとしく受けられるか。
保護者の普通教育を受けさせる義務、義務教育の無償は独立に検査する。
無償の対象と費目の範囲は外部認定。 -/
structure Schooling where
  learnerCitizen : Bool
  equalAccessByAbility : Bool
  citizenGuardian : Bool
  protectedChild : Bool
  ordinaryEducation : Bool
  compulsory : Bool
  free : Bool

def educationChecks (s : Schooling) : Bool :=
  (!s.learnerCitizen || s.equalAccessByAbility) &&
  (!(s.citizenGuardian && s.protectedChild) || s.ordinaryEducation) &&
  (!s.compulsory || s.free)

theorem educationFailure_iff (s : Schooling) :
    educationChecks s = false ↔
      (s.learnerCitizen = true ∧ s.equalAccessByAbility = false) ∨
      (s.citizenGuardian = true ∧ s.protectedChild = true ∧ s.ordinaryEducation = false) ∨
      (s.compulsory = true ∧ s.free = false) := by
  simp only [educationChecks, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
    Bool.and_eq_true, or_assoc, and_assoc]

/-! ### 第27条 -/

inductive WorkStandard
  | wage | hours | rest | other
  deriving DecidableEq, Repr

/-- 1項は勤労の権利と義務の制度上の承認。個人に就労を強制する命題を含まない。
2項は基準の法定、3項は児童の酷使の禁止。 -/
def labourChecks (citizen right duty child overwork : Bool)
    (statutory : WorkStandard → Bool) : Bool :=
  (!citizen || (right && duty)) &&
  [WorkStandard.wage, .hours, .rest, .other].all statutory && !(child && overwork)

theorem labourConsequences (c r d h o : Bool) (law : WorkStandard → Bool)
    (ok : labourChecks c r d h o law = true) :
    (c = true → r = true ∧ d = true) ∧
    (∀ k, law k = true) ∧ (h = true → o = false) := by
  simp only [labourChecks, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨rights, standards⟩, protection⟩ := ok
  refine ⟨?_, fun k => standards k (by cases k <;> simp), ?_⟩
  · intro citizen
    simpa [citizen] using rights
  · intro child
    simpa [child] using protection

/-! ### 第28条 -/

inductive CollectiveRight
  | organize | bargain | otherAction
  deriving DecidableEq, Repr

/-- 勤労者性を前提に団結・団体交渉・その他の団体行動を区別する。
対象行動の権利該当性と個別制約の評価は外部入力。 -/
def collectiveRights (worker : Bool) (secure : CollectiveRight → Bool) : Bool :=
  !worker || (secure .organize && secure .bargain && secure .otherAction)

theorem collectiveGap_iff (w : Bool) (f : CollectiveRight → Bool) :
    collectiveRights w f = false ↔ w = true ∧ ∃ k, f k = false := by
  simp only [collectiveRights, Bool.or_eq_false_iff, Bool.not_eq_false',
    Bool.and_eq_false_iff]
  constructor
  · rintro ⟨hw, (ha | hb) | hc⟩
    · exact ⟨hw, .organize, ha⟩
    · exact ⟨hw, .bargain, hb⟩
    · exact ⟨hw, .otherAction, hc⟩
  · rintro ⟨hw, k, hk⟩
    exact ⟨hw, by cases k <;> simp [hk]⟩

/-! ### 第29条 -/

/-- 1項の不可侵、2項の法律による内容形成と公共の福祉への適合、3項の私有財産
の公共利用に必要な目的と正当な補償。利用の要件は一般の権利制限と区別する。 -/
def propertyChecks (infringed statutory welfare usePrivate publicPurpose justComp : Bool) : Bool :=
  !infringed && statutory && welfare && (!usePrivate || (publicPurpose && justComp))

theorem propertyUseGap_iff (i l w p c : Bool) :
    (propertyChecks i l w false p c = true ∧ propertyChecks i l w true p c = false) ↔
    i = false ∧ l = true ∧ w = true ∧ (p = false ∨ c = false) := by
  cases i <;> cases l <;> cases w <;> cases p <;> simp [propertyChecks]

/-! ### 第30条 -/

/-- 国民の納税義務。法律が当該人に課す義務の有無を各税目別に入力する。
国民以外の義務や金額計算、納期限の判断はここに含めない。 -/
def taxDuties {α : Type} (citizen : Bool) (imposed fulfilled : α → Bool) (taxes : List α) : Bool :=
  !citizen || taxes.all (fun t => !imposed t || fulfilled t)

theorem taxArrears_iff {α : Type} (c : Bool) (imposed fulfilled : α → Bool) (taxes : List α) :
    taxDuties c imposed fulfilled taxes = false ↔
      c = true ∧ ∃ t ∈ taxes, imposed t = true ∧ fulfilled t = false := by
  simp [taxDuties, List.all_eq_false]

/-! ### 第31条 -/

inductive Consequence
  | lossOfLife | lossOfLiberty | otherPenalty | outside
  deriving DecidableEq, Repr

/-- 生命・自由の剝奪やその他の刑罰について、法律の定める手続を経たか。
outside はここでの列挙外。手続を経たことから処分自体の適法性は導かない。 -/
def legalProcedure (kind : Consequence) (statutory followed : Bool) : Bool :=
  decide (kind = .outside) || (statutory && followed)

theorem dueProcessGap_iff (kind : Consequence) (s f : Bool) :
    legalProcedure kind s f = false ↔
    (kind = .lossOfLife ∨ kind = .lossOfLiberty ∨ kind = .otherPenalty) ∧
      (s = false ∨ f = false) := by
  cases kind <;> cases s <;> cases f <;> decide

/-! ### 第32条 -/

/-- 裁判所で裁判を受ける権利を奪う措置が誰についてもないこと。
個別に権利剝奪に当たるかを denied で受け取り、勝訴や上訴の保障は扱わない。 -/
def courtAccess {Person Measure : Type} (denied : Person → Measure → Bool)
    (people : List Person) (measures : List Measure) : Bool :=
  people.all fun p => !(measures.any (denied p))

theorem courtAccessGap_iff {P M : Type} (d : P → M → Bool) (ps : List P) (ms : List M) :
    courtAccess d ps ms = false ↔ ∃ p ∈ ps, ∃ m ∈ ms, d p m = true := by
  simp [courtAccess, List.all_eq_false]

/-! ### 第33条 -/

/-- 現行犯逮捕の例外と、権限を有する司法官憲が発し理由となる犯罪を明示した
令状による場合。両方の事実認定は外部で行う。 -/
def arrestRule (flagrant byWarrant judicialAuthority statesOffence : Bool) : Bool :=
  flagrant || (byWarrant && judicialAuthority && statesOffence)

theorem arrestExceptionNeeded_iff (w authority reason : Bool) :
    (arrestRule true w authority reason = true ∧ arrestRule false w authority reason = false) ↔
    w = false ∨ authority = false ∨ reason = false := by
  cases w <;> cases authority <;> cases reason <;> decide

/-! ### 第34条 -/

structure Custody where
  confinement : Bool
  reasonsImmediately : Bool
  counselRightImmediately : Bool
  justCause : Bool
  requested : Bool
  reasonsShownImmediately : Bool
  openCourt : Bool
  personPresent : Bool
  counselPresent : Bool

/-- 抑留・拘禁に共通する告知と弁護人依頼権、拘禁の正当な理由、要求時の理由開示。
confinement = false は抑留だけの場合。 -/
def custodyRule (c : Custody) : Bool :=
  c.reasonsImmediately && c.counselRightImmediately &&
    (!c.confinement || (c.justCause && (!c.requested ||
      (c.reasonsShownImmediately && c.openCourt && c.personPresent && c.counselPresent))))

/-- 拘禁理由の開示要求があったときに新たに必要となる条件を分離する。 -/
theorem requestedHearing_iff (c : Custody) (confined : c.confinement = true)
    (before : custodyRule {c with requested := false} = true) :
    custodyRule {c with requested := true} = true ↔
      c.reasonsShownImmediately = true ∧ c.openCourt = true ∧
      c.personPresent = true ∧ c.counselPresent = true := by
  simp [custodyRule, confined] at before
  simp [custodyRule, confined, before.1.1, before.1.2, before.2, and_assoc]

/-! ### 第35条 -/

inductive Intrusion
  | entry | search | seizure
  deriving DecidableEq, Repr

structure SearchWarrant where
  issued : Bool
  justCause : Bool
  placeSpecified : Bool
  itemsSpecified : Bool
  separate : Bool
  competentJudicialIssuer : Bool

/-- 住居・書類・所持品に関する1項の例外以外の通常の場合を検査する。
33条の場合に該当するか、該当時にどこまで例外が及ぶかは個別の判断を要するため、
その場合は none とし、独立に適法との判定を返さない。 -/
def ordinaryWarrant (article33 : Bool) (kind : Intrusion) (w : SearchWarrant) : Option Bool :=
  if article33 then none
  else some (w.issued && w.justCause && w.placeSpecified && w.itemsSpecified &&
    match kind with
    | .entry => true
    | .search | .seizure => w.separate && w.competentJudicialIssuer)

theorem warrantStrength_iff (w : SearchWarrant) :
    (ordinaryWarrant false .search w = some true ∧ ordinaryWarrant false .seizure w = some true) ↔
      ordinaryWarrant false .entry w = some true ∧ w.separate = true ∧
        w.competentJudicialIssuer = true := by
  simp [ordinaryWarrant]

/-! ### 第36条 -/

structure OfficialConduct where
  torture : Bool
  cruelPunishment : Bool

/-- 公務員による行為の列。拷問と残虐な刑罰の禁止に例外の入力は設けない。 -/
def absoluteBan (acts : List OfficialConduct) : Bool :=
  acts.all fun a => !(a.torture || a.cruelPunishment)

theorem absoluteBanPersists (xs ys : List OfficialConduct) (a : OfficialConduct)
    (h : a.torture = true ∨ a.cruelPunishment = true) :
    absoluteBan (xs ++ a :: ys) = false := by
  rw [absoluteBan, List.all_eq_false]
  exact ⟨a, by simp, by rcases h with h | h <;> simp [h]⟩

/-! ### 第37条 -/

structure CriminalTrial where
  impartial : Bool
  speedy : Bool
  publicTrial : Bool
  opportunity : List Bool
  compulsoryWitnessProcess : Bool
  atPublicExpense : Bool
  qualifiedCounselRight : Bool
  canSecureCounsel : Bool
  appointedByState : Bool

/-- 証人ごとの十分な審問機会、公費での強制手続による証人請求権、
有資格の弁護人に依頼する権利と国による選任を区別する。
公開裁判について82条等の特則が問題とならない場合に限定する。 -/
def trialGuarantees (t : CriminalTrial) : Bool :=
  t.impartial && t.speedy && t.publicTrial && t.opportunity.all id &&
  t.compulsoryWitnessProcess && t.atPublicExpense && t.qualifiedCounselRight &&
  (t.canSecureCounsel || t.appointedByState)

theorem witnessAndCounsel (t : CriminalTrial) (ok : trialGuarantees t = true)
    (unable : t.canSecureCounsel = false) :
    (∀ opportunity ∈ t.opportunity, opportunity = true) ∧
      t.compulsoryWitnessProcess = true ∧ t.atPublicExpense = true ∧
      t.qualifiedCounselRight = true ∧ t.appointedByState = true := by
  simp [trialGuarantees, unable, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, witnesses⟩, process⟩, expense⟩, right⟩, state⟩ := ok
  exact ⟨fun b hb => by cases b <;> simp_all, process, expense, right, state⟩

/-! ### 第38条 -/

structure Confession where
  coerced : Bool
  tortured : Bool
  threatened : Bool
  afterUndueRestraint : Bool

/-- 2項の排除事由。afterUndueRestraint は不当に長い抑留・拘禁後であること。 -/
def excluded (c : Confession) : Bool :=
  c.coerced || c.tortured || c.threatened || c.afterUndueRestraint

/-- 1項の不利益供述の強要、2項の証拠使用、3項の本人の自白だけによる
有罪・科刑を別々に検査。used は証拠とした自白、onlyOwn は不利益な唯一の証拠が
本人の自白との認定。自白の任意性や補強証拠の十分性はここでは認定しない。 -/
def confessionChecks (forcedStatement : Bool) (used : List Confession)
    (onlyOwn guilty penalized : Bool) : Bool :=
  !forcedStatement && !(used.any excluded) && !(onlyOwn && (guilty || penalized))

theorem confessionFailure_iff (f : Bool) (cs : List Confession) (o g p : Bool) :
    confessionChecks f cs o g p = false ↔
    f = true ∨ (∃ c ∈ cs, excluded c = true) ∨
      (o = true ∧ (g = true ∨ p = true)) := by
  simp only [confessionChecks, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
    Bool.or_eq_true, List.any_eq_true, or_assoc]

/-! ### 第39条 -/

/-- 同一行為と同一犯罪の評価を混同しないように、別々の識別子型を使う。
既に無罪とされた行為と既に責任を問われた犯罪の範囲は外部で認定済み。 -/
def liabilityBar {Act Offence : Type} [DecidableEq Act] [DecidableEq Offence]
    (lawfulAtTime : Bool) (a : Act) (o : Offence) (acquitted : List Act)
    (prior : List Offence) : Bool :=
  lawfulAtTime || decide (a ∈ acquitted) || decide (o ∈ prior)

theorem barMonotone {A O : Type} [DecidableEq A] [DecidableEq O]
    (l : Bool) (a : A) (o : O) (as moreActs : List A) (os moreOffences : List O)
    (h : liabilityBar l a o as os = true) :
    liabilityBar l a o (as ++ moreActs) (os ++ moreOffences) = true := by
  simp [liabilityBar] at h ⊢
  grind

/-! ### 第40条 -/

/-- 同一人・同一事件の抑留または拘禁と無罪裁判の時点を、順序の付いた通し番号で表す。
法律所定の要件を満たして国に請求できることだけを扱い、補償の認容や額は導かない。 -/
def compensationClaim (legalConditions : Bool) (restraints acquittals : List Nat) : Bool :=
  legalConditions && restraints.any fun d => acquittals.any fun a => decide (d < a)

theorem compensation_iff (law : Bool) (ds as : List Nat) :
    compensationClaim law ds as = true ↔
    law = true ∧ ∃ a ∈ as, ∃ d ∈ ds, d < a := by
  simp only [compensationClaim, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, d, hd, a, ha, before⟩
    exact ⟨h, a, ha, d, hd, before⟩
  · rintro ⟨h, a, ha, d, hd, before⟩
    exact ⟨h, d, hd, a, ha, before⟩

example : compensationClaim true [7] [6, 7] = false ∧
    compensationClaim true [7] [6, 8] = true := by decide

end RoppoLean.ConstitutionII
