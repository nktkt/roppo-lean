import Std

/-!
# 日本国憲法第70条から第86条まで

出典は lexifina/japan-law の constitution/1946/art-070.md から art-086.md、
衆議院「日本国憲法」 https://www.shugiin.go.jp/internet/itdb_annai.nsf/html/statics/shiryo/dl-constitution.htm 。

各節では、特定の条文が課す要件、又は付与する権限に限ってモデル化する。
法的評価を要する前提を入力として区別し、他の条文や法律の要件充足までは推論しない。
時点を表す自然数は各事象の前後を区別できる通し番号とする。
-/

namespace RoppoLean.ConstitutionIV

/-! ## 第70条・第71条　総辞職と職務続行 -/

/-- 起点の後に、指定した事象が初めて生じる時点。 -/
def FirstAfter (event : Nat → Prop) (base t : Nat) : Prop :=
  base < t ∧ event t ∧ ∀ s, base < s → s < t → ¬ event s

theorem first_after_unique {event : Nat → Prop} {base t u : Nat}
    (ht : FirstAfter event base t) (hu : FirstAfter event base u) : t = u := by
  rcases Nat.lt_trichotomy t u with h | h | h
  · exact (hu.2.2 t ht.1 h ht.2.1).elim
  · exact h
  · exact (ht.2.2 u hu.1 h hu.2.1).elim

/-- 欠缺は当該時点での発生、election は衆議院議員総選挙、session は国会の召集。 -/
def MustResign (vacancy session : Nat → Prop) (election t : Nat) : Prop :=
  vacancy t ∨ FirstAfter session election t

/-- 同じ総選挙に続く二つの時点で第70条の義務が生じるなら、少なくとも一方は欠缺。 -/
theorem repeated_trigger_needs_vacancy {v s : Nat → Prop} {e t u : Nat}
    (ht : MustResign v s e t) (hu : MustResign v s e u) (hne : t ≠ u) : v t ∨ v u := by
  rcases ht with h | h
  · exact Or.inl h
  rcases hu with k | k
  · exact Or.inr k
  exact (hne (first_after_unique h k)).elim

/-- 第69条又は第70条の事由で総辞職した時を0とする。選出の時点と任命の時点を区別。 -/
def Continues (under69 under70 : Prop) (appointed : Nat → Prop) (t : Nat) : Prop :=
  (under69 ∨ under70) ∧ ∀ s, s ≤ t → ¬ appointed s

theorem continuation_cutoff {under69 under70 : Prop} (hcase : under69 ∨ under70)
    {appointed : Nat → Prop} {first : Nat} (ha : appointed first)
    (hn : ∀ s, s < first → ¬ appointed s) (t : Nat) :
    Continues under69 under70 appointed t ↔ t < first := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun hle => h.2 first hle ha)
  · exact fun lt => ⟨hcase, fun s hs => hn s (by omega)⟩

/-! ## 第72条から第75条　内閣と国務大臣 -/

/-- 内閣を代表する議案提出、一般国務・外交関係の報告、行政各部の指揮監督。 -/
inductive PMAct where
  | bill | stateReport | foreignReport | direct | supervise
  deriving DecidableEq

inductive Recipient where
  | diet | departments
  deriving DecidableEq

def recipient : PMAct → Recipient
  | .bill | .stateReport | .foreignReport => .diet
  | .direct | .supervise => .departments

/-- 議案の提出以外で国会が相手方になる職務は、二種類の報告に尽きる。 -/
theorem reports_iff (a : PMAct) :
    (recipient a = .diet ∧ a ≠ .bill) ↔ a = .stateReport ∨ a = .foreignReport := by
  cases a <;> decide

inductive Clemency where
  | generalPardon | specialPardon | commutation | remission | restoration

/-- 第73条各号。条約は承認手続終了後の評価とし、事後承認が時宜にかなうか、
政令が実施目的を有するか、委任が特別なものかは個別に認定済みとする。 -/
inductive CabinetMatter where
  | execution (faithful : Bool)
  | stateBusiness
  | foreignRelations
  | treaty (priorApproval suitableForLater laterApproval : Bool)
  | civilService (statutoryStandardsMet : Bool)
  | budget (prepared submittedToDiet : Bool)
  | ordinance (implementation penalty specialDelegation : Bool)
  | clemency (kind : Clemency)

/-- 列挙された職務のうち、条文中に固有の条件がある職務にその条件を課す。
国務の総理、外交処理、恩赦等の決定は職務への該当のみを表す。 -/
def cabinetCheck : CabinetMatter → Bool
  | .execution faithful => faithful
  | .stateBusiness | .foreignRelations | .clemency _ => true
  | .treaty prior suitable later => prior || (suitable && later)
  | .civilService standards => standards
  | .budget prepared submitted => prepared && submitted
  | .ordinance implementation penalty delegated => implementation && (!penalty || delegated)

theorem treaty_without_prior (suitable later : Bool) :
    cabinetCheck (.treaty false suitable later) = true ↔
      suitable = true ∧ later = true := by
  simp [cabinetCheck]

theorem penal_order_iff (implementation delegated : Bool) :
    cabinetCheck (.ordinance implementation true delegated) = true ↔
      implementation = true ∧ delegated = true := by
  simp [cabinetCheck]

/-- 第74条。主任の国務大臣の特定と文書ごとの署名、連署の真偽は入力。
主任大臣の署名と総理の連署は別の資格で求められる。 -/
inductive Instrument where
  | statute (id : Nat)
  | cabinetOrder (id : Nat)

def Signatures (signed countersigned : Instrument → Prop) (docs : List Instrument) : Prop :=
  ∀ d ∈ docs, signed d ∧ countersigned d

/-- 法律と政令を含む文書群に一件でも署名又は連署の欠落があれば、全体の要件を欠く。 -/
theorem signatures_missing_iff (s c : Instrument → Prop) (docs : List Instrument) :
    ¬ Signatures s c docs ↔ ∃ d ∈ docs, ¬ s d ∨ ¬ c d := by
  unfold Signatures
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro d hd
    constructor
    · exact Classical.byContradiction (fun hs => hn ⟨d, hd, Or.inl hs⟩)
    · exact Classical.byContradiction (fun hc => hn ⟨d, hd, Or.inr hc⟩)
  · rintro ⟨d, hd, hs | hc⟩ complete
    · exact hs (complete d hd).1
    · exact hc (complete d hd).2

/-- 第75条。独立に成立する訴追権を入力とする。
inOffice は国務大臣の在任中、consent は内閣総理大臣の同意を表す。
時効その他の消滅事由は扱わない。 -/
inductive Prosecution where
  | noRight | temporarilyBlocked | unblocked
  deriving DecidableEq

def prosecutionStatus (existingRight inOffice consent : Bool) : Prosecution :=
  if !existingRight then .noRight
  else if inOffice && !consent then .temporarilyBlocked else .unblocked

/-- 同意がないために阻まれた場合、他の事情が変わらなければ、退任又は同意で制約が解ける。 -/
theorem prosecution_restored {r office consent : Bool}
    (h : prosecutionStatus r office consent = .temporarilyBlocked) :
    r = true ∧ prosecutionStatus r false consent = .unblocked ∧
      prosecutionStatus r office true = .unblocked := by
  cases r <;> cases office <;> cases consent <;> simp_all [prosecutionStatus]

/-! ## 第76条から第78条　司法権、規則、身分保障 -/

inductive Body where
  | supreme | statutoryLower | nonstatutoryLower | special | administrative
  deriving DecidableEq

/-- 特別裁判所の設置は一律に排除する。行政機関については終審禁止の要件のみ。
非終審の行政審判を行う根拠や、その適法性はここでは認定しない。 -/
def adjudicationCheck (body : Body) (finalInstance : Bool) : Bool :=
  match body with
  | .supreme | .statutoryLower => true
  | .special | .nonstatutoryLower => false
  | .administrative => !finalInstance

def IndependentJudge (conscience independent onlyConstitutionAndLaw : Prop) : Prop :=
  conscience ∧ independent ∧ onlyConstitutionAndLaw

theorem final_forum_iff (b : Body) :
    adjudicationCheck b true = true ↔ b = .supreme ∨ b = .statutoryLower := by
  cases b <;> decide

/-- 終審を担当する裁判官ごとに第3項の要件を検査。 -/
def FinalPanel (b : Body) (judges : List Nat) (conscience independent lawful : Nat → Prop) : Prop :=
  adjudicationCheck b true = true ∧
    ∀ j ∈ judges, IndependentJudge (conscience j) (independent j) (lawful j)

/-- 適格な終審機関であっても、構成員一人への憲法・法律以外の拘束は許容されない。 -/
theorem judicial_checks_separate {judges : List Nat} {conscience independent lawful : Nat → Prop}
    {j : Nat} (member : j ∈ judges) (interference : ¬ lawful j) :
    ∀ b, ¬ FinalPanel b judges conscience independent lawful := by
  exact fun _ h => interference (h.2 j member).2.2

inductive Topic where
  | procedure | attorneys | internalDiscipline | courtAdministration | outside
  deriving DecidableEq

/-- 第77条第1・3項の規則制定権。委任は当該規則についての有効な委任。 -/
def rulePower (body : Body) (topic : Topic) (concernsLower delegated : Bool) : Bool :=
  decide (topic ≠ .outside) &&
    (decide (body = .supreme) ||
      (decide (body = .statutoryLower) && concernsLower && delegated))

/-- 第2項に基づく検察官の服従義務。適用される最高裁判所規則に限る。 -/
def prosecutorBound (b : Body) (t : Topic) (lower delegated applies : Bool) : Bool :=
  applies && decide (b = .supreme) && rulePower b t lower delegated

theorem delegated_rule_iff (b : Body) (t : Topic) (lower delegated : Bool)
    (h : b ≠ .supreme) :
    rulePower b t lower delegated = true ↔
      t ≠ .outside ∧ b = .statutoryLower ∧ lower = true ∧ delegated = true := by
  simp [rulePower, h, and_assoc]

theorem binding_rule_iff (b : Body) (t : Topic) (lower delegated applies : Bool) :
    prosecutorBound b t lower delegated applies = true ↔
      applies = true ∧ b = .supreme ∧ t ≠ .outside := by
  cases b <;> simp [prosecutorBound, rulePower]

/-- 第78条。心身の故障による職務不能は裁判で決定された場合に限る。
第79条による国民審査等は別の制度として扱う。行政機関以外の懲戒権限の有無は別問題。 -/
def tenureCheck (removed impeachment incapacityJudgment disciplined byExecutive : Bool) : Bool :=
  (!removed || impeachment || incapacityJudgment) && (!disciplined || !byExecutive)

theorem removal_without_impeachment (incapacity disciplined executive : Bool) :
    tenureCheck true false incapacity disciplined executive = true ↔
      incapacity = true ∧ (disciplined = false ∨ executive = false) := by
  simp [tenureCheck]

theorem no_executive_discipline (removed impeachment incapacity : Bool) :
    tenureCheck removed impeachment incapacity true true = false := by
  simp [tenureCheck]

/-! ## 第79条・第80条　裁判官の任命、審査、任期、報酬 -/

/-- 最高裁判所の長の任命方法は第6条。ここでは長1人と法定員数の他の裁判官を扱う。
others は長を除く名簿で、各要素が当該裁判官の内閣による任命を表す。 -/
def SupremeComposition (chiefs requiredOthers : Nat) (others : List Bool) : Prop :=
  chiefs = 1 ∧ others.length = requiredOthers ∧ ∀ x ∈ others, x = true

theorem supreme_size {chiefs count : Nat} {others : List Bool}
    (h : SupremeComposition chiefs count others) : chiefs + others.length = count + 1 := by
  rw [h.1, h.2.1, Nat.add_comm]

/-- anchor は初回は任命時、次回以降は前回の審査時。再審査は前回から10年経過後に限る。
elapsed は前回審査後の満年数で、暦上の期間計算は外部入力。総選挙は衆議院のもの。 -/
def ReviewDue (election : Nat → Prop) (initial : Bool) (elapsed : Nat → Nat)
    (anchor t : Nat) : Prop :=
  FirstAfter (fun d => election d ∧ (initial = true ∨ 10 ≤ elapsed d)) anchor t

/-- 初回審査の時期は前回からの経過年数に依存しない。 -/
theorem initial_review_iff (e : Nat → Prop) (years : Nat → Nat) (base t : Nat) :
    ReviewDue e true years base t ↔ FirstAfter e base t := by
  simp [ReviewDue]

theorem repeat_review_unique {e : Nat → Prop} {years : Nat → Nat} {base t u : Nat}
    (ht : ReviewDue e false years base t) (hu : ReviewDue e false years base u) :
    10 ≤ years t ∧ t = u := by
  exact ⟨ht.2.1.2.resolve_left (by decide), first_after_unique ht hu⟩

/-- 第3項の多数要件に限定。第4項に基づく審査法上の有効票の分類、
低投票数に関する例外や罷免の効力発生時期は含めない。 -/
def RemovalMajority (remove retain : Nat) : Prop := remove + retain < 2 * remove

theorem removal_needs_lead (remove retain : Nat) :
    RemovalMajority remove retain ↔ retain + 1 ≤ remove := by
  unfold RemovalMajority
  omega

/-- 第79条第5項・第80条第1項。法定の退官年齢は別法によって与えられる。 -/
def BeforeRetirement (age retirementAge : Nat) : Prop := age < retirementAge

/-- 国民審査による罷免と定年退官の二事由だけに限った在職判定。
validReview は多数要件以外の法定要件を満たし、審査結果が効力を持つ段階であること。 -/
def SupremeContinues (age retirementAge : Nat) (validReview : Prop) (remove retain : Nat) : Prop :=
  BeforeRetirement age retirementAge ∧ ¬ (validReview ∧ RemovalMajority remove retain)

theorem supreme_exit_iff (age limit : Nat) (valid : Prop) (remove retain : Nat) :
    ¬ SupremeContinues age limit valid remove retain ↔
      limit ≤ age ∨ (valid ∧ retain + 1 ≤ remove) := by
  unfold SupremeContinues BeforeRetirement
  rw [removal_needs_lead]
  by_cases h : age < limit
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

/-- 第79条第6項・第80条第2項。連続する在任中の定期支給機会を0から順に付番。
支払額の相当性と定期支給の事実は各回について入力。 -/
def JudicialPay (amount : Nat → Nat) (regular adequate : Nat → Prop) (last : Nat) : Prop :=
  (∀ i, i ≤ last → regular i ∧ adequate i) ∧
  (∀ i, i < last → amount i ≤ amount (i + 1))

theorem pay_never_decreases {pay : Nat → Nat} {regular adequate : Nat → Prop} {last : Nat}
    (h : JudicialPay pay regular adequate last) {i j : Nat} (hij : i ≤ j) (hj : j ≤ last) :
    pay i ≤ pay j := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    rw [he]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j + 1
    · exact he.symm ▸ Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (h.2 j (by omega))

/-- 下級裁判所裁判官の任命。再任が可能で、再任にも同じ選任手続を適用する。
onList は最高裁判所の指名した者の名簿に載っていることを表す。
elapsed は今回の任命からの満年数。死亡・罷免等による任期中の終了は除く。 -/
def LowerTerm (onList appointedByCabinet : Prop) (elapsed age retirementAge : Nat) : Prop :=
  onList ∧ appointedByCabinet ∧ elapsed < 10 ∧ BeforeRetirement age retirementAge

/-- 選任要件を満たす場合でも、10年満了と定年のいずれか先に達した時点で任期を外れる。 -/
theorem lower_term_ends {listed appointed : Prop} (hl : listed) (ha : appointed)
    (years age limit : Nat) :
    ¬ LowerTerm listed appointed years age limit ↔ 10 ≤ years ∨ limit ≤ age := by
  simp only [LowerTerm, BeforeRetirement, hl, ha, true_and]
  omega

/-- 再任の時点で10年を起算し直す場合でも、定年到達後の在職は導けない。 -/
theorem fresh_term_iff (listed appointed : Prop) (age limit : Nat) :
    LowerTerm listed appointed 0 age limit ↔ listed ∧ appointed ∧ age < limit := by
  simp [LowerTerm, BeforeRetirement]

/-! ## 第81条・第82条　違憲審査と公開 -/

inductive ReviewObject where
  | statute | order | rule | disposition
  deriving DecidableEq

/-- 第81条の四類型それぞれに対して、終審として合憲性を判断する機関を指定。
下級審の審査権、事件性、実際の憲法適合性の結論は含めない。 -/
def FinalReviewAllocation (assigned : ReviewObject → Body) : Prop :=
  ∀ obj, assigned obj = .supreme

theorem final_review_complete (a : ReviewObject → Body) :
    FinalReviewAllocation a ↔ a .statute = .supreme ∧ a .order = .supreme ∧
      a .rule = .supreme ∧ a .disposition = .supreme := by
  constructor
  · exact fun h => ⟨h _, h _, h _, h _⟩
  · rintro ⟨hs, ho, hr, hd⟩ obj
    cases obj <;> assumption

/-- 危険の内容、公判の対象類型は認定済み。votes は危険を認める決定への賛成者数。
対審の非公開を許し得る場合にも、非公開を義務付けるものではない。 -/
structure Hearing where
  judges : Nat
  votes : Nat
  orderRisk : Bool
  moralsRisk : Bool
  politicalCrime : Bool
  publicationCrime : Bool
  chapterThreeRights : Bool

def mayClose (h : Hearing) (judgment : Bool) : Bool :=
  !judgment && decide (0 < h.judges ∧ h.votes = h.judges) &&
    (h.orderRisk || h.moralsRisk) &&
    !(h.politicalCrime || h.publicationCrime || h.chapterThreeRights)

theorem closure_iff (h : Hearing) (judgment : Bool) :
    mayClose h judgment = true ↔
      judgment = false ∧ 0 < h.judges ∧ h.votes = h.judges ∧
      (h.orderRisk = true ∨ h.moralsRisk = true) ∧
      h.politicalCrime = false ∧ h.publicationCrime = false ∧ h.chapterThreeRights = false := by
  simp [mayClose, and_assoc]

theorem always_public (h : Hearing) (judgment : Bool)
    (protectedCase : judgment = true ∨ h.politicalCrime = true ∨
      h.publicationCrime = true ∨ h.chapterThreeRights = true) :
    mayClose h judgment = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  have := (closure_iff h judgment).mp hc
  grind

/-! ## 第83条から第86条　国の財政 -/

/-- 国の財政処理行為と国会議決の識別子を自然数で表す。
covers は各議決が対象行為の有効な根拠になることの外部認定。個別議決に限定しない。 -/
def FinanceBasis (voted : Nat → Prop) (covers : Nat → Nat → Prop) (acts : List Nat) : Prop :=
  ∀ a ∈ acts, ∃ resolution, voted resolution ∧ covers resolution a

/-- 国会議決があっても、ある対象行為をどの議決も根拠づけない場合の帰結。 -/
theorem uncovered_act {voted : Nat → Prop} {covers : Nat → Nat → Prop} {acts : List Nat}
    {a : Nat} (ha : a ∈ acts) (missing : ∀ r, voted r → ¬ covers r a) :
    ¬ FinanceBasis voted covers acts := by
  intro h
  obtain ⟨r, hv, hc⟩ := h a ha
  exact missing r hv hc

/-- 第84条の新設・変更に該当する場合の法的根拠。租税該当性や委任の限界は外部認定。 -/
def TaxCheck (impose change directStatute statutoryConditions : Bool) : Bool :=
  !(impose || change) || directStatute || statutoryConditions

theorem tax_failure_iff (impose change law conditions : Bool) :
    TaxCheck impose change law conditions = false ↔
      (impose = true ∨ change = true) ∧ law = false ∧ conditions = false := by
  simp [TaxCheck, and_assoc]
  grind

/-- 第85条。支出行為と債務負担行為は各別の識別子を与える。
予算による包括的な根拠があるかなどは covers で与える。 -/
def FiscalCommitments (voted : Nat → Prop) (covers : Nat → Nat → Prop)
    (spending debt : List Nat) : Prop :=
  FinanceBasis voted covers spending ∧ FinanceBasis voted covers debt

theorem spending_and_debt_iff (voted : Nat → Prop) (covers : Nat → Nat → Prop)
    (spending debt : List Nat) :
    FiscalCommitments voted covers spending debt ↔ FinanceBasis voted covers (spending ++ debt) := by
  simp only [FiscalCommitments, FinanceBasis, List.mem_append]
  constructor
  · rintro ⟨hs, hd⟩ a (ha | ha)
    · exact hs a ha
    · exact hd a ha
  · exact fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩

/-- 第86条。各年度の予算について、作成・提出の主体は内閣、審議・議決の主体は国会。
各項目は同一予算について当該段階を経た時点。暫定予算や両院間手続の詳細は扱わない。 -/
structure BudgetEvents where
  prepared : Nat → Prop
  submitted : Nat → Prop
  considered : Nat → Prop
  voted : Nat → Prop

def BudgetSequence (b : BudgetEvents) : Prop :=
  ∃ p s c v, b.prepared p ∧ b.submitted s ∧ b.considered c ∧ b.voted v ∧ p < s ∧ s < c ∧ c < v

def AnnualBudgets (events : Nat → BudgetEvents) (start count : Nat) : Prop :=
  ∀ y, start ≤ y → y < start + count → BudgetSequence (events y)

/-- 任意の連続した会計年度を二分して検証しても、年度ごとの義務は変わらない。 -/
theorem annual_budgets_split (e : Nat → BudgetEvents) (start m n : Nat) :
    AnnualBudgets e start (m + n) ↔ AnnualBudgets e start m ∧ AnnualBudgets e (start + m) n := by
  constructor
  · intro h
    exact ⟨fun y hy hi => h y hy (by omega), fun y hy hi => h y (by omega) (by omega)⟩
  · rintro ⟨left, right⟩ y hy hi
    by_cases h : y < start + m
    · exact left y hy h
    · exact right y (by omega) (by omega)

/-- 審議が一度もない年度は、議決が存在するだけでは補えない。 -/
theorem missing_deliberation {e : Nat → BudgetEvents} {start count y : Nat}
    (lo : start ≤ y) (hi : y < start + count) (missing : ∀ t, ¬ (e y).considered t) :
    ¬ AnnualBudgets e start count := by
  intro h
  obtain ⟨_, _, c, _, _, _, hc, _⟩ := h y lo hi
  exact missing c hc

end RoppoLean.ConstitutionIV
