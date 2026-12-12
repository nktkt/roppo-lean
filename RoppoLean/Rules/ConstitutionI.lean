import Std

/-!
# 日本国憲法 第1条〜第20条

参照本文は衆議院 https://www.shugiin.go.jp/internet/itdb_annai.nsf/html/statics/shiryo/dl-constitution.htm
および lexifina/japan-law の constitution/1946/art-001.md から art-020.md。
条文の各条件を分離し、条件の組合せから何がいえるかを調べる。

本ファイルでの「適合」は記した条件に限る。未充足の効果、他の条項による保護、
個別事件の事実認定・判例による解釈は外部に残す。「違反を検出しない」ことから
積極的な許可を導かない。人物番号は同一性だけを表す。日付とは独立な自然数を
現在から将来に向かう時点の添字にも使う。
-/

namespace RoppoLean.ConstitutionI

/-! ## 天皇の地位と国事行為 -/

inductive Authority where
  | people | emperor | cabinet | diet
  deriving DecidableEq

inductive Symbol where
  | state | nationalUnity
  deriving DecidableEq

/-- 第1条。主権の所在と地位の根拠となる総意の主体を別々に記録する。
二つの象徴を列挙する順序や重複は問わない。総意の確認手続は仮定しない。 -/
def symbolicStatus (sovereign consensus : Authority) (roles : List Symbol) : Bool :=
  decide (sovereign = .people ∧ consensus = sovereign) &&
    roles.contains .state && roles.contains .nationalUnity

theorem symbolicStatus_iff (s c : Authority) (roles : List Symbol) :
    symbolicStatus s c roles = true ↔
      s = .people ∧ c = .people ∧ ∀ r : Symbol, r ∈ roles := by
  have both : (∀ r : Symbol, r ∈ roles) ↔
      Symbol.state ∈ roles ∧ Symbol.nationalUnity ∈ roles := by
    constructor
    · exact fun h => ⟨h _, h _⟩
    · intro h r
      cases r
      · exact h.1
      · exact h.2
  rw [both]
  simp [symbolicStatus, and_assoc]
  grind

/-- 第2条。候補者が世襲の要件を満たすかと、議決された皇室典範がその候補者に
継承を定めるかを別に入力する。具体的な継承順位や皇族の範囲は計算しない。 -/
def succession (dietVoted : Bool) (hereditary prescribed : Nat → Bool) (person : Nat) : Prop :=
  dietVoted = true ∧ hereditary person = true ∧ prescribed person = true

/-- 典範が一人を指定した場合、血統要件を満たす他の候補者にも継承は広がらない。 -/
theorem designated_successor (voted : Bool) (family : Nat → Bool) (chosen candidate : Nat) :
    succession voted family (fun n => decide (n = chosen)) candidate ↔
      voted = true ∧ family chosen = true ∧ candidate = chosen := by
  simp only [succession, decide_eq_true_eq]
  grind

/-- 第3条。助言・承認の双方と内閣の責任の帰属を監査する。
この責任の帰属は、欠けた手続による行為の効力とは別に扱う。 -/
structure CabinetRecord where
  advice : Bool
  approval : Bool
  responsible : Authority

def cabinetCheck (c : CabinetRecord) : Bool :=
  c.advice && c.approval && decide (c.responsible = .cabinet)

theorem cabinet_failure_iff (c : CabinetRecord) :
    cabinetCheck c = false ↔
      c.advice = false ∨ c.approval = false ∨ c.responsible ≠ .cabinet := by
  simp [cabinetCheck]
  grind

inductive Performer where
  | emperor
  | delegate (underStatute : Bool)
  | regent (underHouseLaw inEmperorsName : Bool)

/-- 第4条1項。憲法に根拠のある国事行為に限る。国政に関する権能を除く。
公的行為・私的行為の分類は行わない。 -/
def withinPowers (constituted governmental : Bool) : Bool :=
  constituted && !governmental

/-- 第4条2項・第5条。委任と摂政を区別。摂政の場合は第4条1項の制限を
準用し、摂政からの再委任を仮定しない。 -/
def performance (actor : Performer) (constituted governmental : Bool) : Bool :=
  withinPowers constituted governmental &&
    match actor with
    | .emperor => true
    | .delegate legal => legal
    | .regent installed inName => installed && inName

theorem no_enlargement (actor : Performer) (constituted governmental : Bool)
    (h : performance actor constituted governmental = true) :
    performance .emperor constituted governmental = true ∧ governmental = false := by
  simp [performance, withinPowers] at h ⊢
  exact h.1

theorem delegation_iff (legal c g : Bool) :
    performance (.delegate legal) c g = true ↔
      legal = true ∧ performance .emperor c g = true := by
  simp [performance, and_comm]

/-- 摂政による代行と本人の行為がすべての入力で同じ範囲になる条件。 -/
theorem regency_equivalence (installed inName : Bool) :
    (∀ c g, performance (.regent installed inName) c g = performance .emperor c g) ↔
      installed = true ∧ inName = true := by
  constructor
  · intro h
    simpa [performance, withinPowers] using h true false
  · rintro ⟨rfl, rfl⟩ c g
    simp [performance]

/-- 第6条。指名を行う機関と指名された人物を記録する。 -/
inductive Office where
  | primeMinister | chiefJustice
  deriving DecidableEq

def nominator : Office → Authority
  | .primeMinister => .diet
  | .chiefJustice => .cabinet

def appointment (c : CabinetRecord) (office : Office) (source : Authority)
    (nominated appointed : Nat) : Bool :=
  cabinetCheck c && decide (source = nominator office ∧ nominated = appointed)

/-- 同じ指名機関と指名記録について許される役職と人物は一意。
内閣の承認が国会による首相指名に代わるわけではない。 -/
theorem appointment_unique (c : CabinetRecord) (s : Authority) (o p : Office) (n x y : Nat)
    (hx : appointment c o s n x = true) (hy : appointment c p s n y = true) :
    o = p ∧ x = y := by
  cases o <;> cases p <;> simp [appointment, nominator] at hx hy ⊢ <;> grind

/-! 第7条。各号の目的物を型で区別する。第5・8号の「法律の定める」
対象は法律上の指定の有無を引数とする。個々の国事行為の前提手続は除く。 -/

inductive Instrument where
  | amendment | statute | cabinetOrder | treaty

inductive Certificate where
  | ministerChange | officialChange (designated : Bool)
  | fullPowers | ambassadorCredentials | ministerCredentials

inductive Clemency where
  | generalPardon | specialPardon | commutation | remission | restoration

inductive DiplomaticDocument where
  | ratification | other (designated : Bool)

inductive Envoy where
  | ambassador | minister

inductive ListedAct where
  | promulgate (text : Instrument)
  | conveneDiet
  | dissolveLowerHouse
  | announceGeneralElection
  | attest (document : Certificate)
  | attestClemency (kind : Clemency)
  | grantHonour
  | attestDiplomatic (document : DiplomaticDocument)
  | receive (envoy : Envoy)
  | ceremony

def listedSubject : ListedAct → Bool
  | .attest (.officialChange designated) | .attestDiplomatic (.other designated) => designated
  | _ => true

def listedActCheck (c : CabinetRecord) (forPeople : Bool) (a : ListedAct) : Bool :=
  cabinetCheck c && forPeople && listedSubject a

theorem excluded_subjects (c : CabinetRecord) (h : cabinetCheck c = true) (a : ListedAct) :
    listedActCheck c true a = false ↔
      a = .attest (.officialChange false) ∨ a = .attestDiplomatic (.other false) := by
  cases a with
  | attest d => cases d <;> simp [listedActCheck, h, listedSubject]
  | attestDiplomatic d => cases d <;> simp [listedActCheck, h, listedSubject]
  | _ => simp [listedActCheck, h, listedSubject]

/-- 第8条。各授受の国会議決による根拠は別途認定。包括的な根拠の有無も
この入力に反映する。金額・例外の具体的な判断は扱わない。 -/
inductive PropertyFlow where
  | transferToHouse | acquisitionByHouse | giftByHouse | outside

structure Transfer where
  flow : PropertyFlow
  dietBasis : Bool

def transferCheck (xs : List Transfer) : Bool :=
  xs.all fun x => match x.flow with
    | .outside => true
    | _ => x.dietBasis

theorem transfer_failure_iff (xs : List Transfer) :
    transferCheck xs = false ↔
      ∃ x ∈ xs, x.flow ≠ .outside ∧ x.dietBasis = false := by
  rw [transferCheck, List.all_eq_false]
  apply exists_congr
  intro x
  cases x.flow <;> simp

/-! ## 平和主義 -/

/-- 第9条。法概念に該当するとの外部認定だけを入力する。
第1項の目的要件と第2項の二つの規範を区別する。解釈に争いのある
事例への当てはめや、具体的な組織・行為の判断はしない。 -/
structure PeacePolicy where
  seeksJustPeace : Bool
  disputeSettlement : Bool
  sovereignWar : Bool
  threatOfForce : Bool
  useOfForce : Bool
  maintainsWarPotential : Bool
  recognizesBelligerency : Bool

def peaceAt (p : PeacePolicy) : Prop :=
  p.seeksJustPeace = true ∧
  (p.disputeSettlement = true →
    p.sovereignWar = false ∧ p.threatOfForce = false ∧ p.useOfForce = false) ∧
  p.maintainsWarPotential = false ∧ p.recognizesBelligerency = false

/-- 「永久」を任意の将来時点に関する条件として記述する。 -/
def peaceFrom (history : Nat → PeacePolicy) (start : Nat) : Prop :=
  ∀ t, start ≤ t → peaceAt (history t)

/-- どの時点で区切っても、当期の適合と次期以降の適合の両方が必要。 -/
theorem peace_successor (history : Nat → PeacePolicy) (start : Nat) :
    peaceFrom history start ↔ peaceAt (history start) ∧ peaceFrom history (start + 1) := by
  constructor
  · exact fun h => ⟨h start (by omega), fun t ht => h t (by omega)⟩
  · rintro ⟨now, later⟩ t ht
    by_cases e : start = t
    · exact e ▸ now
    · exact later t (by omega)

/-! ## 国民の権利及び義務 -/

/-- 第10条。法律で定めた要件から国籍を判定する抽象モデル。
入力に法律上の根拠がなければ結論を留保する。国籍法の個別要件は扱わない。 -/
def nationality {Person : Type} (statutory : Bool) (criteria : Person → Bool)
    (x : Person) : Option Bool :=
  if statutory then some (criteria x) else none

/-- 国籍を肯定する判断と否定する判断は同じく法律上の根拠を要する。 -/
theorem nationality_result_iff {P : Type} (law : Bool) (test : P → Bool) (x : P) (b : Bool) :
    nationality law test x = some b ↔ law = true ∧ test x = b := by
  cases law <;> simp [nationality]

/-- 第11条。各時点に国民である人と憲法上保障される基本的人権について、
享有の妨害と侵害の双方がないことを要求する。外国人の保護範囲は推論しない。 -/
structure RightsHistory (Person Right : Type) where
  national : Nat → Person → Prop
  fundamental : Right → Prop
  obstructed : Nat → Person → Right → Prop
  infringed : Nat → Person → Right → Prop

def secureFrom {P R : Type} (h : RightsHistory P R) (start : Nat) : Prop :=
  ∀ t, start ≤ t → ∀ p, h.national t p → ∀ r, h.fundamental r →
    ¬ h.obstructed t p r ∧ ¬ h.infringed t p r

/-- 将来初めて国民になる者についても、その時点での一件が反例となる。 -/
theorem rights_counterexample_iff {P R : Type} (h : RightsHistory P R) (start : Nat) :
    ¬ secureFrom h start ↔
      ∃ t, start ≤ t ∧ ∃ p, h.national t p ∧ ∃ r, h.fundamental r ∧
        (h.obstructed t p r ∨ h.infringed t p r) := by
  classical
  have aux (p q : Prop) : (¬p → q) ↔ (p ∨ q) := by grind
  simp [secureFrom, Classical.not_imp, aux]

/-- 第12条。自由・権利を保持する努力は各時点で要求し、
利用時は濫用禁止と公共の福祉のための利用を併せて検査する。 -/
structure Exercise where
  preservationEffort : Bool
  exercised : Bool
  abusive : Bool
  forWelfare : Bool

def dutiesAt (x : Exercise) : Prop :=
  x.preservationEffort = true ∧ (x.exercised = true → x.abusive = false ∧ x.forWelfare = true)

/-- 継続した努力と、実際に権利を行使した時点での違反の不存在に分けて検査できる。 -/
theorem continuous_duties_iff (log : Nat → Exercise) :
    (∀ t, dutiesAt (log t)) ↔
      (∀ t, (log t).preservationEffort = true) ∧
      ¬ ∃ t, (log t).exercised = true ∧
        ((log t).abusive = true ∨ (log t).forWelfare = false) := by
  simp [dutiesAt, forall_and, not_or]

/-- 第13条。立法その他の国政上の一つの判断と国民一人について考える。
公共の福祉との抵触は各利益ごとに認定し、個人としての尊重と分ける。 -/
inductive Interest where
  | life | liberty | pursuitOfHappiness

def respect (individual : Prop) (conflict maximal : Interest → Prop) : Prop :=
  individual ∧ ∀ i, ¬ conflict i → maximal i

/-- 個人としての尊重は独立に必要で、例外が及ぶのは抵触を認定した利益に限る。 -/
theorem respect_iff (person : Prop) (c m : Interest → Prop) :
    respect person c m ↔
      person ∧ (c .life ∨ m .life) ∧ (c .liberty ∨ m .liberty) ∧
        (c .pursuitOfHappiness ∨ m .pursuitOfHappiness) := by
  classical
  constructor
  · rintro ⟨hp, h⟩
    have cover (i : Interest) : c i ∨ m i := by
      by_cases hc : c i
      · exact .inl hc
      · exact .inr (h i hc)
    exact ⟨hp, cover _, cover _, cover _⟩
  · rintro ⟨hp, hl, hf, hh⟩
    refine ⟨hp, ?_⟩
    intro i hi
    cases i
    · exact hl.resolve_left hi
    · exact hf.resolve_left hi
    · exact hh.resolve_left hi

/-- 第14条。列挙された理由・関係についての差別の認定を入力し、
列挙外も含み得る一般の平等原則、貴族制度の禁止、栄典の限界を区別する。 -/
inductive Ground where
  | race | creed | sex | socialStatus | familyOrigin

inductive Relation where
  | political | economic | social

structure Honour where
  recipient : Nat
  privilege : Prop
  effectiveFor : Nat → Prop

def equalProtection (generalEquality nobility : Prop) (discrimination : Ground → Relation → Prop)
    (honours : List Honour) : Prop :=
  generalEquality ∧ ¬ nobility ∧ (∀ g r, ¬ discrimination g r) ∧
    ∀ h ∈ honours, ¬ h.privilege ∧ ∀ p, h.effectiveFor p → p = h.recipient

/-- 栄典の効力を本人以外にも及ぼすと、特権を付さなくても要件を満たさない。
一代限りのうち他人への効力の承継だけを検査し、死亡時点は計算しない。 -/
theorem no_inherited_honour (eq nob : Prop) (d : Ground → Relation → Prop) (hs : List Honour)
    (ok : equalProtection eq nob d hs) (h : Honour) (mem : h ∈ hs)
    (heir : Nat) (other : heir ≠ h.recipient) : ¬ h.privilege ∧ ¬ h.effectiveFor heir := by
  obtain ⟨np, only⟩ := ok.2.2.2 h mem
  exact ⟨np, fun eff => other (only heir eff)⟩

/-- 第15条。制度上の選定・罷免権、全体への奉仕、公務員選挙の成年普通選挙、
及び選挙一般での投票の秘密・選択責任の禁止を分けて検査する。
成年年齢、選挙資格、個別の罷免手続は扱わない。 -/
structure Ballot where
  secrecyBreached : Bool
  publicLiability : Bool
  privateLiability : Bool

def ballotProtected (b : Ballot) : Bool :=
  !(b.secrecyBreached || b.publicLiability || b.privateLiability)

def publicOffice (selection dismissal publicService factionOnly adultSuffrage : Bool)
    (votes : List Ballot) : Bool :=
  selection && dismissal && publicService && !factionOnly && adultSuffrage &&
    votes.all ballotProtected

/-- 他の条件を満たす選挙でも、秘密の侵害又は公私いずれかでの責任追及が一件あれば足りる。 -/
theorem ballot_failure_iff (votes : List Ballot) :
    publicOffice true true true false true votes = false ↔
      ∃ v ∈ votes, v.secrecyBreached = true ∨ v.publicLiability = true ∨
        v.privateLiability = true := by
  simp [publicOffice, List.all_eq_false, ballotProtected]
  apply exists_congr
  intro x
  grind

/-- 第16条。請願の事項・国籍に依存しない。提出妨害と、提出を理由とする
差別待遇を別に検出する。平穏性と差別の因果関係は外部で認定する。 -/
structure Petition where
  peaceful : Bool
  obstructed : Bool
  submitted : Bool
  discriminationForPetition : Bool

def petitionViolation (p : Petition) : Bool :=
  p.peaceful && (p.obstructed || (p.submitted && p.discriminationForPetition))

theorem retaliation_independent (p : Petition) :
    (petitionViolation {p with submitted := true} = true ∧
     petitionViolation {p with submitted := false} = false) ↔
      p.peaceful = true ∧ p.obstructed = false ∧ p.discriminationForPetition = true := by
  simp [petitionViolation]
  grind

/-- 第17条。公務員の不法行為、損害、因果関係を入力し、法律による
請求先ごとの要件を加える。賠償の認容と金額を判定するものではない。 -/
inductive Respondent where
  | state | publicEntity

def compensationClaim (officialTort damage causal : Prop) (statutory : Respondent → Prop)
    (target : Respondent) : Prop :=
  officialTort ∧ damage ∧ causal ∧ statutory target

theorem claim_available_iff (tort loss cause : Prop) (law : Respondent → Prop) :
    (∃ target, compensationClaim tort loss cause law target) ↔
      tort ∧ loss ∧ cause ∧ (law .state ∨ law .publicEntity) := by
  constructor
  · rintro ⟨target, ht, hl, hc, legal⟩
    refine ⟨ht, hl, hc, ?_⟩
    cases target
    · exact Or.inl legal
    · exact Or.inr legal
  · rintro ⟨ht, hl, hc, h | h⟩
    · exact ⟨.state, ht, hl, hc, h⟩
    · exact ⟨.publicEntity, ht, hl, hc, h⟩

/-- 第18条。犯罪による処罰の例外は意に反する苦役についてのみ検討する。 -/
def bondageViolation (slavery servitude unwilling punishment : Bool) : Bool :=
  slavery || (servitude && unwilling && !punishment)

theorem punishment_changes_result_iff (s work forced : Bool) :
    bondageViolation s work forced false ≠ bondageViolation s work forced true ↔
      s = false ∧ work = true ∧ forced = true := by
  cases s <;> cases work <;> cases forced <;> decide

/-- 第19条。思想・良心への侵害があるとの認定は入力で与える。具体的な
表現行為や信条の開示の要求がこれに当たるかをここで決めない。 -/
inductive InnerFreedom where
  | thought | conscience

def innerFreedom {P : Type} (infringement : P → InnerFreedom → Prop) : Prop :=
  ∀ person kind, ¬ infringement person kind

theorem innerFreedom_iff {P : Type} (harm : P → InnerFreedom → Prop) :
    innerFreedom harm ↔
      (¬ ∃ person, harm person .thought) ∧ (¬ ∃ person, harm person .conscience) := by
  constructor
  · exact fun h => ⟨fun ⟨p, hp⟩ => h p .thought hp, fun ⟨p, hp⟩ => h p .conscience hp⟩
  · rintro ⟨ht, hc⟩ person kind hp
    cases kind
    · exact ht ⟨person, hp⟩
    · exact hc ⟨person, hp⟩

/-- 第20条。信教の自由、宗教団体の特権・政治上の権力、参加強制、
国とその機関の宗教教育等を別々に記録する。各概念への該当性は外部認定。
団体に関する入力は宗教団体についてのものだけを用いる。 -/
inductive ReligiousOccasion where
  | act | celebration | ceremony | event

structure ReligiousFacts where
  freedomDenied : Bool
  privilegeFromState : Bool
  politicalPower : Bool
  compelled : ReligiousOccasion → Bool
  stateActor : Bool
  religiousEducation : Bool
  otherReligiousActivity : Bool

def religionCheck (r : ReligiousFacts) : Bool :=
  !r.freedomDenied && !r.privilegeFromState && !r.politicalPower &&
    !r.compelled .act && !r.compelled .celebration && !r.compelled .ceremony &&
    !r.compelled .event && !(r.stateActor && (r.religiousEducation || r.otherReligiousActivity))

theorem religionCheck_iff (r : ReligiousFacts) :
    religionCheck r = true ↔
      r.freedomDenied = false ∧ r.privilegeFromState = false ∧ r.politicalPower = false ∧
      (∀ k, r.compelled k = false) ∧
      (r.stateActor = true → r.religiousEducation = false ∧ r.otherReligiousActivity = false) := by
  have coverage : (∀ k, r.compelled k = false) ↔
      r.compelled .act = false ∧ r.compelled .celebration = false ∧
      r.compelled .ceremony = false ∧ r.compelled .event = false := by
    constructor
    · exact fun h => ⟨h _, h _, h _, h _⟩
    · rintro ⟨a, b, c, d⟩ k
      cases k <;> assumption
  rw [coverage]
  simp [religionCheck, and_assoc]
  grind

end RoppoLean.ConstitutionI
