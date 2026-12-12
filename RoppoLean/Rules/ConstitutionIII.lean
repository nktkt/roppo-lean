import Std

/-!
# 日本国憲法 第41～52条、第62～66条

[衆議院掲載の日本国憲法](https://www.shugiin.go.jp/internet/itdb_annai.nsf/html/statics/shiryo/dl-constitution.htm)
および lexifina/japan-law の constitution/1946/art-NNN.md に対応する。

国会の組織、議員に関する保障、両院の権能、内閣の帰属と責任を個別にモデル化する。
機関の権限と義務を分け、個別条項の条件が満たされないだけでは他の法源による
権限の有無を判断しない。法律上の根拠や事実認定、任期・会期の暦日計算は外部入力。
-/

namespace RoppoLean.ConstitutionIII

inductive Organ where
  | diet | cabinet | judiciary | other (id : Nat)
  deriving DecidableEq

inductive House where
  | lower | upper
  deriving DecidableEq

/-- 第41条。「最高機関」の地位と国の立法機関の一意性を分ける。
最高機関という地位から他機関への一般的な指揮権は導かない。
委任命令、議院規則、地方自治体の条例等の制定権はこの関係の対象外。 -/
def DietStatus (highest legislature : Organ → Prop) : Prop :=
  highest .diet ∧ legislature .diet ∧ ∀ o, legislature o → o = .diet

theorem legislature_unique {highest legislature : Organ → Prop}
    (h : DietStatus highest legislature) :
    (∀ o, legislature o → highest o) ∧
    (∀ a b, legislature a → legislature b → a = b) ∧ ¬legislature .cabinet := by
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    rw [h.2.2 o ho]
    exact h.1
  · exact fun a b ha hb => (h.2.2 a ha).trans (h.2.2 b hb).symm
  · intro hc
    cases h.2.2 .cabinet hc

/-- 第42条。構成単位の候補には両院以外も入れ、国会の構成に含めないことを要求する。 -/
inductive Component where
  | chamber (h : House)
  | other (id : Nat)

def Bicameral (member : Component → Prop) : Prop :=
  member (.chamber .lower) ∧ member (.chamber .upper) ∧
  ∀ id, ¬member (.other id)

theorem bicameral_iff (member : Component → Prop) :
    Bicameral member ↔ ∀ x, member x ↔ ∃ h, x = .chamber h := by
  constructor
  · rintro ⟨lo, up, no⟩ x
    cases x with
    | other id => simp [no id]
    | chamber h => cases h <;> simp [lo, up]
  · intro h
    exact ⟨(h _).mpr ⟨.lower, rfl⟩, (h _).mpr ⟨.upper, rfl⟩, fun id => by
      simp [h]⟩

/-- 第43条。議員名簿は重複がなく、選挙・全国民代表の性質は認定済みとする。
定数 none は法律による定めがないことを表す。欠員は許容する。 -/
structure Representative where
  elected : Bool
  national : Bool

def HouseOrganization (roster : List Representative) (seats : Option Nat) : Prop :=
  (∃ n, seats = some n ∧ roster.length ≤ n) ∧
  ∀ m ∈ roster, m.elected = true ∧ m.national = true

/-- 有資格の一名を追加しても組織要件を保つ条件は、法定の空席が一つ以上あること。 -/
theorem fill_vacancy_iff (xs : List Representative) (n : Nat) (m : Representative)
    (h : HouseOrganization xs (some n)) :
    HouseOrganization (m :: xs) (some n) ↔
      xs.length < n ∧ m.elected = true ∧ m.national = true := by
  have good := h.2
  simp [HouseOrganization, Nat.succ_le_iff]
  exact fun _ _ _ => good

inductive Capacity where
  | member | elector

/-- 第44条。保護対象の各属性の値は抽象的な分類番号で表す。 -/
structure Protected where
  race : Nat
  creed : Nat
  sex : Nat
  socialStatus : Nat
  familyOrigin : Nat
  education : Nat
  property : Nat
  income : Nat
  deriving Inhabited

/-- 他の事実 α を固定し、列挙された属性だけを変えても資格判定が変わらないことを
直接差別のない判定のモデルとする。α に保護対象属性を紛れ込ませないことが前提。
間接差別や分類の合理性についての審査は含まない。 -/
def Qualifications {α : Type} (byLaw : House → Capacity → Prop)
    (test : House → Capacity → α → Protected → Bool) : Prop :=
  (∀ h r, byLaw h r) ∧ ∀ h r x p q, test h r x p = test h r x q

/-- このモデルでの不変性は、保護属性を入力に取らない判定関数の存在に等しい。 -/
theorem neutral_qualification_iff {α : Type} (byLaw : House → Capacity → Prop)
    (test : House → Capacity → α → Protected → Bool) :
    Qualifications byLaw test ↔ (∀ h r, byLaw h r) ∧
      ∃ neutral : House → Capacity → α → Bool, ∀ h r x p, test h r x p = neutral h r x := by
  constructor
  · rintro ⟨law, same⟩
    exact ⟨law, fun h r x => test h r x default, fun h r x p => same h r x p default⟩
  · rintro ⟨law, neutral, eq⟩
    exact ⟨law, fun h r x p q => (eq h r x p).trans (eq h r x q).symm⟩

/-- 第45条。anniversary n は任期開始から n 年後の満了時点。
dissolved は任期開始以降最初の解散時点で、解散なしは none。 -/
def lowerEnd (anniversary : Nat → Nat) (dissolved : Option Nat) : Nat :=
  match dissolved with
  | none => anniversary 4
  | some t => min (anniversary 4) t

theorem shortened_iff (anniversary : Nat → Nat) (dissolved : Option Nat) :
    lowerEnd anniversary dissolved < anniversary 4 ↔
      ∃ t, dissolved = some t ∧ t < anniversary 4 ∧ lowerEnd anniversary dissolved = t := by
  cases dissolved <;> simp [lowerEnd] <;> omega

/-- 第46条。定数一定の通常改選を、同数の二組が交互に任期満了を迎える
定常状態として表す。補欠選挙・初回選挙の特例や定数変更は含まない。
第0回の改選年を基準とする相対年、組番号、改選数を返す。 -/
def upperRenewal (half round : Nat) : Nat × Nat × Nat :=
  (3 * round, round % 2, half)

theorem upper_cycle (seats half round : Nat) (h : seats = 2 * half) :
    (upperRenewal half round).2.2 * 2 = seats ∧
    (upperRenewal half (round + 1)).1 = (upperRenewal half round).1 + 3 ∧
    (upperRenewal half (round + 1)).2.1 ≠ (upperRenewal half round).2.1 ∧
    (upperRenewal half (round + 2)).1 = (upperRenewal half round).1 + 6 ∧
    (upperRenewal half (round + 2)).2.1 = (upperRenewal half round).2.1 := by
  simp only [upperRenewal]
  omega

/-- 第47条。「その他」は個別の選挙事項を番号で区別する。 -/
inductive ElectionMatter where
  | district | voting | other (id : Nat)

def ElectionByLaw (regulated : House → ElectionMatter → Prop) : Prop :=
  ∀ h m, regulated h m

/-- 両院とも選挙区と投票方法を定めていても、残る事項の法定を別に確認する。 -/
theorem election_residual_iff (regulated : House → ElectionMatter → Prop)
    (base : ∀ h, regulated h .district ∧ regulated h .voting) :
    ElectionByLaw regulated ↔
      ∀ n, regulated .lower (.other n) ∧ regulated .upper (.other n) := by
  constructor
  · exact fun h n => ⟨h .lower (.other n), h .upper (.other n)⟩
  · intro extra h m
    cases m with
    | district => exact (base h).1
    | voting => exact (base h).2
    | other id =>
      cases h with
      | lower => exact (extra id).1
      | upper => exact (extra id).2

/-- 第48条。同一人の両院の在任期間を、開始を含み終了を含まない区間で与える。 -/
structure Term where
  start : Nat
  stop : Nat
  valid : start < stop

def SingleHouse (l u : Term) : Prop :=
  ¬ ∃ t : Nat, l.start ≤ t ∧ t < l.stop ∧ u.start ≤ t ∧ t < u.stop

theorem no_overlap_iff (l u : Term) :
    SingleHouse l u ↔ l.stop ≤ u.start ∨ u.stop ≤ l.start := by
  have hl := l.valid
  have hu := u.valid
  constructor
  · intro h
    apply Classical.byContradiction
    intro neither
    exact h ⟨max l.start u.start, by omega, by omega, by omega, by omega⟩
  · rintro h ⟨t, _, _, _, _⟩
    omega

/-- 第49条。各議員の所定期間について、法定の支給額と国庫からの受取額を照合する。
金額の相当性は外部の述語で与え、定数や一律額を仮定しない。 -/
structure Allowance where
  statutory : Nat
  received : Nat
  treasury : Bool

def Allowances (adequate : Nat → Prop) (xs : List Allowance) : Prop :=
  ∀ x ∈ xs, x.treasury = true ∧ adequate x.statutory ∧ x.received = x.statutory

theorem allowance_totals (adequate : Nat → Prop) (xs : List Allowance)
    (h : Allowances adequate xs) :
    (xs.map Allowance.received).sum = (xs.map Allowance.statutory).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have first := (h x (by simp)).2.2
    have rest := ih (fun y hy => h y (by simp [hy]))
    simp [first, rest]

/-- 第50条。両院の議員について会期中の新たな逮捕の禁止と、
会期前に逮捕され、引き続き身柄を拘束されている議員の釈放義務を別々に表す。法定例外は前者に限る。 -/
def arrestBar (inSession statutoryException : Bool) : Bool :=
  inSession && !statutoryException

def releaseDue (inSession detainedBefore : Bool) (own : House) (request : Option House) : Bool :=
  inSession && detainedBefore && decide (request = some own)

/-- 釈放義務が生じているにもかかわらず新たな逮捕への禁止が働かないという
二つの条件から、法定例外の存在も導ける。 -/
theorem release_despite_exception (inSession statutoryException detainedBefore : Bool)
    (own : House) (request : Option House) :
    (arrestBar inSession statutoryException = false ∧
      releaseDue inSession detainedBefore own request = true) ↔
      statutoryException = true ∧ inSession = true ∧ detainedBefore = true ∧
      request = some own := by
  cases inSession <;> simp [arrestBar, releaseDue]

/-- 第51条。両院の議員が議院で行った対象行為について、院外で責任を問う場合だけを
対象とする。院内の懲罰の可否は判断しない。 -/
inductive ParliamentaryAct where
  | speech | debate | vote | other
  deriving DecidableEq

structure Claim where
  inChamber : Bool
  act : ParliamentaryAct
  outside : Bool

def protectedClaim (c : Claim) : Bool := c.inChamber && c.outside && c.act != .other

theorem external_claim_iff (xs : List Claim) :
    xs.any protectedClaim = true ↔
      ∃ c ∈ xs, c.inChamber = true ∧ c.outside = true ∧
        (c.act = .speech ∨ c.act = .debate ∨ c.act = .vote) := by
  have check (c : Claim) : protectedClaim c = true ↔
      c.inChamber = true ∧ c.outside = true ∧
        (c.act = .speech ∨ c.act = .debate ∨ c.act = .vote) := by
    cases h : c.act <;> simp [protectedClaim, h]
  simp only [List.any_eq_true, check]

/-- 第52条。各年の召集記録。臨時会や特別会は回数に含めない。 -/
inductive Session where
  | regular | extraordinary | special
  deriving DecidableEq

def AnnualSession (sessions : List Session) : Prop := sessions.count .regular = 1

/-- 任意の位置の記録を境に、前後のどちらかだけに常会が一回ある。 -/
theorem annual_split (a b : List Session) :
    AnnualSession (a ++ b) ↔
      (AnnualSession a ∧ .regular ∉ b) ∨ (.regular ∉ a ∧ AnnualSession b) := by
  rw [← List.count_eq_zero, ← List.count_eq_zero]
  unfold AnnualSession
  rw [List.count_append]
  omega

/-! ## 国政調査・大臣の出席・弾劾裁判所 -/

/-- 第62条。案件ごとに調査する院、国政該当性、証人・記録の関連性を与える。
同一の番号が証人と記録を表す場合でも、関連性は別々に認定する。 -/
structure Inquiry where
  chamber : House
  national : Bool
  witness : Nat → Bool
  record : Nat → Bool

inductive InquiryAct where
  | investigate
  | summon (id : Nat)
  | testimony (id : Nat)
  | documents (id : Nat)

/-- 各院が自らの調査について持つ権限。個々の議員による単独の請求、
証人の拒絶事由や制裁、他の憲法上の制約はここでは扱わない。 -/
def inquiryPower (h : House) (q : Inquiry) (act : InquiryAct) : Bool :=
  decide (h = q.chamber) && q.national &&
    match act with
    | .investigate => true
    | .summon id | .testimony id => q.witness id
    | .documents id => q.record id

theorem inquiry_bundle_iff (h : House) (q : Inquiry) (w r : Nat) :
    (inquiryPower h q (.summon w) = true ∧ inquiryPower h q (.testimony w) = true ∧
      inquiryPower h q (.documents r) = true) ↔
    (inquiryPower h q .investigate = true ∧ q.witness w = true ∧ q.record r = true) := by
  simp [inquiryPower, and_assoc]
  grind

/-- 第63条。総理を含む国務大臣の出席。答弁・説明のため求められた場合の
出席義務を優先して表示し、議案について発言するための任意出席と区別する。 -/
inductive Role where
  | prime | minister | other
  deriving DecidableEq

structure Visitor where
  role : Role
  seat : Option House

inductive Call where
  | answer | explain | other | none
  deriving DecidableEq

inductive Appearance where
  | required | permittedSpeech | outside
  deriving DecidableEq

def appearance (p : Visitor) (speechOnBill : Bool) (request : Call) : Appearance :=
  if p.role = .other then .outside
  else if request = .answer ∨ request = .explain then .required
  else if speechOnBill then .permittedSpeech
  else .outside

/-- 議席の有無にかかわらず、出席義務と任意出席とを判別する。 -/
theorem minister_appearance (p : Visitor) (minister : p.role ≠ .other)
    (speech : Bool) (r : Call) :
    (appearance p speech r = .required ↔ r = .answer ∨ r = .explain) ∧
    (appearance p speech r = .permittedSpeech ↔
      speech = true ∧ r ≠ .answer ∧ r ≠ .explain) := by
  cases r <;> cases speech <;> simp [appearance, minister]

/-- 第64条。裁判員名簿を両院議員の所属院で表し、議員でない者は none。
法律上の弾劾手続と国会による設置を独立に確認する。員数や定足数は別問題。 -/
structure Tribunal where
  founder : Organ
  statutory : Bool
  panel : List (Option House)

def ImpeachmentCourt (t : Tribunal) : Prop :=
  t.founder = .diet ∧ t.statutory = true ∧ none ∉ t.panel ∧
  some .lower ∈ t.panel ∧ some .upper ∈ t.panel

/-- 罷免の訴追を受けた裁判官を対象とする制度上の条件。罷免の当否は含まない。 -/
def ImpeachmentCase (t : Tribunal) (judge chargedForRemoval : Bool) : Prop :=
  ImpeachmentCourt t ∧ judge = true ∧ chargedForRemoval = true

theorem impeachment_panel_bound (t : Tribunal) (judge charged : Bool)
    (h : ImpeachmentCase t judge charged) :
    2 ≤ t.panel.length ∧ ¬ ∃ house, ∀ x ∈ t.panel, x = some house := by
  obtain ⟨lo, up⟩ := h.1.2.2.2
  constructor
  · cases hp : t.panel with
    | nil => simp [hp] at lo
    | cons x xs =>
      cases xs with
      | nil => simp [hp] at lo up; simp [lo.symm] at up
      | cons y ys => simp
  · rintro ⟨house, same⟩
    have overlap := (same _ lo).trans (same _ up).symm
    contradiction

/-! ## 行政権と内閣 -/

/-- 第65条。行政権の機関としての帰属を表す。
このモデルでは行政権の帰属機関を一つに限ると仮定する。
行政事務の分担、独立行政委員会の権限、個別処分の適法性は対象外。 -/
def ExecutiveAuthority (vested : Organ → Prop) : Prop :=
  vested .cabinet ∧ ∀ o, vested o → o = .cabinet

/-- 第41条と第65条を同時に満たす帰属関係の下で、国の立法機関と行政権の
帰属機関は異なる。個々の議員と大臣の兼職についての主張ではない。 -/
theorem separate_organs {highest legislature executive : Organ → Prop}
    (h : DietStatus highest legislature) (e : ExecutiveAuthority executive)
    (a b : Organ) (ha : legislature a) (hb : executive b) : a ≠ b := by
  rw [h.2.2 a ha, e.2 b hb]
  decide

/-- 第66条。首長、総理、その他の国務大臣を個人番号で表す。
法定の組織要件と文民該当性は認定済みとする。joint は個々の行政権行使について
内閣が機関に対し連帯責任を負う関係で、個人の損害賠償責任とは区別する。 -/
structure Cabinet where
  statutory : Bool
  chief : Nat
  prime : Nat
  ministers : List Nat
  civilian : Nat → Prop
  exercise : Nat → Prop
  joint : Nat → Organ → Prop

def CabinetOrder (c : Cabinet) : Prop :=
  c.statutory = true ∧ c.chief = c.prime ∧
  (∀ m ∈ c.prime :: c.ministers, c.civilian m) ∧
  (∀ act, c.exercise act → c.joint act .diet)

/-- 組織要件・文民要件・連帯責任のいずれかの不充足を個別の反例で示せる。 -/
theorem cabinet_violation_iff (c : Cabinet) :
    ¬ CabinetOrder c ↔ c.statutory = false ∨ c.chief ≠ c.prime ∨
      ¬c.civilian c.prime ∨ (∃ m ∈ c.ministers, ¬c.civilian m) ∨
      (∃ act, c.exercise act ∧ ¬c.joint act .diet) := by
  simp only [CabinetOrder, List.forall_mem_cons, not_and, Classical.not_forall,
    Bool.eq_false_iff]
  grind

end RoppoLean.ConstitutionIII
