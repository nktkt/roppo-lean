import Std

/-!
# 商人間の売買・株主総会の法定要件

* [商法](https://laws.e-gov.go.jp/law/132AC0000000048)
  lexifina/japan-law の act/1899/048/art-524.md ～ art-528.md
* [会社法](https://laws.e-gov.go.jp/law/417AC0000000086)
  act/2005/086/ の art-297.md、art-303.md、art-308.md、art-309.md、
  art-311.md、art-312.md、art-319.md、art-320.md

商法の各関数は商人間の売買を前提とする。「相当」「直ちに」「悪意」等の認定、
期間計算や特約の効力は扱わない。会社法では定款の別段の定め・特則のない場合に
指定された条項の要件だけを調べる。個別の決議の有効性全般は判定しない。
-/

namespace RoppoLean.Commerce

/-! ## 商法第二編第二章 -/

/-- 第524条1・2項。受領拒絶・受領不能を選言とし、価格低落のおそれがあれば
相当期間を定めた催告を省略できる。競売後の通知義務は別に残る。 -/
def auctionAllowed (refused unable demanded risk : Bool) : Bool :=
  (refused || unable) && (demanded || risk)

theorem auction_without_demand (refused unable risk : Bool) :
    auctionAllowed refused unable false risk = true ↔
      (refused = true ∨ unable = true) ∧ risk = true := by
  simp [auctionAllowed]

/-- 第524条3項。競売代価を代金の未払分の範囲で充当し、残りを供託する場合。 -/
def depositBalance (proceeds applied : Nat) : Nat := proceeds - applied

theorem proceeds_conserved (proceeds unpaid applied : Nat)
    (valid : applied ≤ min proceeds unpaid) :
    depositBalance proceeds applied + applied = proceeds ∧
    proceeds - unpaid ≤ depositBalance proceeds applied := by
  unfold depositBalance
  omega

/-- 第525条。時期を逃すと目的達成不能であることが、売買の性質または当事者の
意思表示から認められる場合の解除擬制。missed は不履行のまま当該時期が過ぎたこと。 -/
def deemedCancellation (byNature byDeclaration missed immediateClaim : Bool) : Bool :=
  (byNature || byDeclaration) && missed && !immediateClaim

theorem cancellation_on_delay (byNature byDeclaration immediateClaim : Bool)
    (essential : byNature = true ∨ byDeclaration = true) :
    deemedCancellation byNature byDeclaration true immediateClaim = true ↔
      immediateClaim = false := by
  simp [deemedCancellation, essential]

/-- 第526条2項。一つの不適合ごとに判定する。「潜在」は直ちには発見できない場合。 -/
inductive Defect where
  | kind | quality | quantity
  deriving DecidableEq, Repr

inductive Discovery where
  | onInspection
  | latentWithinSixMonths
  | other
  deriving DecidableEq, Repr

/-- 商人間で買主が目的物を受領済みの場面。第526条2項に明記された発見後の
通知欠缺による制限（追完・代金減額・損害賠償・解除）だけを抽出する。
false は救済可能という結論を含まない。検査を怠った場合や六箇月経過後の
法律関係は判断しない。第3項の例外は第1項の検査義務には及ばない。 -/
def noticeBar (d : Defect) (found : Discovery) (sellerKnew sentImmediately : Bool) : Bool :=
  let covered := match found with
    | .onInspection => true
    | .latentWithinSixMonths => d != .quantity
    | .other => false
  covered && !sellerKnew && !sentImmediately

theorem notice_exception (d : Defect) (found : Discovery) (knew sent : Bool)
    (h : knew = true ∨ sent = true) : noticeBar d found knew sent = false := by
  rcases h with h | h <;> simp [noticeBar, h]

theorem quantity_distinction (d : Defect) :
    noticeBar d .onInspection false false = true ∧
    (noticeBar d .latentWithinSixMonths false false = true ↔
      d = .kind ∨ d = .quality) := by
  cases d <;> decide

/-- 第527条1・4項。受領後に解除した場面の買主の措置と、第528条による準用。
sameArea は営業所（なければ住所）が同じ市町村。危険時の競売には裁判所の
許可が必要で、代価の保管又は供託、売主への遅滞ない通知を伴う。 -/
inductive Custody where
  | outside
  | keepOrDeposit
  | seekPermissionAndAuction
  deriving DecidableEq, Repr

def custody (sameArea risk : Bool) : Custody :=
  if sameArea then .outside else if risk then .seekPermissionAndAuction else .keepOrDeposit

/-- 第528条による準用対象の数量。異品なら引渡し全量、同種なら数量超過分。
異品かどうかは引渡し分全体について一様と仮定する。 -/
def coveredUnits (different : Bool) (ordered delivered : Nat) : Nat :=
  if different then delivered else delivered - ordered

def analogousCustody (sameArea risk different : Bool) (ordered delivered : Nat) : Custody :=
  if coveredUnits different ordered delivered = 0 then .outside else custody sameArea risk

theorem custody_scope (sameArea risk different : Bool) (ordered delivered : Nat) :
    analogousCustody sameArea risk different ordered delivered ≠ .outside ↔
      sameArea = false ∧
      ((different = true ∧ 0 < delivered) ∨ (different = false ∧ ordered < delivered)) := by
  cases sameArea <;> cases risk <;> cases different <;>
    simp [analogousCustody, coveredUnits, custody] <;> omega

/-! ## 株主総会の招集・議題提案 -/

/-- 第297条1～3項・第303条2～4項。対象事項に議決権のある株主を前提とする。
total は当該事項の有資格議決権総数で正とし、期間内の分母は一定と仮定する。
held は公開会社なら六箇月継続保有分、非公開会社なら現在の保有分とする。 -/
def convocationThreshold (total held : Nat) : Bool := 3 * total ≤ 100 * held

/-- 取締役会設置会社での議題の追加請求。総会の八週間前までの請求を前提とする。 -/
def agendaThreshold (total held : Nat) : Bool := total ≤ 100 * held || 300 ≤ held

/-- 同じ分母・保有期間の下では招集請求の持株要件が議題提案の持株要件を含意する。
招集理由提示や期限等、手続要件についての含意はない。 -/
theorem convocation_implies_agenda (total held : Nat)
    (h : convocationThreshold total held = true) : agendaThreshold total held = true := by
  simp [convocationThreshold, agendaThreshold] at *
  omega

theorem agenda_minimum (total held : Nat) :
    agendaThreshold total held = true ↔ min ((total + 99) / 100) 300 ≤ held := by
  simp [agendaThreshold]
  omega

/-! ## 議決権と決議 -/

/-- 第308条。議決権のある普通株式の単一銘柄を持つ一名について計算する。
単元の定めがない場合は単元を1とする。省令による除外は認定済みとする。 -/
def votingRights (shares lot : Nat) (treasury excluded : Bool) : Nat :=
  if treasury || excluded then 0 else shares / lot

theorem excluded_no_votes (shares lot : Nat) (treasury excluded : Bool)
    (h : treasury = true ∨ excluded = true) :
    votingRights shares lot treasury excluded = 0 := by
  simp [votingRights, h]

theorem unit_remainder (shares lot : Nat) (positive : 0 < lot) :
    shares % lot + lot * votingRights shares lot false false = shares ∧
    shares % lot < lot := by
  exact ⟨Nat.mod_add_div shares lot, Nat.mod_lt shares positive⟩

/-- 第311条2項・第312条3項。書面行使・電磁的方法による行使を出席議決権に
算入する。対面等の票数を含め、手続適合性を審査し重複を除いた数を入力する。 -/
def attendance (inPerson paper electronic : Nat) : Nat := inPerson + paper + electronic

/-- 第309条1・2項。total は当該議決権総数、present は出席議決権数。
賛成票が出席数を超える等の入力は棄却する。決議種別は別途確定する。 -/
def ordinary (total present yes : Nat) : Bool :=
  decide (yes ≤ present ∧ present ≤ total ∧ total < 2 * present ∧ present < 2 * yes)

def special (total present yes : Nat) : Bool :=
  decide (yes ≤ present ∧ present ≤ total ∧ total < 2 * present ∧ 2 * present ≤ 3 * yes)

/-- 特別決議の既定の票数要件を満たす票数は普通決議の既定の票数要件も満たす。 -/
theorem special_implies_ordinary (total present yes : Nat)
    (h : special total present yes = true) : ordinary total present yes = true := by
  simp [ordinary, special] at *
  omega

/-- 過半数の定足数は切り捨て後に1を足す。賛成要件の3分の2は切り上げる。 -/
theorem special_minimum (total present yes : Nat)
    (valid : yes ≤ present) (bounded : present ≤ total) :
    special total present yes = true ↔
    total / 2 + 1 ≤ present ∧ (2 * present + 2) / 3 ≤ yes := by
  simp [special, valid, bounded]
  omega

/-- 重複なしで賛成総数を変えずに書面行使と電磁的行使を振り替えても、
出席議決権数に基づく普通・特別両決議の判定は不変。 -/
theorem channel_invariance (total inPerson yes p₁ e₁ p₂ e₂ : Nat)
    (equal : p₁ + e₁ = p₂ + e₂) :
    ordinary total (attendance inPerson p₁ e₁) yes =
      ordinary total (attendance inPerson p₂ e₂) yes ∧
    special total (attendance inPerson p₁ e₁) yes =
      special total (attendance inPerson p₂ e₂) yes := by
  simp [attendance, Nat.add_assoc, equal]

/-! ## 決議と報告の省略 -/

/-- 同意は書面又は電磁的記録によるものに限る。各株主について当該事項の
議決権の有無と、当該手続への同意の有無を記録する。 -/
structure Response where
  canVote : Bool
  consent : Bool

/-- 第319条1項。取締役又は株主による適法な提案がある場合の同意要件。 -/
def resolutionConsent (xs : List Response) : Bool := xs.all fun x => !x.canVote || x.consent

/-- 第320条。取締役による株主全員への通知を前提とした報告省略の同意要件。 -/
def reportConsent (xs : List Response) : Bool := xs.all fun x => x.consent

/-- 同一の回答の集合に二つの同意要件を適用したとき、結果に差が出る条件。
省略される手続や、どの事項への同意があったかは入力時に区別する。 -/
theorem consent_gap (xs : List Response) :
    resolutionConsent xs = true ∧ reportConsent xs = false ↔
      (∀ x ∈ xs, x.canVote = true → x.consent = true) ∧
      (∃ x ∈ xs, x.canVote = false ∧ x.consent = false) := by
  have voting : resolutionConsent xs = true ↔
      ∀ x ∈ xs, x.canVote = true → x.consent = true := by
    simp only [resolutionConsent, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro h x hx v
      simpa [v] using h x hx
    · intro h x hx
      cases v : x.canVote
      · exact Or.inl rfl
      · exact Or.inr (h x hx v)
  rw [voting, reportConsent, List.all_eq_false]
  constructor
  · rintro ⟨h, x, hx, no⟩
    exact ⟨h, x, hx, Bool.eq_false_iff.mpr (fun v => no (h x hx v)), Bool.eq_false_iff.mpr no⟩
  · rintro ⟨h, x, hx, _, no⟩
    exact ⟨h, x, hx, Bool.eq_false_iff.mp no⟩

example : noticeBar .quality .latentWithinSixMonths false false = true := by decide
example : analogousCustody false true false 10 11 = .seekPermissionAndAuction := by decide
example : ordinary 100 50 50 = false := by decide
example : special 100 (attendance 40 15 5) 40 = true := by decide
example : special 100 (attendance 40 15 5) 39 = false := by decide
example : agendaThreshold 100000 300 = true ∧ convocationThreshold 100000 300 = false := by decide

end RoppoLean.Commerce
