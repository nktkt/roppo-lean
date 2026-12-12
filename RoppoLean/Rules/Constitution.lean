import Std

/-!
# 国会の議決と憲法改正の数的要件

日本国憲法（constitution/1946/art-NNN.md）、国会法（act/1947/079/）と日本国憲法の改正手続に関する法律
（act/2007/051/art-NNN.md、以下「国民投票法」）。参照した衆議院の掲載本文：
* https://www.shugiin.go.jp/internet/itdb_annai.nsf/html/statics/shiryo/dl-constitution.htm
* https://www.shugiin.go.jp/internet/itdb_annai.nsf/html/statics/shiryo/dl-dietlaw.htm
* https://www.shugiin.go.jp/internet/itdb_kenpou.nsf/html/kenpou/tetsuzuki.htm

対象は各規定のうち明示した数的条件とその論理関係。総議員数、出席議員数、
有効な賛否の認定、期間の起算・満了、議事手続の適法性は外部で確定する。
日数は各条の規則で計算済みの値。暦日を入力する関数ではない。
-/

namespace RoppoLean.Constitution

/-- 人数とその部分集合。総議員、国務大臣、投票の母数を混同しない。 -/
structure Count where
  total : Nat
  part : Nat
  positive : 0 < total
  bounded : part ≤ total

/-- 第53条後段。いずれか一院の要求による召集決定義務の人数要件。 -/
def SessionRequest (lower upper : Count) : Prop :=
  lower.total ≤ 4 * lower.part ∨ upper.total ≤ 4 * upper.part

theorem sessionRequest_iff (lower upper : Count) :
    SessionRequest lower upper ↔
      (lower.total + 3) / 4 ≤ lower.part ∨ (upper.total + 3) / 4 ≤ upper.part := by
  unfold SessionRequest
  omega

/-- 合計で4分の1に達すれば十分だが、合計での判定は必要条件ではない。 -/
theorem aggregate_suffices_for_request (lower upper : Count)
    (h : lower.total + upper.total ≤ 4 * (lower.part + upper.part)) :
    SessionRequest lower upper := by
  unfold SessionRequest
  omega

example : SessionRequest ⟨4, 1, by decide, by decide⟩ ⟨4, 0, by decide, by decide⟩ ∧
    4 * (1 + 0) < 4 + 4 := by
  unfold SessionRequest
  decide

/-- 第54条1項。解散から総選挙、総選挙から召集までを別々に数える。 -/
def ElectionSchedule (toElection toSession : Nat) : Prop :=
  toElection ≤ 40 ∧ toSession ≤ 30

theorem electionSchedule_bound {a b : Nat} (h : ElectionSchedule a b) :
    a + b ≤ 70 ∧ (a + b = 70 ↔ a = 40 ∧ b = 30) := by
  unfold ElectionSchedule at h
  omega

example : 41 + 29 = 70 ∧ ¬ ElectionSchedule 41 29 := by
  unfold ElectionSchedule
  decide

/-- 一回の表決。総議員は正、出席ゼロは定足数判定で排除する。 -/
structure Division where
  members : Nat
  present : Nat
  yes : Nat
  positive : 0 < members
  attendance : present ≤ members
  votes : yes ≤ present

/-- 第56条1項。総議員の3分の1以上。 -/
def Quorum (v : Division) : Prop := v.members ≤ 3 * v.present

theorem quorum_iff (v : Division) : Quorum v ↔ (v.members + 2) / 3 ≤ v.present := by
  unfold Quorum
  omega

/-- 第56条2項。憲法上の特則がなく、母数が賛否の二者に分かれる場合に限定。
議長の裁決は同数の場合だけ使う。棄権等がある場合の扱いは決めない。 -/
def OrdinaryPass (v : Division) (chairYes : Bool) : Prop :=
  Quorum v ∧ (v.present < 2 * v.yes ∨ (v.present = 2 * v.yes ∧ chairYes = true))

theorem chair_decisive_iff (v : Division) :
    (OrdinaryPass v true ∧ ¬ OrdinaryPass v false) ↔
      Quorum v ∧ v.present = 2 * v.yes := by
  simp only [OrdinaryPass, Quorum, Bool.false_eq_true, and_false, or_false, and_true]
  omega

/-- 第55条ただし書（議席喪失）、第57条1項ただし書（秘密会）、
第58条2項ただし書（除名）、第59条2項（再可決）に共通する人数要件。
各手続固有の実体要件はここに含めない。 -/
def Supermajority (v : Division) : Prop :=
  Quorum v ∧ 2 * v.present ≤ 3 * v.yes

theorem supermajority_iff (v : Division) :
    Supermajority v ↔
      (v.members + 2) / 3 ≤ v.present ∧ (2 * v.present + 2) / 3 ≤ v.yes := by
  unfold Supermajority Quorum
  omega

/-- 定足数を併せると、総議員に対する賛成数の下限も得られる。 -/
theorem supermajority_bounds {v : Division} (h : Supermajority v) :
    v.present < 2 * v.yes ∧ (2 * v.members + 8) / 9 ≤ v.yes := by
  have hp := v.positive
  unfold Supermajority Quorum at h
  omega

/-- 第57条3項。議員ごとの表決の記載を求める人数。出席者の範囲内に限る。 -/
def RecordRequest (v : Division) (requests : Nat) : Prop :=
  Quorum v ∧ requests ≤ v.present ∧ v.present ≤ 5 * requests

theorem recordRequest_iff (v : Division) (n : Nat) :
    RecordRequest v n ↔ Quorum v ∧ (v.present + 4) / 5 ≤ n ∧ n ≤ v.present := by
  unfold RecordRequest Quorum
  omega

/-- 第59条。衆議院が先に可決した通常の法律案について、参議院の応答を表す。
未議決時の日数は受領後の休会期間を除いた満了日数。みなし否決には
衆議院による選択が必要で、期間経過だけでは成立しない。 -/
inductive BillResponse where
  | agreed
  | different
  | pending (days : Nat) (deemedRejected : Bool)

/-- 第59条1・2・4項の二つの可決経路。再議決をしていない場合は none。
両院協議会の手続や憲法上の特則のある案件を除く。 -/
def BillPass (response : BillResponse) (secondVote : Option Division) : Prop :=
  let repassed := ∃ v, secondVote = some v ∧ Supermajority v
  match response with
  | .agreed => True
  | .different => repassed
  | .pending days deemed => 60 ≤ days ∧ deemed = true ∧ repassed

theorem different_bill_iff (v : Division) :
    BillPass .different (some v) ↔
      (v.members + 2) / 3 ≤ v.present ∧ (2 * v.present + 2) / 3 ≤ v.yes := by
  simp [BillPass, supermajority_iff]

theorem pending_bill_iff (days : Nat) (deemed : Bool) (v : Division) :
    BillPass (.pending days deemed) (some v) ↔
      60 ≤ days ∧ deemed = true ∧
      (v.members + 2) / 3 ≤ v.present ∧ (2 * v.present + 2) / 3 ≤ v.yes := by
  simp [BillPass, supermajority_iff]

theorem no_automatic_bill (days : Nat) (v : Option Division) :
    ¬ BillPass (.pending days false) v ∧ ¬ BillPass (.pending days true) none := by
  simp [BillPass]

/-- 切り上げた人数で再議決を計算する。 -/
def checkSecondVote : Option Division → Bool
  | none => false
  | some v => decide ((v.members + 2) / 3 ≤ v.present ∧
                       (2 * v.present + 2) / 3 ≤ v.yes)

/-- 第59条のモデルに対する実行可能な判定器。 -/
def checkBill (response : BillResponse) (secondVote : Option Division) : Bool :=
  match response with
  | .agreed => true
  | .different => checkSecondVote secondVote
  | .pending days deemed => decide (60 ≤ days) && deemed && checkSecondVote secondVote

theorem checkBill_correct (r : BillResponse) (second : Option Division) :
    checkBill r second = true ↔ BillPass r second := by
  cases r <;> cases second <;>
    simp [checkBill, checkSecondVote, BillPass, supermajority_iff, and_assoc]

example : let v : Division := ⟨9, 3, 2, by decide, by decide, by decide⟩
          checkBill (.pending 59 true) (some v) = false ∧
          checkBill (.pending 60 false) (some v) = false ∧
          checkBill (.pending 60 true) (some v) = true := by decide

/-- 第60条2項、第61条、第67条2項。両院の不一致と未議決は別の経路。
different の引数は法定の協議会を開いても不一致だったかを示す。
pending の日数は予算等の受領後または首班指名の衆議院議決後で休会中を除く。 -/
inductive UpperResponse where
  | agreed
  | different (conferenceFailed : Bool)
  | pending (days : Nat)

/-- 衆議院の議決が特例によって国会の議決になる条件。 -/
def LowerPriority (limit : Nat) (response : UpperResponse) : Prop :=
  match response with
  | .agreed => False
  | .different failed => failed = true
  | .pending days => limit ≤ days

def BudgetPriority := LowerPriority 30
def TreatyPriority := BudgetPriority
def NominationPriority := LowerPriority 10

/-- 同じ応答と算入日数を仮定したとき、二つの期限による違いをちょうど特徴づける。 -/
theorem priority_gap (r : UpperResponse) :
    (NominationPriority r ∧ ¬ BudgetPriority r ∧ ¬ TreatyPriority r) ↔
      ∃ d, r = .pending d ∧ 10 ≤ d ∧ d < 30 := by
  cases r <;> simp [TreatyPriority, BudgetPriority, NominationPriority, LowerPriority]

/-- 第68条1項ただし書。任命される国務大臣のうち国会議員である者の割合。 -/
def MinisterMajority (ministers : Count) : Prop := ministers.total < 2 * ministers.part

theorem ministers_outnumber_others (m : Count) :
    MinisterMajority m ↔ m.total - m.part < m.part := by
  have hb := m.bounded
  unfold MinisterMajority
  omega

/-- 第69条。衆議院の不信任案可決又は信任案否決を入力する。
解散の有無を10日の期間満了後に評価する。none は解散なし。 -/
def ResignationTrigger (noConfidencePassed confidenceDefeated : Bool)
    (dissolvedOn : Option Nat) : Prop :=
  (noConfidencePassed = true ∨ confidenceDefeated = true) ∧
    ¬ ∃ day, dissolvedOn = some day ∧ day ≤ 10

theorem dissolution_iff (a b : Bool) (day : Nat) :
    ResignationTrigger a b (some day) ↔ (a = true ∨ b = true) ∧ 10 < day := by
  simp [ResignationTrigger]

/-- 第95条。一団体だけに適用される特別法の住民投票における必要条件。
母数と賛成票の認定は外部入力。 -/
def LocalConsent (poll : Count) : Prop := poll.total < 2 * poll.part

theorem localConsent_iff (poll : Count) :
    LocalConsent poll ↔ poll.total / 2 + 1 ≤ poll.part := by
  unfold LocalConsent
  omega

inductive House where
  | lower
  | upper

/-- 国会法第56条1項、第57条、第57条の2、第68条の2・の4。
ordinary は各条の特則がない議員発議・修正動議。funded は予算を伴う法律案の発議、
予算の増額又は新たな予算を伴う法律案の修正動議、予算の修正動議。
constitutional は憲法改正原案の議員発議・修正動議。分類済みの議案を入力する。
ここでの賛成者数は国会による改正発議の議決票数とは別である。 -/
inductive Proposal where
  | ordinary
  | funded
  | constitutional

def requiredSupport : House → Proposal → Nat
  | .lower, .ordinary => 20
  | .upper, .ordinary => 10
  | .lower, .funded => 50
  | .upper, .funded => 20
  | .lower, .constitutional => 100
  | .upper, .constitutional => 50

theorem support_strict_order (house : House) :
    requiredSupport house .ordinary < requiredSupport house .funded ∧
    requiredSupport house .funded < requiredSupport house .constitutional := by
  cases house <;> decide

/-- 同数の賛成者で参議院の人数要件だけを満たす範囲。 -/
theorem upper_only_support (p : Proposal) (n : Nat) :
    (requiredSupport .upper p ≤ n ∧ ¬ requiredSupport .lower p ≤ n) ↔
      match p with
      | .ordinary => 10 ≤ n ∧ n ≤ 19
      | .funded => 20 ≤ n ∧ n ≤ 49
      | .constitutional => 50 ≤ n ∧ n ≤ 99 := by
  cases p <;> simp only [requiredSupport] <;> omega

/-- 第96条1項。発議には各院で総議員を母数とする。 -/
def Initiation (lower upper : Division) : Prop :=
  2 * lower.members ≤ 3 * lower.yes ∧ 2 * upper.members ≤ 3 * upper.yes

theorem initiation_implies_supermajorities {l u : Division} (h : Initiation l u) :
    Supermajority l ∧ Supermajority u := by
  have hl := l.attendance
  have hu := u.attendance
  have yl := l.votes
  have yu := u.votes
  unfold Initiation at h
  unfold Supermajority Quorum
  omega

/-- 両院合計で3分の2かつ各院の出席者の3分の2でも、発議の人数要件には足りない例。 -/
theorem aggregate_insufficient :
    ∃ l u : Division, Supermajority l ∧ Supermajority u ∧
      2 * (l.members + u.members) ≤ 3 * (l.yes + u.yes) ∧ ¬ Initiation l u := by
  refine ⟨⟨6, 6, 6, by decide, by decide, by decide⟩,
          ⟨6, 3, 2, by decide, by decide, by decide⟩, ?_⟩
  unfold Supermajority Quorum Initiation
  decide

/-- 国民投票法第2条1項。国会が議決した期日が法定の範囲内かだけを扱う。 -/
def ReferendumWindow (day : Nat) : Prop := 60 ≤ day ∧ day ≤ 180

theorem referendumWindow_iff (day : Nat) :
    ReferendumWindow day ↔ ∃ offset : Nat, offset < 121 ∧ day = 60 + offset := by
  unfold ReferendumWindow
  constructor
  · intro h
    exact ⟨day - 60, by omega, by omega⟩
  · rintro ⟨offset, _, _⟩
    omega

/-- 国民投票法第98条2項。投票総数に無効票は加えない。 -/
def ReferendumTotal (yes no : Nat) : Nat := yes + no

/-- 国民投票法第126条1項、憲法第96条1項。投票総数の半数超。 -/
def ReferendumApproval (yes no : Nat) : Prop := ReferendumTotal yes no < 2 * yes

theorem referendumApproval_iff (yes no : Nat) :
    ReferendumApproval yes no ↔ no < yes := by
  unfold ReferendumApproval ReferendumTotal
  omega

/-- 発議と投票の両方の数的条件を整数の下限で記述する。公布や争訟は条件に含めない。 -/
theorem amendment_counts (l u : Division) (yes no : Nat) :
    (Initiation l u ∧ ReferendumApproval yes no) ↔
      (2 * l.members + 2) / 3 ≤ l.yes ∧ (2 * u.members + 2) / 3 ≤ u.yes ∧
      no + 1 ≤ yes := by
  rw [referendumApproval_iff]
  unfold Initiation
  omega

/-- 同数のときは議院の通常議決と違い、議長の裁決で補う余地はこの条件にない。 -/
theorem tied_referendum_fails (n : Nat) : ¬ ReferendumApproval n n := by
  rw [referendumApproval_iff]
  omega

/-- 国民投票法第127条。所定の当事者・裁判所を前提とした告示後の出訴期間。 -/
def TimelyChallenge (day : Nat) : Prop := day ≤ 30

/-- 第128条1項3号の票数確定の誤りだけが問題となる場合に限定。
第127条の適式な出訴について、誤りの認定を外部入力し、当該誤りの訂正により
承認結果が変わり得るかを、あり得る訂正値の集合 possible で表現する。
1・2号、訴訟要件の法的判断、無効の範囲はこのモデルに含めない。 -/
def CountErrorGround (day yes no : Nat) (errorFound : Prop)
    (possible : Nat → Nat → Prop) : Prop :=
  TimelyChallenge day ∧ errorFound ∧
    ∃ y n, possible y n ∧ ¬ (ReferendumApproval yes no ↔ ReferendumApproval y n)

/-- 当初の賛成多数が反対多数又は同数に変わる訂正候補がある場合を正確に判定する。 -/
theorem countErrorGround_iff {yes no : Nat} (approved : ReferendumApproval yes no)
    (day : Nat) (errorFound : Prop) (possible : Nat → Nat → Prop) :
    CountErrorGround day yes no errorFound possible ↔
      day < 31 ∧ errorFound ∧ ∃ y n, possible y n ∧ y ≤ n := by
  simp only [CountErrorGround, TimelyChallenge, approved, true_iff, referendumApproval_iff,
    Nat.not_lt]
  rw [show day ≤ 30 ↔ day < 31 by omega]

/-- 訂正で失い得る賛成票と増え得る反対票の合計より票差が大きい場合。 -/
theorem margin_excludes_count_error_ground
    (day yes no lost gained : Nat) (errorFound : Prop) (possible : Nat → Nat → Prop)
    (margin : no + lost + gained < yes)
    (bound : ∀ y n, possible y n → yes ≤ y + lost ∧ n ≤ no + gained) :
    ¬ CountErrorGround day yes no errorFound possible := by
  rintro ⟨_, _, y, n, correction, changed⟩
  have h := bound y n correction
  simp only [referendumApproval_iff] at changed
  omega

end RoppoLean.Constitution
