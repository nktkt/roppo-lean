import Std

/-!
# 民法第五編の相続順位と法定相続分

原典は [民法](https://laws.e-gov.go.jp/law/129AC0000000089)。
lexifina/japan-law の act/1896/089/ 以下にある art-887.md、art-889.md、
art-890.md、art-900.md、art-901.md に対応する。
[国税庁 No.4132](https://www.nta.go.jp/taxes/shiraberu/taxanswer/sozoku/4132.htm)
も参照。

以下では、身分関係・欠格・廃除・放棄等の事実を外から与える。遺言による指定、
遺産分割協議、特別受益、寄与分、遺留分、同じ人の複数資格の調整等は扱わない。
計算するのは抽象的な法定相続分。金銭への換算や端数処理は行わない。
-/

namespace RoppoLean.Inheritance

/-- 第887条。ある子（または代襲者）について、既に確定した事情を一つ与える。 -/
inductive ChildStatus where
  | eligible
  | diedByOpening
  | disqualified
  | disinherited
  | renounced
  deriving DecidableEq, Repr

/-- 第887条2・3項。代襲の原因と直系卑属の要件だけを一世代ずつ判定する。
候補者本人の資格は別途必要。兄弟姉妹についての再代襲には用いない。 -/
def substitutionGate (s : ChildStatus) (lineal : Bool) : Bool :=
  match s with
  | .diedByOpening | .disqualified | .disinherited => lineal
  | .eligible | .renounced => false

theorem substitution_iff (s : ChildStatus) (lineal : Bool) :
    substitutionGate s lineal = true ↔
      lineal = true ∧ (s = .diedByOpening ∨ s = .disqualified ∨ s = .disinherited) := by
  cases s <;> simp [substitutionGate]

/-- 第889条1項1号。親等の近い順に並べた各世代の有資格者数から採用人数を求める。 -/
def nearest : List Nat → Nat
  | [] => 0
  | 0 :: rest => nearest rest
  | (n + 1) :: _ => n + 1

/-- 近い世代がすべて空なら、最初の非空世代だけが採用され、遠い世代は影響しない。 -/
theorem nearest_nonempty (before after : List Nat) (n : Nat)
    (empty : ∀ k ∈ before, k = 0) (pos : 0 < n) :
    nearest (before ++ n :: after) = n := by
  induction before with
  | nil => cases n <;> simp_all [nearest]
  | cons x xs ih =>
    have hx := empty x (by simp)
    subst x
    simpa [nearest] using ih (by intro k hk; exact empty k (by simp [hk]))

/-- 第887・889・890条。子と兄弟姉妹は各人の系統を一つの「枝」として数える。
本人が相続するか、適法な代襲者がいる場合だけ数え、代襲者が何人いても一枝とする。
全血・半血の区別は被相続人と兄弟姉妹との関係による。 -/
structure Family where
  spouse : Bool
  childBranches : Nat
  ascendants : List Nat
  fullBranches : Nat
  halfBranches : Nat
  deriving Repr

/-- 第900条4号ただし書。全血を2、半血を1とした兄弟姉妹の重みの合計。 -/
def Family.weight (f : Family) : Nat := 2 * f.fullBranches + f.halfBranches

/-- 共通分母と各分子。各欄は該当する一人（枝なら一枝）当たりで、
人数が0の欄は配分に算入しない。unassigned は対象者がいない場合の計算上の残りで、
相続人不存在の場合の財産の帰属はモデル外。 -/
structure Shares where
  denominator : Nat
  spouse : Nat
  child : Nat
  ascendant : Nat
  full : Nat
  half : Nat
  unassigned : Nat
  deriving DecidableEq, Repr

/-- 第887・889条で最優先の血族を選び、第890・900条に従い配偶者と配分する。 -/
def allocate (f : Family) : Shares :=
  let c := f.childBranches
  let a := nearest f.ascendants
  let w := f.weight
  if 0 < c then
    if f.spouse then ⟨2*c, c, 1, 0, 0, 0, 0⟩ else ⟨c, 0, 1, 0, 0, 0, 0⟩
  else if 0 < a then
    if f.spouse then ⟨3*a, 2*a, 0, 1, 0, 0, 0⟩ else ⟨a, 0, 0, 1, 0, 0, 0⟩
  else if 0 < w then
    if f.spouse then ⟨4*w, 3*w, 0, 0, 2, 1, 0⟩ else ⟨w, 0, 0, 0, 2, 1, 0⟩
  else if f.spouse then ⟨1, 1, 0, 0, 0, 0, 0⟩
  else ⟨1, 0, 0, 0, 0, 0, 1⟩

/-- 分配済みの分子を全員分（代襲者は枝ごと）合算する。 -/
def Shares.assigned (q : Shares) (f : Family) : Nat :=
  q.spouse + f.childBranches * q.child + nearest f.ascendants * q.ascendant +
  f.fullBranches * q.full + f.halfBranches * q.half

/-- 各配分の検査条件。計算方法から独立に、合計と配偶者の取扱いを規定する。 -/
structure Accounting (f : Family) (q : Shares) : Prop where
  positive : 0 < q.denominator
  conserved : q.assigned f + q.unassigned = q.denominator
  spouse_iff : 0 < q.spouse ↔ f.spouse = true
  unassigned_iff : 0 < q.unassigned ↔
    f.spouse = false ∧ f.childBranches = 0 ∧ nearest f.ascendants = 0 ∧
    f.fullBranches = 0 ∧ f.halfBranches = 0

/-- 人数に上限を設けず、配分の全分岐で検査条件を証明する。 -/
theorem accounting (f : Family) : Accounting f (allocate f) := by
  unfold allocate
  dsimp only
  repeat' split
  all_goals
    constructor <;> simp_all [Shares.assigned, Family.weight] <;> omega

/-- 対象者が一人でもいれば、その全員分の合計はちょうど1。 -/
theorem conservation (f : Family)
    (h : f.spouse = true ∨ 0 < f.childBranches ∨ 0 < nearest f.ascendants ∨
      0 < f.fullBranches ∨ 0 < f.halfBranches) :
    (allocate f).assigned f = (allocate f).denominator := by
  have a := (accounting f).conserved
  have b := (accounting f).unassigned_iff
  cases hs : f.spouse <;> simp [hs] at h b <;> omega

/-- 第887・889・900条1号。子の枝があれば下位は受けず、配偶者がいれば半分。 -/
theorem child_priority (f : Family) (h : 0 < f.childBranches) :
    0 < (allocate f).child ∧ (allocate f).ascendant = 0 ∧
    (allocate f).full = 0 ∧ (allocate f).half = 0 ∧
    (f.spouse = true → 2 * (allocate f).spouse = (allocate f).denominator) := by
  cases hs : f.spouse <;> simp [allocate, h, hs]

/-- 第889・900条2号。子の枝がなく直系尊属がいれば兄弟姉妹に先立つ。 -/
theorem ascendant_priority (f : Family) (hc : f.childBranches = 0)
    (ha : 0 < nearest f.ascendants) :
    (allocate f).child = 0 ∧ 0 < (allocate f).ascendant ∧
    (allocate f).full = 0 ∧ (allocate f).half = 0 ∧
    (f.spouse = true → 3 * (allocate f).spouse = 2 * (allocate f).denominator) := by
  cases hs : f.spouse <;> simp [allocate, hc, ha, hs] <;> omega

/-- 第889・900条3・4号。兄弟姉妹の番では全血と半血の一枝当たりの比は2対1。
配偶者がいれば、その取り分は兄弟姉妹の内訳によらず4分の3。 -/
theorem sibling_ratio (f : Family) (hc : f.childBranches = 0)
    (ha : nearest f.ascendants = 0) (hw : 0 < f.weight) :
    (allocate f).child = 0 ∧ (allocate f).ascendant = 0 ∧
    0 < (allocate f).half ∧ (allocate f).full = 2 * (allocate f).half ∧
    (f.spouse = true → 4 * (allocate f).spouse = 3 * (allocate f).denominator) := by
  cases hs : f.spouse <;> simp [allocate, hc, ha, hw, hs] <;> omega

/-- 第901条。既に資格が確定した代襲者の枝を一段だけ均分する。
分母が正の分数を、約分せずに表す。 -/
structure Portion where
  num : Nat
  den : Nat
  pos : 0 < den

def Portion.perBranch (p : Portion) (n : Nat) (hn : 0 < n) : Portion :=
  ⟨p.num, p.den * n, Nat.mul_pos p.pos hn⟩

/-- 均分後の n 枝の総和は元の一枝分に等しい。交差乗算で端数を生じさせない。
直系卑属の場合に限り、再代襲の各段でもこの計算を適用できる。 -/
theorem substitution_conservation (p : Portion) (n : Nat) (hn : 0 < n) :
    n * (p.perBranch n hn).num * p.den = p.num * (p.perBranch n hn).den := by
  simp only [Portion.perBranch, Nat.mul_comm, Nat.mul_left_comm]

-- 配偶者と子2枝。後順位の親と兄弟姉妹がいても各枝は1/4。
example : allocate ⟨true, 2, [2], 1, 1⟩ = ⟨4, 2, 1, 0, 0, 0, 0⟩ := by decide

-- 父母がおらず祖父母が2人。さらに遠い世代は数えない。
example : allocate ⟨true, 0, [0, 2, 3], 1, 1⟩ = ⟨6, 4, 0, 1, 0, 0, 0⟩ := by decide

-- 配偶者と全血・半血の兄弟姉妹が一枝ずつ。順に9/12、2/12、1/12。
example : allocate ⟨true, 0, [], 1, 1⟩ = ⟨12, 9, 0, 0, 2, 1, 0⟩ := by decide

-- 対象者がいない場合、分母は1のままで全額を未配分とする。
example : allocate ⟨false, 0, [0], 0, 0⟩ = ⟨1, 0, 0, 0, 0, 0, 1⟩ := by decide

end RoppoLean.Inheritance
