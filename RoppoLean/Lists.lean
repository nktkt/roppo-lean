import RoppoLean.Enumeration

/-!
# 列挙項目とその親の照合

同じ親行を持つ直下の項目だけを集める。入れ子を平坦化しない。
すべてのグループで、項目の意味や結合方法を外部から指定できる。
`suggest` は文言に基づく参考情報であり、評価の引数には自動採用しない。
-/

namespace RoppoLean.Lists

open Corpus Enumeration

structure Group where
  parent : Nat
  items : List Nat
  suggestion : Option Reading
  deriving Repr

structure Index where
  groups : List Group
  detached : List Nat
  deriving Repr

private def endsIn (s : String) (xs : List String) : Bool :=
  xs.any (fun x => s.endsWith x)

private def hasPart (s part : String) : Bool :=
  (s.splitOn part).length > 1

def suggest (l : Line) : Option Reading := do
  -- 複数の文やただし書がある場合は、どの文に係るかを別途検討する。
  if l.clauses.size != 1 then failure
  let c ← l.clauses[0]?
  if hasPart c.flags "unbalanced" || hasPart c.flags "proviso" then failure
  if hasPart c.flags "any-of" then return .anyOf
  if hasPart c.flags "all-of" then return .allOf
  if c.mode == some .ban && endsIn c.effect [
      "次に掲げる行為をしてはならない", "次の各号に掲げる行為をしてはならない",
      "次の行為をしてはならない"] then return .noneOf
  if c.mode == some .duty &&
      (hasPart c.effect "次に掲げる事項を" || hasPart c.effect "次の各号に掲げる事項を" ||
       hasPart c.effect "次に掲げる書類を" || hasPart c.effect "次の各号に掲げる書類を") &&
      endsIn c.effect ["登記しなければならない", "記載しなければならない",
        "提出しなければならない", "添付しなければならない", "記録しなければならない",
        "届け出なければならない", "通知しなければならない", "報告しなければならない",
        "明らかにしなければならない", "公表しなければならない"] then return .allOf
  none

/-- 行番号は1始まり。親を推定できない項目は独立して保持する。 -/
def index (d : Document) : Index := Id.run do
  let mut children : Std.TreeMap Nat (List Nat) := {}
  let mut detached := []
  for i in [:d.lines.size] do
    let some l := d.lines[i]? | continue
    if l.role != .item then continue
    if l.parent == 0 || l.parent > i then
      detached := (i+1) :: detached
    else
      children := children.insert l.parent ((i+1) :: children.getD l.parent [])
  let groups := children.toList.map fun (n, xs) =>
    Group.mk n xs.reverse (d.lines[n-1]?.bind suggest)
  return ⟨groups, detached.reverse⟩

/-- 適用範囲、例外、結合方法を確認した場合に限り評価する。
各項目に固有の条件や除外は、項目ごとに与える述語に含める。 -/
def Group.check (g : Group) (confirmed : Option Reading) (v : Nat → Option Bool) :
    Option Bool :=
  if g.items.isEmpty then none else confirmed.bind fun r => evaluate r g.items v

theorem Group.no_automatic_decision (g : Group) (v : Nat → Option Bool) :
    g.check none v = none := by simp [check]

theorem Group.must_confirm {g : Group} {r : Option Reading} {v : Nat → Option Bool}
    {b : Bool} (h : g.check r v = some b) :
    g.items ≠ [] ∧ ∃ a, r = some a ∧ evaluate a g.items v = some b := by
  cases r with
  | none => simp [Group.no_automatic_decision] at h
  | some a =>
    refine ⟨?_, a, rfl, ?_⟩
    · intro he
      simp [check, he] at h
    · unfold check at h
      split at h
      · contradiction
      exact h

theorem Group.sound {g : Group} {r : Reading} {v : Nat → Option Bool}
    {m : Nat → Bool} {b : Bool} (h : g.check (some r) v = some b)
    (hm : ∀ i ∈ g.items, Norm.Preserves (v i) (some (m i))) :
    Holds r g.items m ↔ b = true := by
  obtain ⟨_, a, eq, ev⟩ := Group.must_confirm h
  cases eq
  exact Enumeration.sound ev hm

end RoppoLean.Lists
