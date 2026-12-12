import RoppoLean.Lists

open RoppoLean.Corpus RoppoLean.Lists RoppoLean.Enumeration

-- 原文行の番号をそのまま使う。親3の下に5、7、そのうち5の下に6がある。
private def sample : Document :=
  ⟨"000000000000000", "test.md", "fixture", .article, #[
    ⟨.item, 0, "親不明", #[]⟩,
    ⟨.blank, 0, "", #[]⟩,
    ⟨.article, 0, "次に掲げる事項を記載しなければならない。",
      #[⟨some .duty, 0, 20, "", .top, .neg .top, "次に掲げる事項を記載しなければならない", ""⟩]⟩,
    ⟨.blank, 0, "", #[]⟩,
    ⟨.item, 3, "一", #[]⟩,
    ⟨.item, 5, "イ", #[]⟩,
    ⟨.item, 3, "二", #[]⟩]⟩

#guard (index sample).detached == [1]
#guard (index sample).groups.map (fun g => (g.parent, g.items)) == [(3,[5,7]), (5,[6])]
#guard (index sample).groups.map (·.suggestion) == [some .allOf, none]

private def firstGroup := Group.mk 3 [5,7] (some .allOf)
private def onlySeven (x : Bool) (n : Nat) : Option Bool := if n == 7 then some x else none

-- 候補の確認がない場合は判定しない。
example : firstGroup.check none (onlySeven false) = none ∧
    firstGroup.check (some .allOf) (onlySeven false) = some false ∧
    firstGroup.check (some .allOf) (onlySeven true) = none ∧
    firstGroup.check (some .anyOf) (onlySeven true) = some true ∧
    firstGroup.check (some .noneOf) (onlySeven true) = some false ∧
    witness? .allOf firstGroup.items (onlySeven false) = some 7 := by decide +kernel

example (r : Reading) (v : Nat → Option Bool) :
    (Group.mk 1 [] none).check (some r) v = none := rfl
