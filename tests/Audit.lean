import RoppoLean
import Lean

/-!
# 定理の公理依存を監査する

ルートモジュールから読み込まれた RoppoLean 名前空間の定理を対象に、証明と型の
推移的な依存先を検査する。非公開の定理と Lean が生成した補助定理も検査対象。
集計時にだけ、ソース位置のない補助定理と構造体の射影を除く。
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Quot.sound, ``Classical.choice]
  let mut checked := 0
  let mut rules := 0
  let mut snapshot := 0
  let mut calendar := 0
  let mut bounds := 0
  let mut other := 0
  for (decl, _) in env.constants do
    let name := privateToUserName decl
    unless (`RoppoLean).isPrefixOf name do continue
    let kind := getOriginalConstKind? env decl
    if kind == some .axiom then
      throwError "独自の公理を検出しました {decl}"
    unless kind == some .thm do continue
    let forbidden := (← collectAxioms decl).filter (!allowed.contains ·)
    unless forbidden.isEmpty do
      throwError "{decl} が許可されていない公理に依存しています {forbidden}"
    checked := checked + 1
    if env.isProjectionFn decl || (← findDeclarationRanges? decl).isNone then continue
    let mod := (← findModuleOf? decl).getD .anonymous
    if (`RoppoLean.Rules).isPrefixOf mod then
      rules := rules + 1
    else if (`RoppoLean.Snapshot).isPrefixOf name then
      snapshot := snapshot + 1
    else if (`RoppoLean.Calendar).isPrefixOf name then
      calendar := calendar + 1
    else if (`RoppoLean.Bounds).isPrefixOf name then
      bounds := bounds + 1
    else
      other := other + 1
  let named := rules + snapshot + calendar + bounds + other
  unless rules == 243 && snapshot == 8999 && calendar == 146 && bounds == 1044 do
    throwError "定理の欠落を検出しました。条文 {rules}、施行日 {snapshot}、暦 {calendar}、比較 {bounds}"
  logInfo m!"公理監査を通過した定理は補助定理を含めて {checked} 件です。"
  logInfo m!"名前付き定理 {named} 件（Rules {rules}、Snapshot {snapshot}、Calendar {calendar}、Bounds {bounds}、その他 {other}）"
