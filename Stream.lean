import RoppoLean.Lists

/-! TSV を標準入力から一資料ずつ型検査し、完了後に件数を表示する。 -/

open RoppoLean.Corpus RoppoLean.Theory RoppoLean.Lists

private structure Counts where
  documents : Nat := 0
  lines : Nat := 0
  clauses : Nat := 0
  formulas : Nat := 0
  decided : Nat := 0
  groups : Nat := 0
  linked : Nat := 0
  detached : Nat := 0
  suggestions : Nat := 0

private def Counts.add (c : Counts) (d : Document) : Counts :=
  let xs := entries d
  let decided := !xs.isEmpty && (value xs (fun _ _ => none)).isSome
  let lists := index d
  ⟨c.documents + 1, c.lines + d.lines.size,
    d.lines.foldl (fun n l => n + l.clauses.size) c.clauses, c.formulas + xs.length,
    c.decided + (if decided then 1 else 0), c.groups + lists.groups.length,
    lists.groups.foldl (fun n g => n + g.items.length) c.linked, c.detached + lists.detached.length,
    c.suggestions + (lists.groups.filter (·.suggestion.isSome)).length⟩

private def display (d : Document) : IO Unit := do
  IO.println s!"{d.lawId}  {d.file}  {d.oid}  {repr d.kind}"
  let mut n := 0
  for l in d.lines do
    n := n + 1
    IO.println s!"L{n} parent={l.parent} {repr l.role}  {l.raw}"
    for c in l.clauses do
      IO.println s!"  [{c.start},{c.stop}) flags={c.flags}"
      match c.rule? with
      | some r => IO.println (repr r)
      | none => IO.println s!"  opaque  {repr c}"

  for e in entries d do
    IO.println s!"L{e.place.line} [{e.place.start},{e.place.stop}) {repr e.body.formula}"

  let lists := index d
  for g in lists.groups do
    IO.println s!"parent={g.parent} items={g.items} suggestion={repr g.suggestion}"
  if !lists.detached.isEmpty then IO.println s!"detached={lists.detached}"

private def inspectInput (single : Bool) : IO Unit := do
  let input ← IO.getStdin
  let mut reader : Reader := {}
  let mut counts : Counts := {}
  let mut n := 0
  -- UTF-8 を検証する前に LF で区切る。文字や一行がチャンクをまたいでもよい。
  let mut carry := ByteArray.empty
  repeat
    let chunk ← input.read 65536
    if chunk.isEmpty then break
    let mut first := 0
    while first < chunk.size do
      let some last := chunk.findIdx? (· == 10) first
        | carry := chunk.copySlice first carry carry.size (chunk.size - first) false
          break
      let bytes := chunk.copySlice first carry carry.size (last - first) false
      carry := ByteArray.empty
      first := last + 1
      n := n + 1
      let some row := String.fromUTF8? bytes | throw (IO.userError s!"TSV {n}: 不正な UTF-8")
      match reader.feed row with
      | .error err => throw (IO.userError s!"TSV {n}: {err}")
      | .ok (next, done) =>
        reader := next
        if let some doc := done then
          if single then throw (IO.userError "--show は一資料だけ指定してください")
          counts := counts.add doc
  unless carry.isEmpty do throw (IO.userError s!"TSV {n+1}: 最終行に LF がない")
  match reader.finish with
  | .error err => throw (IO.userError s!"EOF ({n}): {err}")
  | .ok doc =>
    if single then display doc
    counts := counts.add doc
  IO.println s!"documents={counts.documents} lines={counts.lines} clauses={counts.clauses} formulas={counts.formulas} decidedWithoutEvidence={counts.decided}"
  IO.println s!"groups={counts.groups} linked={counts.linked} detached={counts.detached} suggestions={counts.suggestions}"

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [] => inspectInput false
    | ["--show"] => inspectInput true
    | _ =>
      IO.eprintln "usage: roppo [--show] < corpus.tsv"
      return (2 : UInt32)
    return (0 : UInt32)
  catch err =>
    IO.eprintln s!"roppo: {err}"
    return (1 : UInt32)
