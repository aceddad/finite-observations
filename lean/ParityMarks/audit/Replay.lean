import Lean
import Lean.Replay

/-! Optional post-build replay. This is a checker, not imported by the proof.
Read the project's local compiled declarations, then send them back to the Lean
kernel on top of an environment containing only upstream imports. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := Name.mkSimple "ParityMarks"
  let mut todo := [root]
  let mut visited : NameSet := {}
  let mut upstream : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut mods := 0
  let mut compiled := 0
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if visited.contains n then continue
    visited := visited.insert n
    if !root.isPrefixOf n then
      upstream := upstream.push { module := n }
      continue
    let (md, _) ← readModuleData (← findOLean n)
    mods := mods + 1
    for dep in md.imports do todo := dep.module :: todo
    for ci in md.constants do
      -- Lean.Environment.replay rechecks kernel declarations, not the
      -- compiler's IR stages. Reject any unexpected non-kernel entry.
      if ci.isUnsafe || ci.isPartial then
        let key := ci.name.toString
        unless key.endsWith "._cstage1" || key.endsWith "._cstage2" ||
            key == "Finset.filter._at.ParityMarks.gap._spec_1" ||
            key == "Finset.sup'._at.ParityMarks.best._spec_1" ||
            key == "Multiset.sum._at.ParityMarks.gap._spec_5" ||
            key == "Finset.sum._at.ParityMarks.gap._spec_4" ||
            key == "Finset.sup._at.ParityMarks.best._spec_2" ||
            key == "Multiset.filter._at.ParityMarks.gap._spec_7" ||
            key == "List.filterTR.loop._at.ParityMarks.gap._spec_3" ||
            key == "Multiset.filter._at.ParityMarks.gap._spec_2" ||
            key == "List.filterTR.loop._at.ParityMarks.gap._spec_8" ||
            key == "Finset.sum._at.ParityMarks.gap._spec_9" ||
            key == "Finset.filter._at.ParityMarks.gap._spec_6" do
          throw <| IO.userError s!"Unexpected compiler entry: {ci.name}"
        compiled := compiled + 1
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Local axiom: {ci.name}"
      decls := decls.insert ci.name ci
  let base ← importModules upstream {} 0
  if base.getModuleIdx? root |>.isSome then
    throw <| IO.userError "Local files were loaded into the base environment"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    if !verified.contains name then
      throw <| IO.userError s!"Missing local declaration after replay: {name}"
  for s in ["toggle", "proper", "alternating_max", "positive_gap_iff"] do
    let name := Name.str root s
    if base.contains name || !verified.contains name then
      throw <| IO.userError s!"Missing or pre-existing declaration: {name}"
  IO.println s!"Kernel replay passed: {mods} modules, {decls.size} local declarations. Excluded {compiled} compiler stages."
