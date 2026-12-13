import Lean.Replay

open Lean

/-- Recheck the declarations from the OWF modules in an environment with
    just the standard library imported. Lean checks generated constructors
    and recursors during replay of their respective inductive types. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Std}] {}
  let full ← importModules #[{module := `OWF}] {}
  let decls := full.constants.fold (fun acc n info =>
    match full.getModuleIdxFor? n with
    | some i => if (`OWF).isPrefixOf full.header.moduleNames[i.toNat]! then
        acc.insert n info else acc
    | none => acc) (∅ : Std.HashMap Name ConstantInfo)
  if decls.isEmpty then throw <| IO.userError "Missing OWF library"
  let mut theoremCount := 0
  let mut count := 0
  for (n,info) in decls.toList do
    if info.isUnsafe || info.isPartial then continue
    if let .axiomInfo _ := info then throw <| IO.userError s!"Project axiom {n}"
    if base.contains n then throw <| IO.userError s!"Unexpected base declaration {n}"
    if info.isTheorem then theoremCount := theoremCount+1
    count := count+1
  -- A single elaboration environment identifies private names from
  -- different modules by their unqualified spelling. Preserve the checked
  -- kernel environment and reset the elaborator's cache between modules.
  let mut checked := base
  for mod in full.header.moduleNames do
    if !(`OWF).isPrefixOf mod then continue
    let batch := decls.filter fun n _ =>
      match full.getModuleIdxFor? n with
      | some i => full.header.moduleNames[i.toNat]! == mod
      | none => false
    checked ← (Environment.ofKernelEnv checked.toKernelEnv).replay batch
  for (n,info) in decls.toList do
    if info.isUnsafe || info.isPartial then continue
    if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing after replay {n}"
  IO.println s!"Kernel replay over Std succeeded for {count} declarations, including {theoremCount} theorem declarations."
  IO.println s!"Skipped {decls.size-count} unsafe or partial declarations."
