import Lean.Replay

/-!
Kernel replay of exactly one module, as `leanchecker` does for each module it checks
(`replayFromImports` in the toolchain's `LeanChecker.lean`): the module's own constants are added
through the kernel to the environment of its imports. `leanchecker M` checks every module whose
name has `M` as a prefix, which in v4.36 crashes as soon as that is more than one module; this
script is used for the modules that are proper prefixes of other module names.

Run with `lake env lean --run scripts/ReplayModule.lean MODULE`.
-/

open Lean

unsafe def replayModule (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  discard <| env.toKernelEnv.replay newConstants
  IO.println s!"{module}: replayed {newConstants.size} constants"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let [m] := args | throw <| IO.userError "usage: ReplayModule MODULE"
  replayModule m.toName
  return 0
