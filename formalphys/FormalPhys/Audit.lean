import FormalPhys

/-! Axiom audit: every theorem declared in a `FormalPhys.*` module must depend
only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). -/

open Lean Elab Command in
elab "#audit_formalphys" : command => do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`FormalPhys).isPrefixOf mod do continue
    unless info matches .thmInfo _ do continue
    if c.isInternal then continue
    n := n + 1
    let axs ← liftCoreM (Lean.collectAxioms c)
    let extra := axs.filter (fun a => !std.contains a)
    unless extra.isEmpty do bad := bad.push (c, extra)
  logInfo m!"audited {n} FormalPhys theorems; non-standard axioms: {bad.size}"
  for (c, a) in bad do logError m!"{c} uses {a}"

#audit_formalphys
