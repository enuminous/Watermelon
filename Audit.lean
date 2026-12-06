import Watermelon
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  for (n, ci) in env.constants.toList do
    if Name.isPrefixOf `Watermelon n then
      if ci.isTheorem then names := names.push n
  if names.isEmpty then throwError "Empty Watermelon theorem inventory"
  for n in names.qsort Name.quickLt do
    let ax ← Lean.collectAxioms n
    for a in ax do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {n}"
    logInfo m!"AUDIT {n} {ax}"
  logInfo m!"PASS: {names.size} project-namespace theorem declarations (including generated lemmas)."
