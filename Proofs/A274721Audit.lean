import Proofs.A274721
import Lean

/-!
# Kernel Statement-Match & Axiom Audit for `OMA.solution_oeis_a274721`

Verifies mechanically in Lean's kernel that:
1. `OMA.solution_oeis_a274721` has a type definitionally equal (`isDefEq`) to the
   unmodified upstream statement `OMA.S_oeis_a274721.main`.
2. Its full dependency closure uses only `[propext, Classical.choice, Quot.sound]`
   (no `sorryAx`, no custom axioms, no `Lean.ofReduceBool` / `Lean.trustCompiler`).
-/

open Lean Meta in
run_cmd do
  let env ← getEnv
  let some solInfo := env.find? ``OMA.solution_oeis_a274721
    | throwError "Missing OMA.solution_oeis_a274721"
  let some tgtInfo := env.find? ``OMA.S_oeis_a274721.main
    | throwError "Missing OMA.S_oeis_a274721.main"
  let ok ← Elab.Command.liftTermElabM <| Meta.isDefEq solInfo.type tgtInfo.type
  unless ok do
    throwError "Type mismatch between OMA.solution_oeis_a274721 and OMA.S_oeis_a274721.main"
  let axs ← collectAxioms ``OMA.solution_oeis_a274721
  for ax in axs do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Forbidden axiom {ax} in OMA.solution_oeis_a274721"
  logInfo m!"Statement guard: OK (definitionally equal to OMA.S_oeis_a274721.main)"
  logInfo m!"Axioms: {axs.toList}"

#print axioms OMA.solution_oeis_a274721
