import GabrielFromLifting
import Lean.Util.FoldConsts

/-!
# Dependency check for the new deduction of the presentation theorem

Check the proof values, including the use of the section and of the existing arrow-layer
and full-corner theorems. This guards against accidentally replacing the deduction by
an application of either of the project's packaged Gabriel theorems.
-/
open Lean

run_cmd
  let env ← getEnv
  let bodyDeps (n : Name) := (env.find? n).bind (·.value? (allowOpaque := true)) |>.map (·.getUsedConstants)
  let needs := [
    (``HochschildLift.gabriel_from_hochschild, ``HochschildLift.split_basic_presentation),
    (``HochschildLift.gabriel_from_hochschild, ``TauCeti.IsSemiperfectRing.exists_isIdempotentElem_full_isBasic_corner),
    (``HochschildLift.split_basic_presentation, ``HochschildLift.radical_quotient_section),
    (``HochschildLift.split_basic_presentation, ``CompleteOrthogonalIdempotents.exists_surjective_pathAlgebra_isAdmissibleIdeal_ker),
    (``HochschildLift.radical_quotient_section, ``HochschildLift.quotient_section),
    (``HochschildLift.quotient_section, ``TauCeti.IsSeparabilityIdempotent.lift_of_nilpotent),
    (``TauCeti.IsSeparabilityIdempotent.lift_of_nilpotent, ``HochschildLift.lift_of_nilpotent_kernel),
    (``TauCeti.IsSeparabilityIdempotent.squareZeroLifting, ``HochschildLift.squareZero_lift_ker_sq)]
  for (n, prerequisite) in needs do
    let some ds := bodyDeps n | throwError "No proof value found for {n}"
    unless ds.contains prerequisite do
      throwError "Expected {n} to use {prerequisite}"
    for package in [``TauCeti.exists_quiver_admissibleIdeal_morita,
      ``TauCeti.IsBasic.exists_surjective_pathAlgebra_isAdmissibleIdeal_ker] do
      if ds.contains package then throwError "Unexpected packaged theorem {package} in {n}"
