import Counterexample
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The inseparable example has no section of its Jacobson quotient -/

namespace InseparableExample

/-- The displayed field quotient has exactly the Jacobson radical as its kernel. -/
theorem concrete_kernel_eq_jacobson :
    RingHom.ker (quotient param).toRingHom = Ring.jacobson (thick param) := by
  apply le_antisymm
  · intro x hx
    rw [← Ideal.jacobson_bot]
    apply Ideal.radical_le_jacobson
    exact ⟨2, by simpa [pow_two] using kernel_mul hx hx⟩
  · have : (RingHom.ker (quotient param).toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective (quotient param).toRingHom (quotient_surjective param)
    exact Ring.jacobson_le_of_isMaximal _

/-- Even the canonical projection onto the Jacobson quotient fails to split over the base. -/
theorem concrete_jacobson_no_section :
    ¬ ∃ s : ((thick param) ⧸ Ring.jacobson (thick param)) →ₐ[Base] thick param,
      Function.RightInverse s (Ideal.Quotient.mkₐ Base (Ring.jacobson (thick param))) := by
  rintro ⟨s,hs⟩
  let e := (Ideal.quotientEquivAlgOfEq Base concrete_kernel_eq_jacobson.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (quotient_surjective param))
  apply concrete_nonsplit
  refine ⟨s.comp e.symm.toAlgHom, fun y => ?_⟩
  change quotient param (s (e.symm y)) = y
  calc
    _ = e (Ideal.Quotient.mkₐ Base _ (s (e.symm y))) := rfl
    _ = y := by rw [hs, e.apply_symm_apply]

#print axioms concrete_kernel_eq_jacobson
#print axioms concrete_jacobson_no_section

end InseparableExample
