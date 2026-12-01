import PerfectCentralSimple
import PerfectField
import SeparableTower
import TauCeti.Algebra.Subalgebra.Center
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.FieldTheory.Perfect

namespace HochschildLift

/-- The center of a finite-dimensional simple algebra over a perfect field is a finite
separable field extension. Combining its separability tensor with that of the algebra
over its center yields a tensor over the original field. -/
theorem exists_separabilityIdempotent_simple_of_perfect (K A : Type*) [Field K]
    [PerfectField K] [Ring A] [Algebra K A] [IsSimpleRing A] [FiniteDimensional K A] :
    ∃ e, TauCeti.IsSeparabilityIdempotent K A e := by
  let : Field (Subalgebra.center K A) := { (inferInstance : CommRing (Subalgebra.center K A)), (IsSimpleRing.isField_center A).toField with }
  have : FiniteDimensional (Subalgebra.center K A) A := Subalgebra.finite_centerAlgebra_of_finite
  have : Algebra.IsSeparable K (Subalgebra.center K A) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨e,he⟩ := exists_separabilityIdempotent_field K (Subalgebra.center K A)
  obtain ⟨z,hz⟩ := exists_separabilityIdempotent_centralSimple (Subalgebra.center K A) A
  exact ⟨_,separability_tower he hz⟩

#print axioms exists_separabilityIdempotent_simple_of_perfect
end HochschildLift

