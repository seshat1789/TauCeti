import AverageBimodule
import Mathlib.Algebra.Module.Projective

open TensorProduct

namespace SpeciesPresentation

variable {K S M N : Type*} [Field K] [Ring S] [Algebra K S]
  [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
  [Module S M] [Module S N] [Module Sᵐᵒᵖ M] [Module Sᵐᵒᵖ N]
  [IsScalarTower K S M] [IsScalarTower K S N] [IsScalarTower K Sᵐᵒᵖ M] [IsScalarTower K Sᵐᵒᵖ N]
  [SMulCommClass S Sᵐᵒᵖ M] [SMulCommClass S Sᵐᵒᵖ N]

/-- Every surjective bimodule map over a separable algebra over a field splits. -/
theorem exists_bimodule_section {e : S ⊗[K] S} (he : TauCeti.IsSeparabilityIdempotent K S e)
    (q : N →ₗ[K] M) (hq : Function.Surjective q)
    (hqL : ∀ (a : S) n, q (a • n) = a • q n)
    (hqR : ∀ (a : Sᵐᵒᵖ) n, q (a • n) = a • q n) :
    ∃ s : M →ₗ[K] N, (∀ m, q (s m) = m) ∧ (∀ (a : S) m, s (a • m) = a • s m) ∧
        ∀ (a : Sᵐᵒᵖ) m, s (a • m) = a • s m := by
  obtain ⟨f,hf⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  exact exists_bimodule_section_of_linear he q hqL hqR f (fun m => LinearMap.congr_fun hf m)

#print axioms exists_bimodule_section

end SpeciesPresentation
