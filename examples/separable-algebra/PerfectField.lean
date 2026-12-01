import TauCeti.RingTheory.SeparabilityIdempotent
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Unramified.Field

open TensorProduct

namespace HochschildLift

theorem isSeparabilityIdempotent_unramified (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FormallyUnramified R A] [Algebra.EssFiniteType R A] :
    TauCeti.IsSeparabilityIdempotent R A (Algebra.FormallyUnramified.elem R A) where
  mul'_eq_one := Algebra.FormallyUnramified.lmul_elem
  tmul_one_mul_eq_mul_one_tmul a := by
    rw [mul_comm (Algebra.FormallyUnramified.elem R A)]
    exact (Algebra.FormallyUnramified.one_tmul_mul_elem a).symm

theorem exists_separabilityIdempotent_field (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ e, TauCeti.IsSeparabilityIdempotent K L e := by
  let := Algebra.FormallyUnramified.of_isSeparable K L
  exact ⟨_, isSeparabilityIdempotent_unramified K L⟩

end HochschildLift

