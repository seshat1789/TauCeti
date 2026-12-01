import PerfectSimple
import SeparableRadicalSection

namespace HochschildLift

example (K D : Type*) [Field K] [CharZero K] [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] : ∃ e, TauCeti.IsSeparabilityIdempotent K D e :=
  exists_separabilityIdempotent_simple_of_perfect K D

example (K A : Type*) [Field K] [PerfectField K] [Ring A] [Algebra K A]
    [IsSimpleRing A] [FiniteDimensional K A] (B C : Type*) [Ring B] [Ring C] [Algebra K B]
    [Algebra K C] (q : B →ₐ[K] C) (hq : Function.Surjective q)
    (hi : (RingHom.ker q.toRingHom)^2 = ⊥) (σ : A →ₐ[K] C) :
    ∃ s : A →ₐ[K] B, q.comp s = σ := by
  obtain ⟨e,he⟩ := exists_separabilityIdempotent_simple_of_perfect K A
  exact squareZero_lift_ker_sq e he.mul'_eq_one he.tmul_one_mul_eq_mul_one_tmul q hq hi σ

#print axioms exists_separabilityIdempotent_field
#print axioms exists_separabilityIdempotent_of_envelope
#print axioms exists_separabilityIdempotent_centralSimple
#print axioms exists_separabilityIdempotent_simple_of_perfect

end HochschildLift
