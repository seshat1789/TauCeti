import SquareZeroLift
import NilpotentLifting
import TauCeti.RingTheory.SeparabilityIdempotent
import Mathlib.RingTheory.Artinian.Ring

/-!
# Lifting maps from separable algebras

The tensor hypothesis uses the project's separability idempotent. Taking the source to be
the quotient by the Jacobson radical gives the algebra section in Hochschild's theorem.
-/

open TensorProduct
universe u v w

namespace TauCeti.IsSeparabilityIdempotent

variable {K : Type v} [Field K] {S : Type w} [Ring S] [Algebra K S]
variable {e : S ⊗[K] S} (he : TauCeti.IsSeparabilityIdempotent K S e)
include he

/-- Every map from a separable algebra lifts across square-zero algebra surjections. -/
theorem squareZeroLifting : HochschildLift.SquareZeroLifting.{u} K S := by
  intro A B _ _ _ _ q hq hker f
  exact HochschildLift.squareZero_lift_ker_sq e he.mul'_eq_one
    he.tmul_one_mul_eq_mul_one_tmul q hq hker f

/-- Lifting along an arbitrary surjection with nilpotent kernel, over a field. -/
theorem lift_of_nilpotent {A B : Type u} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (q : A →ₐ[K] B) (hq : Function.Surjective q) (hker : IsNilpotent (RingHom.ker q.toRingHom))
    (f : S →ₐ[K] B) : ∃ g : S →ₐ[K] A, q.comp g = f :=
  HochschildLift.lift_of_nilpotent_kernel he.squareZeroLifting q hq hker f

end TauCeti.IsSeparabilityIdempotent

namespace HochschildLift

variable (K : Type v) [Field K] (A : Type u) [Ring A] [Algebra K A]

/-- If the quotient by a nilpotent two-sided ideal is separable, the quotient map admits a
unital algebra section. -/
theorem quotient_section (I : Ideal A) [I.IsTwoSided] (hnil : IsNilpotent I)
    {e : (A ⧸ I) ⊗[K] (A ⧸ I)} (he : TauCeti.IsSeparabilityIdempotent K (A ⧸ I) e) :
    ∃ s : (A ⧸ I) →ₐ[K] A, (Ideal.Quotient.mkₐ K I).comp s = AlgHom.id K (A ⧸ I) := by
  apply he.lift_of_nilpotent _ Ideal.Quotient.mk_surjective _ (AlgHom.id K (A ⧸ I))
  have h : RingHom.ker (Ideal.Quotient.mkₐ K I).toRingHom = I := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  rwa [h]

/-- The Wedderburn–Malcev existence theorem for a left Artinian algebra over a field with
separable radical quotient. -/
theorem radical_quotient_section [IsArtinianRing A]
    {e : (A ⧸ Ring.jacobson A) ⊗[K] (A ⧸ Ring.jacobson A)}
    (he : TauCeti.IsSeparabilityIdempotent K (A ⧸ Ring.jacobson A) e) :
    ∃ s : (A ⧸ Ring.jacobson A) →ₐ[K] A,
      (Ideal.Quotient.mkₐ K (Ring.jacobson A)).comp s = AlgHom.id K _ :=
  quotient_section K A _ (IsArtinianRing.isNilpotent_jacobson A) he

/-- In particular, maps from any nonempty finite full matrix algebra lift through nilpotent
surjections, without a characteristic assumption on the matrix size. -/
example {ι : Type w} [Fintype ι] [DecidableEq ι] (i : ι) {B : Type u} [Ring B] [Algebra K B]
    (q : A →ₐ[K] B) (hq : Function.Surjective q) (hker : IsNilpotent (RingHom.ker q.toRingHom))
    (f : Matrix ι ι K →ₐ[K] B) : ∃ g : Matrix ι ι K →ₐ[K] A, q.comp g = f :=
  (TauCeti.isSeparabilityIdempotent_matrix_sum_single K i).lift_of_nilpotent q hq hker f

#print axioms TauCeti.IsSeparabilityIdempotent.squareZeroLifting
#print axioms TauCeti.IsSeparabilityIdempotent.lift_of_nilpotent
#print axioms quotient_section
#print axioms radical_quotient_section

end HochschildLift
