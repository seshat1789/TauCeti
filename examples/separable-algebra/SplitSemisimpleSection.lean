import SplitSemisimple
import SeparableRadicalSection
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

open TensorProduct
namespace HochschildLift

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]

/-- A chosen split Wedderburn presentation supplies a separability element in every characteristic. -/
theorem separability_of_split_presentation (P : TauCeti.SplitWedderburnAlgebraPresentation K A) :
    ∃ e, TauCeti.IsSeparabilityIdempotent K A e := by
  obtain ⟨e, he⟩ := separability_matrix_product K (fun i ↦ Fin (P.degree i))
  exact ⟨_, separability_transport P.equiv.symm he⟩

/-- Finite-dimensional semisimple algebras over algebraically closed fields are separable. -/
theorem separability_of_algClosed [IsAlgClosed K] [IsSemisimpleRing A] [FiniteDimensional K A] :
    ∃ e, TauCeti.IsSeparabilityIdempotent K A e :=
  separability_of_split_presentation K A (IsSemisimpleRing.splitWedderburnAlgebraPresentation K A)

/-- A finite-dimensional algebra over an algebraically closed field has a unital algebra
section of its quotient by the Jacobson radical. -/
theorem radical_section_of_algClosed [IsAlgClosed K] [FiniteDimensional K A] :
    ∃ s : (A ⧸ Ring.jacobson A) →ₐ[K] A,
      (Ideal.Quotient.mkₐ K (Ring.jacobson A)).comp s = AlgHom.id K _ := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨e, he⟩ := separability_of_algClosed K (A ⧸ Ring.jacobson A)
  exact radical_quotient_section K A he

#print axioms separability_transport
#print axioms separability_pi
#print axioms separability_matrix_product
#print axioms radical_section_of_algClosed

end HochschildLift
