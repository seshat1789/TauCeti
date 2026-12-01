import PerfectSimple
import PerfectWedderburnBlocks
import Complement

namespace HochschildLift

variable (K A : Type*) [Field K] [PerfectField K] [Ring A] [Algebra K A]
  [FiniteDimensional K A]

/-- Every finite-dimensional semisimple algebra over a perfect field admits a
separability element. The simple factors may have noncommutative division coefficients. -/
theorem separability_of_perfect [IsSemisimpleRing A] :
    ∃ e, TauCeti.IsSeparabilityIdempotent K A e := by
  apply separability_of_simple_blocks K A
  intro D _ _ _ _
  exact exists_separabilityIdempotent_simple_of_perfect K D

/-- The radical projection of a finite-dimensional algebra over a perfect field splits. -/
theorem radical_section_of_perfect :
    ∃ s : (A ⧸ Ring.jacobson A) →ₐ[K] A,
      (Ideal.Quotient.mkₐ K (Ring.jacobson A)).comp s = AlgHom.id K _ := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨_, he⟩ := separability_of_perfect K (A ⧸ Ring.jacobson A)
  exact radical_quotient_section K A he

/-- A Wedderburn complement for a finite-dimensional algebra over any perfect field. -/
theorem radical_complement_of_perfect :
    ∃ (T : Subalgebra K A) (E : (A ⧸ Ring.jacobson A) ≃ₐ[K] T),
      (∀ x, Ideal.Quotient.mkₐ K (Ring.jacobson A) (E x : A) = x) ∧
      IsCompl T.toSubmodule ((Ring.jacobson A).restrictScalars K) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨_, he⟩ := separability_of_perfect K (A ⧸ Ring.jacobson A)
  exact exists_radical_complement he

#print axioms separability_of_perfect
#print axioms radical_section_of_perfect
#print axioms radical_complement_of_perfect

end HochschildLift
