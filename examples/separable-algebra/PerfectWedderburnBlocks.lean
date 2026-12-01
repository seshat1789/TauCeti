import SplitSemisimple
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

namespace HochschildLift
universe u v

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Lift separability from the simple blocks of a finite Wedderburn presentation. -/
theorem separability_of_finite_wedderburn (P : TauCeti.FiniteWedderburnAlgebraPresentation K A)
    (h : ∀ i, ∃ e, TauCeti.IsSeparabilityIdempotent K
      (Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i)) e) :
    ∃ e, TauCeti.IsSeparabilityIdempotent K A e := by
  choose e he using h
  obtain ⟨z, hz⟩ := separability_pi e he
  exact ⟨_, separability_transport P.equiv.symm hz⟩

/-- Each Wedderburn block is simple and finite-dimensional over the original field. -/
theorem separability_of_simple_blocks (K : Type v) (A : Type u) [Field K] [Ring A] [Algebra K A]
    [IsSemisimpleRing A] [FiniteDimensional K A]
    (H : ∀ (D : Type u) [Ring D] [Algebra K D] [IsSimpleRing D] [FiniteDimensional K D],
      ∃ e, TauCeti.IsSeparabilityIdempotent K D e) :
    ∃ e, TauCeti.IsSeparabilityIdempotent K A e := by
  let P := IsSemisimpleRing.finiteWedderburnAlgebraPresentation K A
  apply separability_of_finite_wedderburn P
  intro i
  exact H (Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i))

end HochschildLift
