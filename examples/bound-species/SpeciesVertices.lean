import TauCeti.RingTheory.Semisimple.BasicAlgebra
import TauCeti.RingTheory.Nilpotent.Reduced
import Mathlib.LinearAlgebra.Matrix.Unique

namespace SpeciesPresentation
universe u v

/-- The vertex division algebras of a finite-dimensional basic algebra, retaining
the original field and finite dimensionality of each block. -/
theorem exists_division_vertices (K : Type v) (B : Type u) [Field K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] (hB : TauCeti.IsBasic B) :
    ∃ (n : ℕ) (D : Fin n → Type u) (_ : ∀ i, DivisionRing (D i))
      (_ : ∀ i, Algebra K (D i)) (_ : ∀ i, FiniteDimensional K (D i)),
      Nonempty ((B ⧸ Ring.jacobson B) ≃ₐ[K] ∀ i, D i) := by
  obtain ⟨hss, hred⟩ := (TauCeti.isBasic_def B).mp hB
  obtain ⟨n,D,d,hD,hKA,hfin,hd,⟨E⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite K (B ⧸ Ring.jacobson B)
  have hsub : ∀ i, Subsingleton (Fin (d i)) := by
    simpa only [TauCeti.isReduced_pi_iff, Matrix.isReduced_iff_subsingleton] using
      isReduced_of_injective E.symm E.symm.injective
  refine ⟨n,D,hD,hKA,hfin,⟨E.trans <| AlgEquiv.piCongrRight fun i ↦ ?_⟩⟩
  have : Unique (Fin (d i)) := uniqueOfSubsingleton ⟨0,(hd i).pos⟩
  rw [show Fin.fintype (d i) = Unique.fintype from Subsingleton.elim _ _]
  rw [show instDecidableEqFin (d i) = (fun a b ↦ decidableEq_of_subsingleton a b) from Subsingleton.elim _ _]
  exact Matrix.uniqueAlgEquiv

#print axioms exists_division_vertices
end SpeciesPresentation
