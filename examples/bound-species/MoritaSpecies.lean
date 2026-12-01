import BoundSpecies
import TauCeti.RingTheory.Morita.BasicAlgebra

/-!
# A bound tensor presentation of the basic corner

Combining the radical-layer tensor presentation with the project's Morita reduction
gives a basic finite-dimensional algebra and an actual algebra equivalence from
a quotient of its relative tensor algebra. The original algebra is Morita equivalent
to that quotient. The field is allowed to be perfect and nonsplit.
-/
open TauCeti
namespace SpeciesPresentation
universe u v

open scoped ModuleCat.Algebra in
theorem exists_basic_bound_tensor_morita (K : Type v) (A : Type u)
    [Field K] [PerfectField K] [Ring A] [Algebra K A] [FiniteDimensional K A] :
    ∃ (B : Type u) (_ : Ring B) (_ : Algebra K B) (_ : FiniteDimensional K B),
      TauCeti.IsBasic B ∧
      ∃ (s : (B ⧸ Ring.jacobson B) →ₐ[K] B)
        (R : Ideal (SpeciesTensor.Algebra K (B ⧸ Ring.jacobson B) (FirstIdealLayer s (Ring.jacobson B))))
        (_ : R.IsTwoSided),
        (Ideal.Quotient.mkₐ K (Ring.jacobson B)).comp s = AlgHom.id K _ ∧
        R ≤ (SpeciesTensor.arrowIdeal K (B ⧸ Ring.jacobson B) (FirstIdealLayer s (Ring.jacobson B)))^2 ∧
        (∀ n : ℕ, (Ring.jacobson B)^n = ⊥ →
          (SpeciesTensor.arrowIdeal K (B ⧸ Ring.jacobson B) (FirstIdealLayer s (Ring.jacobson B)))^n ≤ R) ∧
        Nonempty ((_ ⧸ R) ≃ₐ[K] B) ∧ IsMoritaEquivalent K A (_ ⧸ R) := by
  have := IsSemiperfectRing.of_finite K A
  obtain ⟨e,he,hfull,hB⟩ := IsSemiperfectRing.exists_isIdempotentElem_full_isBasic_corner A
  obtain ⟨s,F,hs,hF,_,hupper,hlower⟩ := bound_tensor_of_perfect (K := K) (A := he.Corner)
  let R := RingHom.ker F.toRingHom
  let iso := Ideal.quotientKerAlgEquivOfSurjective hF
  obtain ⟨⟨E⟩⟩ : IsMoritaEquivalent K he.Corner (_ ⧸ R) := .of_algEquiv K iso.symm
  exact ⟨he.Corner,inferInstance,inferInstance,inferInstance,hB,s,R,inferInstance,hs,hupper,hlower,⟨iso⟩,
    ⟨⟨{ eqv := (he.cornerEquivalence hfull).trans E.eqv
        linear := he.cornerFunctor.instLinearComp E.eqv.functor }⟩⟩⟩

#print axioms exists_basic_bound_tensor_morita
end SpeciesPresentation
