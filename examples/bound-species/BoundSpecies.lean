import TensorPresentation
import PerfectWedderburn

/-!
# Bound tensor presentations over a perfect field

For S = A/J and V = J/J² (realized as the kernel of A/J² → A/J), the relative
tensor algebra T_S(V) presents A with relations of order at least two. Every
power of the arrow ideal whose corresponding radical power is zero lies in the
ideal of relations. The theorem actually works for any nilpotent ideal with
separable quotient.

Berg, *Structure theorems for basic algebras*, Theorem 3.12(b).
-/
open TensorProduct
namespace SpeciesPresentation
universe u v
variable {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]

/-- A separable quotient by a nilpotent ideal yields a surjection from the tensor algebra
of its first ideal layer with admissible kernel. -/
theorem bound_tensor_of_separable (I : Ideal A) [I.IsTwoSided] (hnil : IsNilpotent I)
    {e : (A ⧸ I) ⊗[K] (A ⧸ I)} (he : TauCeti.IsSeparabilityIdempotent K (A ⧸ I) e) :
    ∃ (s : (A ⧸ I) →ₐ[K] A) (F : SpeciesTensor.Algebra K (A ⧸ I) (FirstIdealLayer s I) →ₐ[K] A),
      (Ideal.Quotient.mkₐ K I).comp s = AlgHom.id K (A ⧸ I) ∧ Function.Surjective F ∧
      (∀ a, F (SpeciesTensor.base K _ _ a) = s a) ∧
      RingHom.ker F.toRingHom ≤ (SpeciesTensor.arrowIdeal K (A ⧸ I) (FirstIdealLayer s I))^2 ∧
      ∀ n : ℕ, I^n = ⊥ → (SpeciesTensor.arrowIdeal K (A ⧸ I) (FirstIdealLayer s I))^n ≤
        RingHom.ker F.toRingHom := by
  obtain ⟨s,hs⟩ := HochschildLift.quotient_section K A I hnil he
  obtain ⟨r⟩ := exists_layerLift I s he
  exact ⟨s,r.realization,hs,r.surjective hs hnil,r.realization_base,r.ker_le_arrow_sq hs,
    fun _ hn ↦ r.arrow_pow_le_ker hn⟩

/-- Over a perfect field every finite-dimensional algebra has an admissible tensor algebra
presentation using the actual semisimple radical quotient and its first radical layer. -/
theorem bound_tensor_of_perfect [PerfectField K] [FiniteDimensional K A] :
    let J := Ring.jacobson A
    ∃ (s : (A ⧸ J) →ₐ[K] A) (F : SpeciesTensor.Algebra K (A ⧸ J) (FirstIdealLayer s J) →ₐ[K] A),
      (Ideal.Quotient.mkₐ K J).comp s = AlgHom.id K (A ⧸ J) ∧ Function.Surjective F ∧
      (∀ a, F (SpeciesTensor.base K _ _ a) = s a) ∧
      RingHom.ker F.toRingHom ≤ (SpeciesTensor.arrowIdeal K (A ⧸ J) (FirstIdealLayer s J))^2 ∧
      ∀ n : ℕ, J^n = ⊥ → (SpeciesTensor.arrowIdeal K (A ⧸ J) (FirstIdealLayer s J))^n ≤
        RingHom.ker F.toRingHom := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨e,he⟩ := HochschildLift.separability_of_perfect K (A ⧸ Ring.jacobson A)
  exact bound_tensor_of_separable _ (IsArtinianRing.isNilpotent_jacobson A) he

#print axioms bound_tensor_of_separable
#print axioms bound_tensor_of_perfect
end SpeciesPresentation
