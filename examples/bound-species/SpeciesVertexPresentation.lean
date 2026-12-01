import MoritaSpecies
import SpeciesVertices
import SpeciesVerticesActions
import CanonicalLayer

namespace SpeciesPresentation
universe u v
open MulOpposite
variable {K S P B : Type*} [Field K] [Ring S] [Ring P] [Ring B] [Algebra K S] [Algebra K P]
  [Algebra K B] (s : S →ₐ[K] B) (I : Ideal B) [I.IsTwoSided] (E : S ≃ₐ[K] P)

private abbrev coeff := s.comp E.symm.toAlgHom
private abbrev V := FirstIdealLayer s I
private abbrev W := FirstIdealLayer (coeff s E) I

private def retype : V s I ≃ₗ[K] W s I E := LinearEquiv.refl K _

private def toProduct : SpeciesTensor.Algebra K S (V s I) →ₐ[K]
    SpeciesTensor.Algebra K P (W s I E) :=
  SpeciesTensor.lift ((SpeciesTensor.base K P (W s I E)).comp E.toAlgHom)
    ((SpeciesTensor.arrow K P (W s I E)).comp (retype s I E).toLinearMap)
    (fun a x ↦ by
      change SpeciesTensor.arrow K P (W s I E) ((retype s I E) (a • x)) = SpeciesTensor.base K P (W s I E) (E a) * SpeciesTensor.arrow K P (W s I E) ((retype s I E) x)
      rw [← SpeciesTensor.arrow_left]
      apply congrArg
      apply IdealModule.incl_injective (squareCoeff (coeff s E) I) _
      change squareCoeff s I a * _ = squareCoeff s I (E.symm (E a)) * _
      rw [E.symm_apply_apply]
      rfl)
    (fun a x ↦ by
      change SpeciesTensor.arrow K P (W s I E) ((retype s I E) (op a • x)) = SpeciesTensor.arrow K P (W s I E) ((retype s I E) x) * SpeciesTensor.base K P (W s I E) (E a)
      rw [← SpeciesTensor.arrow_right]
      apply congrArg
      apply IdealModule.incl_injective (squareCoeff (coeff s E) I) _
      change _ * squareCoeff s I a = _ * squareCoeff s I (E.symm (E a))
      rw [E.symm_apply_apply]
      rfl)

private def fromProduct : SpeciesTensor.Algebra K P (W s I E) →ₐ[K]
    SpeciesTensor.Algebra K S (V s I) :=
  SpeciesTensor.lift ((SpeciesTensor.base K S (V s I)).comp E.symm.toAlgHom)
    ((SpeciesTensor.arrow K S (V s I)).comp (retype s I E).symm.toLinearMap)
    (fun a x ↦ SpeciesTensor.arrow_left K S (V s I) (E.symm a) x)
    (fun a x ↦ SpeciesTensor.arrow_right K S (V s I) (E.symm a) x)

@[simp] private theorem toProduct_base (a : S) : toProduct s I E (SpeciesTensor.base K S _ a) =
    SpeciesTensor.base K P _ (E a) := SpeciesTensor.lift_base ..
@[simp] private theorem fromProduct_base (a : P) : fromProduct s I E (SpeciesTensor.base K P _ a) =
    SpeciesTensor.base K S _ (E.symm a) := SpeciesTensor.lift_base ..
@[simp] private theorem toProduct_arrow (x : V s I) : toProduct s I E (SpeciesTensor.arrow K S _ x) =
    SpeciesTensor.arrow K P _ (retype s I E x) := SpeciesTensor.lift_arrow ..
@[simp] private theorem fromProduct_arrow (x : W s I E) : fromProduct s I E (SpeciesTensor.arrow K P _ x) =
    SpeciesTensor.arrow K S _ ((retype s I E).symm x) := SpeciesTensor.lift_arrow ..

/-- Transport the tensor algebra to the new coefficient algebra, retaining the actual quotient layer. -/
def layerTensorCongr : SpeciesTensor.Algebra K S (V s I) ≃ₐ[K] SpeciesTensor.Algebra K P (W s I E) :=
  AlgEquiv.ofAlgHom (toProduct s I E) (fromProduct s I E)
    (by apply SpeciesTensor.hom_ext <;> intro a <;> simp [AlgHom.comp_apply])
    (by apply SpeciesTensor.hom_ext <;> intro a <;> simp [AlgHom.comp_apply])

end SpeciesPresentation
namespace SpeciesPresentation

open MulOpposite
universe w z

private theorem powers_to_comap {R T : Type*} [Ring R] [Ring T] (f : R →+* T)
    (I : Ideal R) (J : Ideal T) (h : I ≤ J.comap f) (n : ℕ) :
    I^n ≤ (J^n).comap f := by
  induction n with
  | zero => simp [Submodule.pow_zero,Ideal.one_eq_top]
  | succ n ih =>
    rw [Submodule.pow_succ I,Ideal.mul_le]
    intro a ha b hb
    change f (a*b) ∈ J^(n+1)
    rw [map_mul,Submodule.pow_succ]
    exact Ideal.mul_mem_mul (ih ha) (h hb)

section Change
variable {K S P B : Type*} [Field K] [Ring S] [Ring P] [Ring B] [Algebra K S] [Algebra K P]
  [Algebra K B] (s : S →ₐ[K] B) (I : Ideal B) [I.IsTwoSided] (E : S ≃ₐ[K] P)

private theorem arrow_pow_to (n : ℕ) :
    (SpeciesTensor.arrowIdeal K S (V s I))^n ≤
      ((SpeciesTensor.arrowIdeal K P (W s I E))^n).comap (toProduct s I E).toRingHom := by
  apply powers_to_comap
  apply (SpeciesTensor.arrowIdeal_le_iff ..).2
  intro x
  change toProduct s I E (SpeciesTensor.arrow K S _ x) ∈ SpeciesTensor.arrowIdeal K P (W s I E)
  rw [toProduct_arrow]
  exact SpeciesTensor.arrow_mem ..

private theorem arrow_pow_from (n : ℕ) :
    (SpeciesTensor.arrowIdeal K P (W s I E))^n ≤
      ((SpeciesTensor.arrowIdeal K S (V s I))^n).comap (fromProduct s I E).toRingHom := by
  apply powers_to_comap
  apply (SpeciesTensor.arrowIdeal_le_iff ..).2
  intro x
  change fromProduct s I E (SpeciesTensor.arrow K P _ x) ∈ SpeciesTensor.arrowIdeal K S (V s I)
  rw [fromProduct_arrow]
  exact SpeciesTensor.arrow_mem ..

end Change

variable {K : Type z} {B : Type w} [Field K] [Ring B] [Algebra K B]

/-- A bound presentation over the product of the vertex division rings. On coefficients
and arrows the realization agrees with the specified identifications modulo J and J².
The corner equivalence decomposes the literal subquotient J/J² into all ordered corners. -/
structure DivisionVertexPresentation (n : ℕ) (D : Fin n → Type w)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)] where
  residue : (B ⧸ Ring.jacobson B) ≃ₐ[K] ∀ i, D i
  coefficient : (∀ i, D i) →ₐ[K] B
  coefficient_spec : (Ideal.Quotient.mkₐ K (Ring.jacobson B)).comp coefficient = residue.symm.toAlgHom
  realization : SpeciesTensor.Algebra K (∀ i, D i) (FirstIdealLayer coefficient (Ring.jacobson B)) →ₐ[K] B
  onto : Function.Surjective realization
  on_base : ∀ a, realization (SpeciesTensor.base K _ _ a) = coefficient a
  on_arrows : ∀ x, Ideal.Quotient.mk ((Ring.jacobson B)^2) (realization (SpeciesTensor.arrow K _ _ x)) =
    layerIncl coefficient (Ring.jacobson B) x
  relations_le_square : RingHom.ker realization.toRingHom ≤
    (SpeciesTensor.arrowIdeal K (∀ i, D i) (FirstIdealLayer coefficient (Ring.jacobson B)))^2
  powers_le_relations : ∀ n : ℕ, (Ring.jacobson B)^n = ⊥ →
    (SpeciesTensor.arrowIdeal K (∀ i, D i) (FirstIdealLayer coefficient (Ring.jacobson B)))^n ≤
      RingHom.ker realization.toRingHom

/-- The arrow space of a division-vertex presentation is the sum of its corner bimodules. -/
noncomputable def DivisionVertexPresentation.corners {n : ℕ} {D : Fin n → Type w}
    [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)] (p : DivisionVertexPresentation (K := K) (B := B) n D) :
    (((Ring.jacobson B).restrictScalars K) ⧸ squareInIdeal (K := K) (Ring.jacobson B)) ≃ₗ[K]
      ∀ pair, vertexCorner (K := K) D (FirstIdealLayer p.coefficient (Ring.jacobson B)) pair :=
  (canonicalLayerEquiv p.coefficient (Ring.jacobson B)).trans (vertexCornerEquiv D _)

/-- Finite-dimensional basic algebras over a perfect field have a bound presentation
with the literal product of vertex division algebras as their coefficient ring. -/
theorem exists_division_vertex_presentation [PerfectField K] [FiniteDimensional K B] (hB : TauCeti.IsBasic B) :
    ∃ (n : ℕ) (D : Fin n → Type w) (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra K (D i))
      (_ : ∀ i, FiniteDimensional K (D i)), Nonempty (DivisionVertexPresentation (K := K) (B := B) n D) := by
  let J := Ring.jacobson B
  have : IsArtinianRing B := IsArtinianRing.of_finite K B
  obtain ⟨e,he⟩ := HochschildLift.separability_of_perfect K (B ⧸ J)
  have hn := IsArtinianRing.isNilpotent_jacobson B
  obtain ⟨s,hs⟩ := HochschildLift.quotient_section K B J hn he
  obtain ⟨r⟩ := exists_layerLift J s he
  obtain ⟨n,D,hd,ha,hfin,⟨E⟩⟩ := exists_division_vertices K B hB
  let L := layerTensorCongr s J E
  let F := r.realization.comp L.symm.toAlgHom
  refine ⟨n,D,hd,ha,hfin,⟨⟨E, coeff s E, ?_, F, (r.surjective hs hn).comp L.symm.surjective,
    ?_, ?_, ?_, ?_⟩⟩⟩
  · ext a
    exact AlgHom.congr_fun hs (E.symm a)
  · intro a
    change r.realization (fromProduct s J E (SpeciesTensor.base K _ _ a)) = _
    rw [fromProduct_base,r.realization_base]
    rfl
  · intro x
    change Ideal.Quotient.mk (J^2) (r.realization (fromProduct s J E (SpeciesTensor.arrow K _ _ x))) = _
    rw [fromProduct_arrow,r.realization_arrow]
    exact congrArg (layerIncl s J) (r.section_rep ((retype s J E).symm x))
  · intro x hx
    have h := r.ker_le_arrow_sq hs (show r.realization (L.symm x) = 0 from hx)
    have h' := arrow_pow_to s J E 2 h
    change L (L.symm x) ∈ (SpeciesTensor.arrowIdeal K (∀ i, D i) (W s J E))^2 at h'
    rwa [L.apply_symm_apply] at h'
  · intro m hm x hx
    exact r.arrow_pow_le_ker hm (arrow_pow_from s J E m hx)

#print axioms exists_division_vertex_presentation
#print axioms DivisionVertexPresentation.corners

end SpeciesPresentation


