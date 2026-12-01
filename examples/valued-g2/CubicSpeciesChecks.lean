import SpeciesBaseReflection
import CubicSpeciesClassification
import SpeciesExtensionReflection
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Finite-field examples and axiom checks for cubic field species

AI-assisted contribution to the valued-species question in TauCetiReviewSite issue 1261.
-/

section

open Module SpeciesReflection

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- At the full identity arrow the reflected base vertex vanishes. -/
example : finrank K (LinearMap.ker (LinearMap.id : L →ₗ[K] L)) = 0 := by
  rw [LinearMap.ker_id]
  exact finrank_bot K L

/-- A cubic example family: any surjective functional from the extension field
reflects to a two-dimensional base-field subspace of its one-dimensional extension space. -/
example (hdeg : finrank K L = 3) (g : L →ₗ[K] K) (hg : Function.Surjective g) :
    finrank K (LinearMap.ker g) = 2 := by
  have h := kernelArrow_dimension K L g hg
  rw [hdeg, Module.finrank_self, Module.finrank_self] at h
  omega

#print axioms SpeciesReflection.reflectionHomEquiv
#print axioms SpeciesReflection.quotient_kernel_iso
#print axioms SpeciesReflection.kernel_quotient_iso
#print axioms SpeciesReflection.kernel_product_iso
#print axioms SpeciesReflection.kernel_reflection_iso_iff
#print axioms SpeciesReflection.kernel_reflection_indecomp_iff

end

section

open Module TensorProduct QuadraticSpecies ValuedReflection

namespace ValuedReflection.CubicTests

abbrev K := ZMod 2
abbrev L := GaloisField 2 3

private noncomputable def basis : Basis (Fin 3) K L :=
  finBasisOfFinrankEq K L (GaloisField.finrank 2 (by decide))

private noncomputable def phi : L →ₗ[K] K := basis.coord 0

private theorem phi_ne : phi ≠ 0 := by
  intro h
  have hw := LinearMap.congr_fun h (basis 0)
  simp [phi, Basis.coord_apply] at hw

private noncomputable abbrev identityArrow := LinearMap.id (R := K) (M := L)

private theorem identity_spans : Function.Surjective (identityArrow.liftBaseChange L) :=
  fun w ↦ ⟨1 ⊗ₜ[K] w, by simp [identityArrow]⟩

/-- Reflecting the underlying base-linear identity gives the cubic dimension pair (3,2). -/
example : finrank K L = 3 ∧ finrank L (LinearMap.ker (identityArrow.liftBaseChange L)) = 2 := by
  have degree := GaloisField.finrank 2 (n := 3) (by decide)
  have h := extensionSink_finrank identityArrow identity_spans
  simp only [finrank_self] at h
  exact ⟨degree, by change finrank K L = 3 at degree; omega⟩

example : ArrowIsomorphic K L (V := L) (V' := L) (W' := L)
    (extensionSource phi phi_ne (W := ↥(LinearMap.ker (identityArrow.liftBaseChange L)))
      (extensionSink phi identityArrow)) identityArrow :=
  extensionSource_extensionSink_iso phi phi_ne identityArrow identity_spans

/-- The nonzero functional itself has invertible adjoint under the scalar tensor unit. -/
private theorem adjoint_phi : adjoint phi phi_ne phi = (AlgebraTensorModule.rid K L L).symm.toLinearMap := by
  apply (frobeniusEquiv (U := L) (V := K) phi phi_ne).injective
  rw [show frobeniusEquiv (U := L) (V := K) phi phi_ne (adjoint phi phi_ne phi) = phi from
    (frobeniusEquiv (U := L) (V := K) phi phi_ne).apply_symm_apply phi]
  ext x
  simp [AlgebraTensorModule.rid_symm_apply]

private theorem phi_injective_adjoint : Function.Injective (adjoint phi phi_ne phi) := by
  rw [adjoint_phi]
  exact (AlgebraTensorModule.rid K L L).symm.injective

example : finrank L ((L ⊗[K] K) ⧸ LinearMap.range (adjoint phi phi_ne phi)) = 0 := by
  have h := extensionSource_finrank phi phi_ne phi phi_injective_adjoint
  simp only [finrank_self] at h
  omega

example : ReverseArrowIsomorphic K L (V := K) (V' := K) (W' := L)
    (W := ↥(LinearMap.ker ((extensionSource phi phi_ne phi).liftBaseChange L)))
    (extensionSink phi (extensionSource phi phi_ne phi)) phi :=
  extensionSink_extensionSource_iso phi phi_ne phi phi_injective_adjoint

#print axioms ValuedReflection.frobeniusEquiv
#print axioms ValuedReflection.extensionSource_extensionSink_iso
#print axioms ValuedReflection.extensionSink_extensionSource_iso

#print axioms ValuedReflection.reverseIndecomp_adjoint_injective
#print axioms ValuedReflection.extensionSource_prod_iso
#print axioms CubicSpecies.extensionReflection

end ValuedReflection.CubicTests

end

section

namespace CubicSpecies.Checks

abbrev K := ZMod 2
abbrev L := GaloisField 2 3

private theorem cubic : Module.finrank K L = 3 := GaloisField.finrank 2 (by decide)

example : ∀ o, Nat.card (IndecomposableClasses K L o) = 6 := card_classes K L cubic

/-- The non-simple root of largest height exists in both orientations. -/
example (o : Bool) : ExistsAt K L o 3 2 :=
  (classify K L cubic o 3 2).1.mpr (by simp [PositiveRoot])

/-- This pair is not a root, although both vertices are nonzero and the target has dimension two. -/
example (o : Bool) : ¬ ExistsAt K L o 2 2 := by
  rw [(classify K L cubic o 2 2).1]
  simp [PositiveRoot]

/-- Independent retrieval of the isomorphism class labelled by the root (2,1). -/
example (o : Bool) :
    classDimensions ((classEquivFinSix K L cubic o).symm 3) = (2,1) := by
  let E := classEquivRoots K L cubic o
  have h := E.apply_symm_apply (sixRoots 3)
  exact congrArg Subtype.val h

/-- The typed forward and reverse classes really do classify commuting squares. -/
example (X Y : IndecRep K L false) (ha : X.a = Y.a) (hb : X.b = Y.b) :
    QuadraticSpecies.ArrowIsomorphic K L X.arrow Y.arrow :=
  (classify K L cubic false Y.a Y.b).2 X Y ha hb rfl rfl

example (X Y : IndecRep K L true) (ha : X.a = Y.a) (hb : X.b = Y.b) :
    QuadraticSpecies.ReverseArrowIsomorphic K L X.arrow Y.arrow :=
  (classify K L cubic true Y.a Y.b).2 X Y ha hb rfl rfl

#print axioms CubicSpecies.classify
#print axioms CubicSpecies.classEquivRoots_dimensions
#print axioms CubicSpecies.classEquivFinSix
#print axioms CubicSpecies.card_classes

end CubicSpecies.Checks

end
