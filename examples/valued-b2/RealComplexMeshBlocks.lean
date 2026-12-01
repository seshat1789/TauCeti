import QuadraticTriangularModules
import TauCeti.Examples.RepresentationTheory.ArtinAlgebra.RealComplexTriangular
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The real–complex Auslander–Reiten mesh in the four-block classification

The named first column represents the target-only block, and the second column represents the
identity block. The categorical cokernel represents the coordinate block. Its quotient map
takes the imaginary part of the upper coordinate and preserves the lower complex coordinate.

The project example formalizes Auslander, Reiten and Smalø, *Representation Theory of Artin
Algebras*, §VII.2, p. 235, with diagonal positions exchanged (Tau Ceti PR #47549). We use
its public column modules, inclusion, and representative isomorphisms directly.
The block classification is in the sibling file `QuadraticTriangularModules.lean`.
Developed with OpenAI Codex (gpt-6.2-astra).
-/

open scoped ModuleCat.Algebra TauCeti.RealComplexTriangular
open QuadraticTriangular

namespace ColumnComparison

noncomputable section

open TauCeti.RealComplexTriangular (firstColumn secondColumn)
local notation "T" => QuadraticTriangular.Triangular ℝ ℂ
private abbrev firstAt (M : ModuleCat T) := QuadraticTriangular.firstVertex ℝ ℂ M
private abbrev secondAt (M : ModuleCat T) := QuadraticTriangular.secondVertex ℝ ℂ M
private abbrev arrowAt (M : ModuleCat T) := QuadraticTriangular.cornerArrow ℝ ℂ M
local notation "F₁" => firstAt firstColumn
local notation "S₁" => secondAt firstColumn
local notation "F₂" => firstAt secondColumn
local notation "S₂" => secondAt secondColumn
theorem triangular_eq :
    QuadraticTriangular.Triangular ℝ ℂ = TauCeti.RealComplexTriangular.Triangular := rfl

theorem first_full (x : firstColumn) : x ∈ F₁ := by
  change 1 * (x : ℝ) = x
  exact one_mul _

theorem first_zero (x : S₁) : (x : firstColumn) = 0 := by
  have h := x.property
  change 0 * (x.val : ℝ) = x.val at h
  simpa only [zero_mul] using h.symm

theorem first_source_finrank : Module.finrank ℂ S₁ = 0 := by
  let : Subsingleton S₁ := ⟨fun x y => Subtype.ext ((first_zero x).trans (first_zero y).symm)⟩
  exact Module.finrank_zero_of_subsingleton

theorem first_axis (x : secondColumn) : x ∈ F₂ ↔ x.2 = 0 := by
  change (((1 : ℝ) : ℂ) * x.1 + 0 * x.2, 0 * x.2) = x ↔ x.2 = 0
  simp [Prod.ext_iff, eq_comm]

theorem second_axis (x : secondColumn) : x ∈ S₂ ↔ x.1 = 0 := by
  change (((0 : ℝ) : ℂ) * x.1 + 0 * x.2, 1 * x.2) = x ↔ x.1 = 0
  simp [Prod.ext_iff, eq_comm]

theorem corner_coordinate (w : S₂) :
    ((arrowAt secondColumn w).val : ℂ × ℂ) = (w.val.2, 0) := by
  change (((0 : ℝ) : ℂ) * w.val.1 + 1 * w.val.2, 0 * w.val.2) = _
  simp

theorem source_scalar (z : ℂ) (w : S₂) : (z • w).val.2 = z * w.val.2 := rfl

/-- The real coordinate of the first column identifies its first vertex with the base field. -/
def firstCoordinate : F₁ ≃ₗ[ℝ] ℝ := LinearEquiv.ofBijective
  { toFun := fun x => x.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  ⟨fun _ _ h => Subtype.ext h, fun x => ⟨⟨x, first_full x⟩, rfl⟩⟩

/-- Upper coordinate of the second column, as a real vector space. -/
def upperCoordinate : F₂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective
  { toFun := fun x => x.val.1
    map_add' := fun _ _ => rfl
    map_smul' := fun r x => by
      change (r : ℂ) * x.val.1 + 0 * x.val.2 = r • x.val.1
      simp [Complex.real_smul] }
  ⟨fun x y h => Subtype.ext (Prod.ext h
    (((first_axis x.val).mp x.property).trans ((first_axis y.val).mp y.property).symm)),
    fun z => ⟨⟨(z, 0), (first_axis _).mpr rfl⟩, rfl⟩⟩

/-- Lower coordinate of the second column, as a complex vector space. -/
def lowerCoordinate : S₂ ≃ₗ[ℂ] ℂ := LinearEquiv.ofBijective
  { toFun := fun x => x.val.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  ⟨fun x y h => Subtype.ext (Prod.ext
    (((second_axis x.val).mp x.property).trans ((second_axis y.val).mp y.property).symm) h),
    fun z => ⟨⟨(0, z), (second_axis _).mpr rfl⟩, rfl⟩⟩

/-- Under these coordinates the arrow is the identity on the underlying real plane. -/
theorem corner_identity (w : S₂) : upperCoordinate (arrowAt secondColumn w) = lowerCoordinate w :=
  congrArg Prod.fst (corner_coordinate w)

theorem second_target_finrank : Module.finrank ℝ F₂ = 2 :=
  upperCoordinate.finrank_eq.trans Complex.finrank_real_complex
theorem second_source_finrank : Module.finrank ℂ S₂ = 1 :=
  lowerCoordinate.finrank_eq.trans (Module.finrank_self ℂ)
theorem first_target_finrank : Module.finrank ℝ F₁ = 1 :=
  firstCoordinate.finrank_eq.trans (Module.finrank_self ℝ)

open QuadraticSpecies Module CategoryTheory

local instance columnQuadratic : Algebra.IsQuadraticExtension ℝ ℂ where
  finrank_eq_two' := Complex.finrank_real_complex

private theorem toBlock (M : ModuleCat T) (k b s d : ℕ)
    (h : ReverseArrowIsomorphic ℝ ℂ (arrowAt M) (reverseCanonical ℝ ℂ k b s d)) :
    Nonempty (M ≅ ModuleCat.of T (CanonicalModule ℝ ℂ k b s d)) := by
  obtain ⟨e⟩ := (module_equiv_canonical_iff ℝ ℂ M k b s d).mpr h
  exact ⟨e.toModuleIso⟩

theorem secondColumn_isIdentity :
    Nonempty (secondColumn ≅ ModuleCat.of T (CanonicalModule ℝ ℂ 0 0 0 1)) := by
  apply toBlock
  have hid : ReverseArrowIsomorphic ℝ ℂ (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
      (reverseCanonical ℝ ℂ 0 0 0 1) := by
    apply (reverse_isomorphic_canonical_iff ℝ ℂ _ _ _ _ _).mpr
    have hker : Module.finrank ℝ (LinearMap.ker (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) = 0 := by
      rw [LinearMap.ker_id]
      exact finrank_bot ℝ ℂ
    have hspan : Submodule.span ℂ (LinearMap.ker (LinearMap.id : ℂ →ₗ[ℝ] ℂ) : Set ℂ) = ⊥ := by
      apply le_antisymm _ bot_le
      exact Submodule.span_le.mpr fun x hx => (show x = 0 from hx)
    rw [hker, hspan, finrank_bot, Complex.finrank_real_complex, Module.finrank_self]
    decide
  obtain ⟨A,B,h⟩ := hid
  exact ⟨lowerCoordinate.trans A, upperCoordinate.trans B, fun w =>
    (congrArg B (corner_identity w)).trans (h (lowerCoordinate w))⟩

theorem firstColumn_isTarget :
    Nonempty (firstColumn ≅ ModuleCat.of T (CanonicalModule ℝ ℂ 1 0 0 0)) := by
  apply toBlock
  let : Subsingleton S₁ := ⟨fun x y => Subtype.ext ((first_zero x).trans (first_zero y).symm)⟩
  let : FiniteDimensional ℝ F₁ := Module.Finite.equiv firstCoordinate.symm
  have h₁ :=
  firstCoordinate.finrank_eq.trans (Module.finrank_self ℝ)
  apply (reverse_isomorphic_canonical_iff ℝ ℂ _ _ _ _ _).mpr
  simp [Module.finrank_zero_of_subsingleton, h₁]

open TauCeti.RealComplexTriangular in
theorem firstVertex_isTarget :
    Nonempty (TauCeti.RealComplexTriangular.firstVertex.representative ≅
      ModuleCat.of T (CanonicalModule ℝ ℂ 1 0 0 0)) := by
  obtain ⟨e⟩ := firstColumn_isTarget
  exact ⟨firstVertexRepresentativeIso ≪≫ e⟩

open TauCeti.RealComplexTriangular in
theorem secondVertex_isIdentity :
    Nonempty (TauCeti.RealComplexTriangular.secondVertex.representative ≅
      ModuleCat.of T (CanonicalModule ℝ ℂ 0 0 0 1)) := by
  obtain ⟨e⟩ := secondColumn_isIdentity
  exact ⟨secondVertexRepresentativeIso ≪≫ e⟩

open CategoryTheory.Limits
open TauCeti.RealComplexTriangular (inclusion)
local notation "Q" => Model ℝ ℂ Complex.imLm

attribute [local instance] TauCeti.RealComplexTriangular.secondColumnModule


/-- The quotient projection records the imaginary part of the upper coordinate. -/
def projectImag : secondColumn ⟶ ModuleCat.of T Q := ModuleCat.ofHom
  { toFun := fun x => Model.ofPair ℝ ℂ Complex.imLm (x.1.im, x.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun a x => by
      change (((((a.1.1 : ℝ) : ℂ) * x.1 + a.2 * x.2).im, a.1.2 * x.2) : ℝ × ℂ) =
        (a.1.1 * x.1.im + (a.2 * x.2).im, a.1.2 * x.2)
      simp [Complex.mul_im] }

theorem projectImag_surjective : Function.Surjective projectImag.hom := by
  rintro ⟨y,z⟩
  exact ⟨(⟨0,y⟩,z), rfl⟩

theorem projectImag_exact : Function.Exact inclusion.hom projectImag.hom := by
  rintro ⟨y,z⟩
  change (y.im, z) = (0,0) ↔ ∃ r : ℝ, ((r : ℂ), 0) = (y,z)
  constructor
  · intro h
    exact ⟨y.re, Prod.ext (Complex.ext rfl (congrArg Prod.fst h).symm)
      (congrArg Prod.snd h).symm⟩
  · rintro ⟨r,h⟩
    exact Prod.ext (congrArg Complex.im (congrArg Prod.fst h)).symm (congrArg Prod.snd h).symm

/-- The abstract categorical cokernel is the triangular model of the imaginary-part arrow. -/
def cokernelIsoImag : cokernel inclusion ≅ ModuleCat.of T Q :=
  (cokernelIsCokernel inclusion).coconePointUniqueUpToIso
    (ModuleCat.isColimitCokernelCofork inclusion projectImag
      projectImag_exact projectImag_surjective)

/-- Characterizes the isomorphism by its action on the universal cokernel projection. -/
theorem cokernel_π_isoImag_hom :
    cokernel.π inclusion ≫ cokernelIsoImag.hom = projectImag := by
  exact (cokernelIsCokernel inclusion).fac
    (CokernelCofork.ofπ projectImag (by ext x; exact projectImag_exact.apply_apply_eq_zero x))
    WalkingParallelPair.one

theorem imag_isCoordinate :
    ReverseArrowIsomorphic ℝ ℂ Complex.imLm (reverseCanonical ℝ ℂ 0 0 1 0) := by
  have hr := Complex.imLm.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr Complex.im_surjective, finrank_top, Module.finrank_self,
    Complex.finrank_real_complex] at hr
  have hk : Module.finrank ℝ (LinearMap.ker Complex.imLm) = 1 := by omega
  have hs : Submodule.span ℂ (LinearMap.ker Complex.imLm : Set ℂ) = ⊤ := by
    apply top_unique
    intro z _
    have h : (1 : ℂ) ∈ Submodule.span ℂ (LinearMap.ker Complex.imLm : Set ℂ) :=
      Submodule.subset_span (show Complex.imLm 1 = 0 from rfl)
    simpa using Submodule.smul_mem _ z h
  apply (reverse_isomorphic_canonical_iff ℝ ℂ _ _ _ _ _).mpr
  rw [hk, hs, finrank_top, Module.finrank_self, Module.finrank_self]
  decide

/-- The categorical mesh cokernel realizes the single coordinate block of the classification. -/
theorem cokernel_isCoordinate :
    Nonempty (cokernel inclusion ≅ ModuleCat.of T (Model ℝ ℂ (reverseCanonical ℝ ℂ 0 0 1 0))) := by
  obtain ⟨e⟩ := modelEquiv_of_reverseArrowIsomorphic ℝ ℂ _ _ imag_isCoordinate
  exact ⟨cokernelIsoImag ≪≫ e.toModuleIso⟩

open TauCeti.RealComplexTriangular in
/-- The selected quiver vertex represents the coordinate block. -/
theorem meshVertex_isCoordinate :
    Nonempty (cokernelVertex.representative ≅
      ModuleCat.of T (Model ℝ ℂ (reverseCanonical ℝ ℂ 0 0 1 0))) := by
  obtain ⟨e⟩ := cokernel_isCoordinate
  exact ⟨cokernelVertexRepresentativeIso ≪≫ e⟩

end

end ColumnComparison
