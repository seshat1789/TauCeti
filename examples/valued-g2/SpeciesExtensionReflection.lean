import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Quotient.Basic
import SpeciesBaseReflection
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Frobenius reciprocity and reflection at the extension-field vertex

AI-assisted contribution to the valued-species question in TauCetiReviewSite issue 1261.
-/

section

open Module TensorProduct

namespace ValuedReflection

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable (φ : L →ₗ[K] K) (V : Type*) [AddCommGroup V] [Module K V]

/-- Apply the base-field functional to the coefficient of a tensor. -/
def evalTensor : L ⊗[K] V →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap.comp (TensorProduct.map φ LinearMap.id)

@[simp] theorem evalTensor_tmul (a : L) (v : V) :
    evalTensor φ V (a ⊗ₜ[K] v) = φ a • v := rfl

variable {V} {V' : Type*} [AddCommGroup V'] [Module K V']

theorem evalTensor_baseChange (B : V →ₗ[K] V') :
    (evalTensor φ V').comp ((B.baseChange L).restrictScalars K) = B.comp (evalTensor φ V) := by
  apply TensorProduct.ext'
  intro a v
  simp

private theorem evalTensor_coord {ι : Type*} (b : Basis ι K V) (x : L ⊗[K] V) (i : ι) :
    b.repr (evalTensor φ V x) i = φ ((b.baseChange L).repr x i) := by
  induction x using TensorProduct.inductionOn with

  | tmul a v => simp [mul_comm]
  | add x y hx hy => simp [hx,hy]

/-- Multiplication by all extension scalars separates tensors after applying any nonzero functional. -/
theorem evalTensor_zero_of_forall_smul (hφ : φ ≠ 0) (x : L ⊗[K] V)
    (hx : ∀ a : L, evalTensor φ V (a • x) = 0) : x = 0 := by
  classical
  let b := Module.Free.chooseBasis K V
  apply (b.baseChange L).repr.injective
  ext i
  simp only [map_zero, Finsupp.zero_apply]
  by_contra hn
  apply hφ
  ext y
  let c := (b.baseChange L).repr x i
  have hc : c ≠ 0 := hn
  have h := evalTensor_coord φ b ((y/c) • x) i
  rw [hx] at h
  simpa [map_smul, ← show (b.baseChange L).repr x i = c from rfl, c, div_mul_cancel₀ _ hc] using h.symm

variable {U : Type*} [AddCommGroup U] [Module K U] [Module L U] [IsScalarTower K L U]

/-- Restrict an extension-linear map and apply the coefficient functional. -/
def frobeniusMap : (U →ₗ[L] L ⊗[K] V) →ₗ[K] (U →ₗ[K] V) where
  toFun h := (evalTensor φ V).comp (h.restrictScalars K)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem frobeniusMap_injective (hφ : φ ≠ 0) :
    Function.Injective (frobeniusMap (U := U) (V := V) φ) := by
  intro f g h
  apply LinearMap.ext
  intro u
  apply sub_eq_zero.mp
  apply evalTensor_zero_of_forall_smul φ hφ
  intro a
  rw [smul_sub, ← f.map_smul, ← g.map_smul, map_sub, sub_eq_zero]
  exact LinearMap.congr_fun h (a • u)

variable [FiniteDimensional K L] [FiniteDimensional L U] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem hom_dimension :
    finrank K (U →ₗ[L] L ⊗[K] V) = finrank K (U →ₗ[K] V) := by
  have : FiniteDimensional K U := Module.Finite.trans L U
  rw [Module.finrank_linearMap L K U (L ⊗[K] V), Module.finrank_linearMap K K U V,
      ← Module.finrank_mul_finrank K L (L ⊗[K] V), Module.finrank_baseChange,
      ← Module.finrank_mul_finrank K L U]
  ring

end ValuedReflection

end

section

open Module TensorProduct
namespace ValuedReflection

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {U V : Type*} [AddCommGroup U] [Module K U] [Module L U] [IsScalarTower K L U]
  [AddCommGroup V] [Module K V]
variable (φ : L →ₗ[K] K)
variable [FiniteDimensional K L] [FiniteDimensional L U] [FiniteDimensional K V]

private theorem upgrade {F X Y : Type*} [Field F] [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    (A : X →ₗ[F] Y) (hi : Function.Injective A) (he : finrank F X = finrank F Y) :
    Function.Bijective A :=
  ⟨hi, (LinearEquiv.ofInjectiveOfFinrankEq A hi he).surjective⟩

theorem frobenius_bijective (hφ : φ ≠ 0) : Function.Bijective (frobeniusMap (U := U) (V := V) φ) := by
  have : FiniteDimensional K U := Module.Finite.trans L U
  exact upgrade (F := K) (X := U →ₗ[L] L ⊗[K] V) (Y := U →ₗ[K] V)
    (frobeniusMap (U := U) (V := V) φ) (frobeniusMap_injective (U := U) (V := V) φ hφ)
    (hom_dimension (K := K) (L := L) (U := U) (V := V))

/-- Frobenius reciprocity for a finite field extension, including inseparable extensions. -/
noncomputable def frobeniusEquiv (hφ : φ ≠ 0) : (U →ₗ[L] L ⊗[K] V) ≃ₗ[K] (U →ₗ[K] V) :=
  LinearEquiv.ofBijective (frobeniusMap (U := U) (V := V) φ)
    (frobenius_bijective (U := U) (V := V) φ hφ)

@[simp] theorem frobeniusEquiv_apply (hφ : φ ≠ 0) (h : U →ₗ[L] L ⊗[K] V) (x : U) :
    frobeniusEquiv φ hφ h x = evalTensor φ V (h x) := rfl

/-- The extension-linear adjoint of a base-field arrow. -/
noncomputable abbrev adjoint (hφ : φ ≠ 0) (g : U →ₗ[K] V) : U →ₗ[L] L ⊗[K] V :=
  (frobeniusEquiv φ hφ).symm g

@[simp] theorem frobeniusMap_adjoint (hφ : φ ≠ 0) (g : U →ₗ[K] V) :
    frobeniusMap φ (adjoint φ hφ g) = g := (frobeniusEquiv φ hφ).apply_symm_apply g

@[simp] theorem adjoint_frobeniusMap (hφ : φ ≠ 0) (h : U →ₗ[L] L ⊗[K] V) :
    adjoint φ hφ (frobeniusMap φ h) = h := (frobeniusEquiv φ hφ).symm_apply_apply h

end ValuedReflection

end

section

open Module TensorProduct

namespace ValuedReflection

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {V V' W W' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W']
variable (φ : L →ₗ[K] K)

/-- Reflect at the extension-field sink using the kernel of the extension-linearized arrow. -/
def extensionSink (φ : L →ₗ[K] K) (f : V →ₗ[K] W) :
    LinearMap.ker (f.liftBaseChange L) →ₗ[K] V :=
  (evalTensor φ V).comp ((LinearMap.ker (f.liftBaseChange L)).subtype.restrictScalars K)

@[simp] theorem extensionSink_apply (f : V →ₗ[K] W) (u : LinearMap.ker (f.liftBaseChange L)) :
    extensionSink φ f u = evalTensor φ V u.1 := rfl

/-- A forward square linearizes to a square with the induced base change on its first vertex. -/
theorem linearized_square (f : V →ₗ[K] W) (f' : V' →ₗ[K] W') (A : V →ₗ[K] V')
    (B : W →ₗ[L] W') (h : (B.restrictScalars K).comp f = f'.comp A) :
    B.comp (f.liftBaseChange L) = (f'.liftBaseChange L).comp (A.baseChange L) := by
  rw [LinearMap.comp_liftBaseChange, h, LinearMap.liftBaseChange_comp]

/-- The kernel map of a square of forward arrows. -/
def extensionSinkMap (f : V →ₗ[K] W) (f' : V' →ₗ[K] W') (A : V →ₗ[K] V')
    (B : W →ₗ[L] W') (h : (B.restrictScalars K).comp f = f'.comp A) :
    LinearMap.ker (f.liftBaseChange L) →ₗ[L] LinearMap.ker (f'.liftBaseChange L) :=
  ((A.baseChange L).comp (LinearMap.ker _).subtype).codRestrict _ (fun u ↦ by
    change (f'.liftBaseChange L) ((A.baseChange L) u.1) = 0
    rw [← LinearMap.comp_apply, ← linearized_square f f' A B h, LinearMap.comp_apply,
      LinearMap.mem_ker.mp u.2, map_zero])

theorem extensionSinkMap_square (f : V →ₗ[K] W) (f' : V' →ₗ[K] W') (A : V →ₗ[K] V')
    (B : W →ₗ[L] W') (h : (B.restrictScalars K).comp f = f'.comp A) :
    A.comp (extensionSink φ f) =
      (extensionSink φ f').comp ((extensionSinkMap f f' A B h).restrictScalars K) := by
  ext u
  exact (LinearMap.congr_fun (evalTensor_baseChange φ A) u.1).symm

variable [FiniteDimensional K V]

theorem extensionSink_finrank (f : V →ₗ[K] W)
    (hf : Function.Surjective (f.liftBaseChange L)) :
    finrank L (LinearMap.ker (f.liftBaseChange L)) + finrank L W = finrank K V := by
  have hr := (f.liftBaseChange L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_baseChange] at hr
  omega

end ValuedReflection

end

section

open Module TensorProduct SpeciesReflection

namespace ValuedReflection

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {V V' W W' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W']
variable (φ : L →ₗ[K] K) (f : V →ₗ[K] W) (f' : V' →ₗ[K] W')

abbrev ExtensionReflectedHom := ReverseHom K L
  (W := ↥(LinearMap.ker (f.liftBaseChange L))) (W' := ↥(LinearMap.ker (f'.liftBaseChange L)))
  (V := V) (V' := V') (extensionSink φ f) (extensionSink φ f')

/-- Restrict the base-changed square to the two kernels. -/
def extensionReflectHom (p : ForwardHom K L f f') :
    ExtensionReflectedHom φ f f' := by
  have h : (p.1.1.restrictScalars K).comp f = f'.comp p.1.2 := LinearMap.ext p.property
  exact ⟨(extensionSinkMap f f' p.1.2 p.1.1 h, p.1.2),
    fun x ↦ LinearMap.congr_fun (extensionSinkMap_square φ f f' p.1.2 p.1.1 h) x⟩

/-- A square between reflected arrows determines its extension-linear square on the kernels. -/
theorem extension_reflected_square (hφ : φ ≠ 0)
    (p : ExtensionReflectedHom φ f f') :
    (p.1.2.baseChange L).comp (LinearMap.ker (f.liftBaseChange L)).subtype =
      (LinearMap.ker (f'.liftBaseChange L)).subtype.comp p.1.1 := by
  apply frobeniusMap_injective (U := ↥(LinearMap.ker (f.liftBaseChange L))) (V := V') φ hφ
  ext x
  exact (LinearMap.congr_fun (evalTensor_baseChange φ p.1.2) x.1).trans (p.property x)

variable (hφ : φ ≠ 0) (hf : Function.Surjective (f.liftBaseChange L))

/-- Descend the square through the quotient that presents the original target. -/
noncomputable def extensionUnreflectHom
    (p : ExtensionReflectedHom φ f f') :
    ForwardHom K L f f' := by
  let F := f.liftBaseChange L
  let G := f'.liftBaseChange L
  let T := G.comp (p.1.2.baseChange L)
  have e := extension_reflected_square φ f f' hφ p
  have hk : LinearMap.ker F ≤ LinearMap.ker T := by
    intro x hx
    have he := LinearMap.congr_fun e ⟨x,hx⟩
    change (p.1.2.baseChange L) x = (p.1.1 ⟨x,hx⟩).1 at he
    change G ((p.1.2.baseChange L) x) = 0
    rw [he]
    exact (p.1.1 ⟨x,hx⟩).2
  let Q := F.quotKerEquivOfSurjective hf
  let B := ((LinearMap.ker F).liftQ T hk).comp Q.symm.toLinearMap
  have hs (x) : B (F x) = T x := by
    change (LinearMap.ker F).liftQ T hk (Q.symm (Q (Submodule.Quotient.mk x))) = _
    rw [Q.symm_apply_apply]
    rfl
  refine ⟨(B,p.1.2), fun x ↦ ?_⟩
  simpa [F,T,G] using hs (1 ⊗ₜ[K] x)

/-- Full faithfulness of reflection at the extension-field sink on a spanning source. -/
noncomputable def extensionReflectionHomEquiv :
    ForwardHom K L f f' ≃ ExtensionReflectedHom φ f f' where
  toFun := extensionReflectHom φ f f'
  invFun := extensionUnreflectHom φ f f' hφ hf
  left_inv p := by
    let q := extensionUnreflectHom φ f f' hφ hf (extensionReflectHom φ f f' p)
    apply Subtype.ext
    apply Prod.ext
    · apply LinearMap.ext
      intro w
      obtain ⟨z,rfl⟩ := hf w
      have hq := linearized_square f f' q.1.2 q.1.1 (LinearMap.ext q.property)
      have hp := linearized_square f f' p.1.2 p.1.1 (LinearMap.ext p.property)
      exact (LinearMap.congr_fun hq z).trans (LinearMap.congr_fun hp z).symm
    · rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      exact Subtype.ext (LinearMap.congr_fun (extension_reflected_square φ f f' hφ p) x)
    · rfl

end ValuedReflection

end

section

open Module TensorProduct QuadraticSpecies

namespace ValuedReflection

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {V V' W W' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W']
variable (φ : L →ₗ[K] K) (f : V →ₗ[K] W) (f' : V' →ₗ[K] W')

abbrev ExtensionReflectedIso := ReverseArrowIsomorphic K L
  (W := ↥(LinearMap.ker (f.liftBaseChange L))) (W' := ↥(LinearMap.ker (f'.liftBaseChange L)))
  (V := V) (V' := V') (extensionSink φ f) (extensionSink φ f')

theorem extension_reflects_iso (hφ : φ ≠ 0) (hf : Function.Surjective (f.liftBaseChange L))
    (hf' : Function.Surjective (f'.liftBaseChange L)) :
    ArrowIsomorphic K L f f' ↔ ExtensionReflectedIso φ f f' := by
  let F := f.liftBaseChange L
  let G := f'.liftBaseChange L
  constructor
  · rintro ⟨A,B,sq⟩
    let C := A.baseChange K L V V'
    have h := linearized_square f f' A.toLinearMap B.toLinearMap (LinearMap.ext sq)
    have hh (x) : B (F x) = G (C x) := LinearMap.congr_fun h x
    have hk : F.ker.map C.toLinearMap = G.ker := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        change G (C x) = 0
        rw [← hh, LinearMap.mem_ker.mp hx, map_zero]
      · intro hy
        refine ⟨C.symm y, ?_, C.apply_symm_apply _⟩
        apply LinearMap.mem_ker.mpr
        apply B.injective
        rw [hh, C.apply_symm_apply, LinearMap.mem_ker.mp hy, map_zero]
    refine ⟨(C.submoduleMap F.ker).trans (LinearEquiv.ofEq _ _ hk), A, fun x ↦ ?_⟩
    exact (LinearMap.congr_fun (evalTensor_baseChange φ A.toLinearMap) x.1).symm
  · rintro ⟨B,A,sq⟩
    let p : ExtensionReflectedHom φ f f' := ⟨(B.toLinearMap,A.toLinearMap),sq⟩
    let C := A.baseChange K L V V'
    have h := extension_reflected_square φ f f' hφ p
    have hh (x : F.ker) : C x.1 = (B x).1 := LinearMap.congr_fun h x
    have hk : F.ker.map C.toLinearMap = G.ker := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        change C x ∈ G.ker
        rw [hh ⟨x,hx⟩]
        exact (B ⟨x,hx⟩).2
      · intro hy
        let u := B.symm ⟨y,hy⟩
        exact ⟨u.1,u.2,(hh u).trans (congrArg Subtype.val (B.apply_symm_apply ⟨y,hy⟩))⟩
    let Q := Submodule.Quotient.equiv _ _ C hk
    let E := ((F.quotKerEquivOfSurjective hf).symm.trans Q).trans (G.quotKerEquivOfSurjective hf')
    have hE (z) : E (F z) = G (C z) := by
      change G.quotKerEquivOfSurjective hf' (Q ((F.quotKerEquivOfSurjective hf).symm
        (F.quotKerEquivOfSurjective hf (Submodule.Quotient.mk z)))) = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
    exact ⟨A,E, fun x ↦ by simpa [C,F,G] using hE (1 ⊗ₜ[K] x)⟩

end ValuedReflection

end

section

open Module TensorProduct QuadraticSpecies

namespace ValuedReflection

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {W V : Type*} [AddCommGroup W] [Module L W]
  [AddCommGroup V] [Module K V]

/-- Reflection at the extension-field source, in terms of its extension-linear adjoint. -/
def sourceQuotient (h : W →ₗ[L] L ⊗[K] V) :
    V →ₗ[K] ((L ⊗[K] V) ⧸ LinearMap.range h) :=
  ((LinearMap.range h).mkQ.restrictScalars K).comp (TensorProduct.mk K L V 1)

@[simp] theorem sourceQuotient_apply (h : W →ₗ[L] L ⊗[K] V) (x : V) :
    sourceQuotient h x = (LinearMap.range h).mkQ (1 ⊗ₜ[K] x) := rfl

theorem sourceQuotient_lift (h : W →ₗ[L] L ⊗[K] V) :
    (sourceQuotient h).liftBaseChange L = (LinearMap.range h).mkQ := by
  ext x
  simp [sourceQuotient]

theorem sourceQuotient_spans (h : W →ₗ[L] L ⊗[K] V) :
    Function.Surjective ((sourceQuotient h).liftBaseChange L) := by
  rw [sourceQuotient_lift]
  exact (LinearMap.range h).mkQ_surjective

theorem sourceQuotient_finrank [FiniteDimensional K V] (h : W →ₗ[L] L ⊗[K] V)
    (hi : Function.Injective h) :
    finrank L ((L ⊗[K] V) ⧸ LinearMap.range h) + finrank L W = finrank K V := by
  have H := (LinearMap.range h).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_baseChange] at H
  exact H

variable [Module K W] [IsScalarTower K L W]

/-- Quotienting the included kernel recovers the original spanning arrow. -/
theorem sourceQuotient_kernel_iso (f : V →ₗ[K] W) (hf : Function.Surjective (f.liftBaseChange L)) :
    ArrowIsomorphic K L (sourceQuotient (K := K) (L := L) (V := V) (W := ↥(LinearMap.ker (f.liftBaseChange L))) (LinearMap.ker (f.liftBaseChange L)).subtype) f := by
  let F := f.liftBaseChange L
  let E := (Submodule.quotEquivOfEq _ _ (Submodule.range_subtype (LinearMap.ker F))).trans
    (F.quotKerEquivOfSurjective hf)
  refine ⟨LinearEquiv.refl K _, E, fun x ↦ ?_⟩
  change F (1 ⊗ₜ[K] x) = f x
  simp [F]

/-- The kernel of the quotient identifies with the given injective adjoint. -/
theorem kernel_sourceQuotient_iso (φ : L →ₗ[K] K) (h : W →ₗ[L] L ⊗[K] V)
    (hi : Function.Injective h) :
    ReverseArrowIsomorphic K L (W := ↥(LinearMap.ker ((sourceQuotient h).liftBaseChange L))) (V := V) (V' := V) (W' := W) (extensionSink φ (sourceQuotient h)) (frobeniusMap φ h) := by
  have hk : LinearMap.ker ((sourceQuotient h).liftBaseChange L) = LinearMap.range h := by
    rw [sourceQuotient_lift, Submodule.ker_mkQ]
  let J := LinearEquiv.ofEq _ _ hk
  let E := LinearEquiv.ofInjective h hi
  refine ⟨J.trans E.symm, LinearEquiv.refl K _, fun x ↦ ?_⟩
  change evalTensor φ V (x : L ⊗[K] V) = evalTensor φ V (h (E.symm (J x)))
  exact congrArg (evalTensor φ V) (congrArg Subtype.val (E.apply_symm_apply (J x))).symm

end ValuedReflection

end

section

open Module TensorProduct QuadraticSpecies

namespace ValuedReflection

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable {W V : Type*} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [FiniteDimensional L W] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (φ : L →ₗ[K] K) (hφ : φ ≠ 0)

/-- Reflect an arrow at its extension-field source by quotienting its Frobenius adjoint. -/
noncomputable abbrev extensionSource (g : W →ₗ[K] V) :=
  sourceQuotient (adjoint φ hφ g)

theorem extensionSource_spans (g : W →ₗ[K] V) :
    Function.Surjective ((extensionSource φ hφ g).liftBaseChange L) :=
  sourceQuotient_spans _

theorem extensionSource_finrank (g : W →ₗ[K] V) (hg : Function.Injective (adjoint φ hφ g)) :
    finrank L ((L ⊗[K] V) ⧸ LinearMap.range (adjoint φ hφ g)) + finrank L W = finrank K V :=
  sourceQuotient_finrank _ hg

omit [FiniteDimensional L W] in
@[simp] theorem adjoint_extensionSink (f : V →ₗ[K] W) :
    adjoint φ hφ (U := ↥(LinearMap.ker (f.liftBaseChange L))) (extensionSink φ f) =
      (LinearMap.ker (f.liftBaseChange L)).subtype :=
  (frobeniusEquiv (U := ↥(LinearMap.ker (f.liftBaseChange L))) (V := V) φ hφ).symm_apply_apply _

omit [FiniteDimensional L W] in
theorem extensionSink_adjoint_injective (f : V →ₗ[K] W) :
    Function.Injective (adjoint φ hφ (U := ↥(LinearMap.ker (f.liftBaseChange L))) (extensionSink φ f)) := by
  rw [adjoint_extensionSink]
  exact Subtype.val_injective

omit [FiniteDimensional L W] in
theorem extensionSource_extensionSink_iso (f : V →ₗ[K] W) (hf : Function.Surjective (f.liftBaseChange L)) :
    ArrowIsomorphic K L (V := V) (V' := V) (W' := W)
      (extensionSource φ hφ (W := ↥(LinearMap.ker (f.liftBaseChange L))) (extensionSink φ f)) f := by
  unfold extensionSource
  rw [adjoint_extensionSink φ hφ f]
  exact sourceQuotient_kernel_iso f hf

theorem extensionSink_extensionSource_iso (g : W →ₗ[K] V) (hg : Function.Injective (adjoint φ hφ g)) :
    ReverseArrowIsomorphic K L (V := V) (V' := V) (W' := W)
      (W := ↥(LinearMap.ker ((extensionSource φ hφ g).liftBaseChange L)))
      (extensionSink φ (extensionSource φ hφ g)) g := by
  simpa only [frobeniusMap_adjoint] using kernel_sourceQuotient_iso φ (adjoint φ hφ g) hg

end ValuedReflection

end

section

open Module TensorProduct QuadraticSpecies

namespace ValuedReflection

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable {W W' V V' : Type*}
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W] [FiniteDimensional L W]
  [AddCommGroup W'] [Module K W'] [Module L W'] [IsScalarTower K L W'] [FiniteDimensional L W']
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
variable (φ : L →ₗ[K] K) (hφ : φ ≠ 0)

omit [FiniteDimensional K L] [FiniteDimensional K V] [FiniteDimensional K V'] in
theorem evalTensor_prod (x : L ⊗[K] (V × V')) :
    let T := TensorProduct.prodRight K L L V V'
    evalTensor φ (V × V') x = (evalTensor φ V (T x).1, evalTensor φ V' (T x).2) := by
  dsimp only
  induction x using TensorProduct.inductionOn with
  | tmul a p => rfl
  | add x y hx hy => simp [hx,hy]

/-- Under tensor-product distributivity, the adjoint of a direct sum is the sum of the adjoints. -/
theorem adjoint_prod (g : W →ₗ[K] V) (g' : W' →ₗ[K] V') :
    adjoint φ hφ (g.prodMap g') =
      (TensorProduct.prodRight K L L V V').symm.toLinearMap.comp
        ((adjoint φ hφ g).prodMap (adjoint φ hφ g')) := by
  apply (frobeniusEquiv (U := W × W') (V := V × V') φ hφ).injective
  rw [show frobeniusEquiv φ hφ (adjoint φ hφ (g.prodMap g')) = _ from
    (frobeniusEquiv φ hφ).apply_symm_apply (g.prodMap g')]
  apply LinearMap.ext
  intro x
  rw [frobeniusEquiv_apply, evalTensor_prod]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply]
  exact Prod.ext (LinearMap.congr_fun (frobeniusMap_adjoint φ hφ g) x.1).symm
    (LinearMap.congr_fun (frobeniusMap_adjoint φ hφ g') x.2).symm

/-- The extension-source reflection preserves binary direct sums as species representations. -/
theorem extensionSource_prod_iso (g : W →ₗ[K] V) (g' : W' →ₗ[K] V') :
    ArrowIsomorphic K L (V := V × V') (V' := V × V') (extensionSource φ hφ (g.prodMap g'))
      ((extensionSource φ hφ g).prodMap (extensionSource φ hφ g')) := by
  let T := TensorProduct.prodRight K L L V V'
  let H := LinearMap.range (adjoint φ hφ g)
  let H' := LinearMap.range (adjoint φ hφ g')
  let F := (H.mkQ.prodMap H'.mkQ).comp T.toLinearMap
  have hs : Function.Surjective F := (H.mkQ_surjective.prodMap H'.mkQ_surjective).comp T.surjective
  have hk : LinearMap.range (adjoint φ hφ (g.prodMap g')) = LinearMap.ker F := by
    rw [adjoint_prod, LinearMap.range_comp, LinearMap.range_prodMap, LinearMap.ker_comp, LinearMap.ker_prodMap,
      Submodule.ker_mkQ, Submodule.ker_mkQ]
    exact Submodule.map_equiv_eq_comap_symm _ _
  let E := (Submodule.quotEquivOfEq _ _ hk).trans (F.quotKerEquivOfSurjective hs)
  refine ⟨LinearEquiv.refl K _, E, fun _ ↦ ?_⟩
  rfl

end ValuedReflection

end

section

open Module TensorProduct QuadraticSpecies SpeciesReflection

namespace ValuedReflection

universe u

/-- A nonzero coefficient functional can always be chosen, even if the field extension is inseparable. -/
theorem exists_nonzero_functional (K L : Type*) [Field K] [Field L] [Algebra K L] :
    ∃ φ : L →ₗ[K] K, φ ≠ 0 := by
  obtain ⟨φ,h⟩ := Module.Projective.exists_dual_ne_zero K (one_ne_zero : (1 : L) ≠ 0)
  exact ⟨φ, fun he ↦ h (by rw [he]; rfl)⟩

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable {W V : Type u} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [FiniteDimensional L W] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A kernel of the Frobenius adjoint splits off as a source-only representation.
An indecomposable reverse arrow with nonzero base-field vertex therefore has injective adjoint. -/
theorem reverseIndecomp_adjoint_injective (φ : L →ₗ[K] K) (hφ : φ ≠ 0) (g : W →ₗ[K] V)
    (hg : ReverseIndecomp K L g) [Nontrivial V] : Function.Injective (adjoint φ hφ g) := by
  let H := LinearMap.ker (adjoint φ hφ g)
  obtain ⟨P,hP⟩ := H.exists_isCompl
  let Z := (⊥ : Submodule K V)
  let A := P.prodEquivOfIsCompl H hP.symm
  let i := g.comp (P.subtype.restrictScalars K)
  let z : H →ₗ[K] Z := 0
  have vanish (x : H) : g (x : W) = 0 := by
    have h := (LinearMap.congr_fun (frobeniusMap_adjoint φ hφ g) (x : W)).symm
    change g (x : W) = evalTensor φ V (adjoint φ hφ g (x : W)) at h
    rw [h, LinearMap.mem_ker.mp x.property, map_zero]
  have iso : ReverseArrowIsomorphic K L (W := W) (V := V) (W' := P × H) (V' := V × Z) g (i.prodMap z) := by
    refine ⟨A.symm,LinearEquiv.prodUnique.symm,fun x ↦ ?_⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := A.surjective x
    rw [A.symm_apply_apply]
    apply Prod.ext
    · change g ((a : W) + (b : W)) = g a
      rw [map_add, vanish b, add_zero]
    · exact Subsingleton.elim _ _
  rcases hg.2 P H V Z i z iso with ⟨_,hv⟩ | ⟨hk,_⟩
  · exact False.elim (not_nontrivial V inferInstance)
  · exact (LinearMap.ker_eq_bot (f := adjoint φ hφ g)).mp Submodule.eq_bot_of_subsingleton

end ValuedReflection

end

section

open QuadraticSpecies SpeciesReflection

namespace ValuedReflection

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable {A B C X Y Z : Type u}
  [AddCommGroup A] [Module K A] [Module L A] [IsScalarTower K L A]
  [AddCommGroup B] [Module K B] [Module L B] [IsScalarTower K L B]
  [AddCommGroup C] [Module K C] [Module L C] [IsScalarTower K L C]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
variable {f : A →ₗ[K] X} {g : B →ₗ[K] Y} {h : C →ₗ[K] Z}

omit [Algebra K L] [IsScalarTower K L A] [IsScalarTower K L B] in
theorem reverseIso_symm (e : ReverseArrowIsomorphic K L f g) : ReverseArrowIsomorphic K L g f := by
  obtain ⟨P,Q,sq⟩ := e
  refine ⟨P.symm,Q.symm,fun b ↦ Q.injective ?_⟩
  rw [Q.apply_symm_apply, sq, P.apply_symm_apply]

omit [Algebra K L] [IsScalarTower K L A] [IsScalarTower K L B] [IsScalarTower K L C] in
theorem reverseIso_trans (e : ReverseArrowIsomorphic K L f g) (e' : ReverseArrowIsomorphic K L g h) :
    ReverseArrowIsomorphic K L f h := by
  obtain ⟨P,Q,sq⟩ := e
  obtain ⟨R,S,sq'⟩ := e'
  exact ⟨P.trans R,Q.trans S,fun a ↦ (congrArg S (sq a)).trans (sq' (P a))⟩

omit [IsScalarTower K L A] [IsScalarTower K L B] in
theorem reverseIndecomp_of_iso (e : ReverseArrowIsomorphic K L f g) (hg : ReverseIndecomp K L g) :
    ReverseIndecomp K L f := by
  obtain ⟨P,Q,sq⟩ := e
  have hn : Nontrivial A ∨ Nontrivial X := by
    rcases hg.1 with h | h
    · exact Or.inl P.surjective.nontrivial
    · exact Or.inr Q.surjective.nontrivial
  refine ⟨hn, ?_⟩
  intro U U' V V' _ _ _ _ _ _ _ _ _ _ _ _ p q h
  exact hg.2 U U' V V' p q (reverseIso_trans (reverseIso_symm ⟨P,Q,sq⟩) h)

end ValuedReflection

end
