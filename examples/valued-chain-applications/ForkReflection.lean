import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Reflecting a three-vertex valued fork at its ordinary endpoint

The untouched arrow from the middle space to the extension-field terminal
must continue to commute with the same extension-field-linear endomorphism.
-/
namespace ValuedFork
open LinearMap
variable {K L : Type*} [Field K] [Field L]
 {A B C D T U : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
 [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
 [AddCommGroup T] [Module K T] [Module L T] [AddCommGroup U] [Module K U] [Module L U]

def ForkHom (L : Type*) [Field L] [Module L T] [Module L U]
    (f : B →ₗ[K] A) (t : B →ₗ[K] T) (g : D →ₗ[K] C) (u : D →ₗ[K] U) :=
  {z : (A →ₗ[K] C) × (B →ₗ[K] D) × (T →ₗ[L] U) //
    (∀ x, z.1 (f x) = g (z.2.1 x)) ∧ ∀ x, z.2.2 (t x) = u (z.2.1 x)}

def ChainHom (L : Type*) [Field L] [Module L T] [Module L U]
    (f : A →ₗ[K] B) (t : B →ₗ[K] T) (g : C →ₗ[K] D) (u : D →ₗ[K] U) :=
  {z : (A →ₗ[K] C) × (B →ₗ[K] D) × (T →ₗ[L] U) //
    (∀ x, z.2.1 (f x) = g (z.1 x)) ∧ ∀ x, z.2.2 (t x) = u (z.2.1 x)}

variable (f : B →ₗ[K] A) (t : B →ₗ[K] T) (g : D →ₗ[K] C) (u : D →ₗ[K] U)

def reflectHom (z : ForkHom L f t g u) : ChainHom L (ker f).subtype t (ker g).subtype u := by
  let k := (z.val.2.1.comp (ker f).subtype).codRestrict (ker g) fun x ↦ by
    change g (z.val.2.1 x.val) = 0
    rw [← z.property.1,x.property,map_zero]
  exact ⟨(k,z.val.2),fun _ ↦ rfl,z.property.2⟩

private noncomputable def descend (hf : Function.Surjective f)
    (z : ChainHom L (ker f).subtype t (ker g).subtype u) : A →ₗ[K] C :=
  ((ker f).liftQ (g.comp z.val.2.1) (fun x hx ↦ by
    change g (z.val.2.1 x) = 0
    have e := z.property.1 (⟨x,hx⟩ : ker f)
    exact (congrArg g e).trans (z.val.1 ⟨x,hx⟩).property)).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap

private theorem descend_apply (hf : Function.Surjective f)
    (z : ChainHom L (ker f).subtype t (ker g).subtype u) (x : B) :
    descend f t g u hf z (f x) = g (z.val.2.1 x) := by
  unfold descend
  rw [LinearMap.comp_apply]
  change (ker f).liftQ (g.comp z.val.2.1) _ ((f.quotKerEquivOfSurjective hf).symm ((f.quotKerEquivOfSurjective hf) (Submodule.Quotient.mk x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- Kernel reflection is fully faithful on the subcategory with surjective sink arrows. -/
noncomputable def homEquiv (hf : Function.Surjective f) :
    ForkHom L f t g u ≃ ChainHom L (ker f).subtype t (ker g).subtype u where
  toFun := reflectHom f t g u
  invFun z := ⟨(descend f t g u hf z,z.val.2),descend_apply f t g u hf z,z.property.2⟩
  left_inv z := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply LinearMap.ext
    intro a
    obtain ⟨x,rfl⟩ := hf a
    exact (descend_apply f t g u hf _ x).trans (z.property.1 x).symm
  right_inv z := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply LinearMap.ext
    intro x
    exact Subtype.ext (z.property.1 x)

/-- Every injective ordinary first arrow is explicitly isomorphic to the kernel
of its quotient map. Both the middle vertex and terminal arrow remain fixed. -/
noncomputable def roundTrip (i : A →ₗ[K] B) (hi : Function.Injective i) :
    A ≃ₗ[K] ker (range i).mkQ :=
  (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ (range i)).symm)

theorem roundTrip_comm (i : A →ₗ[K] B) (hi : Function.Injective i) (x : A) :
    ((roundTrip i hi x) : B) = i x := rfl

#print axioms homEquiv
end ValuedFork
