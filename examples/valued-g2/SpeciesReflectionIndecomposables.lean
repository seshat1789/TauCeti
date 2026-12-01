import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import SpeciesBaseReflection
import SpeciesExtensionReflection

/-!
# Direct-sum indecomposability and endomorphism idempotents

AI-assisted contribution to the valued-species question in TauCetiReviewSite issue 1261.
-/

section

namespace MixedSpecies

variable {S T K V W : Type*} [Field K] [Field S] [Field T]
  [AddCommGroup V] [Module K V] [Module S V] [Algebra K S] [IsScalarTower K S V]
  [AddCommGroup W] [Module K W] [Module T W] [Algebra K T] [IsScalarTower K T W]

/-- Split a linear idempotent, retaining its two coordinate formulas. -/
def idempotentSplit (e : V →ₗ[S] V) (he : ∀ x, e (e x) = e x) :
    V ≃ₗ[S] LinearMap.range e × LinearMap.ker e where
  toFun x := (⟨e x, x, rfl⟩, ⟨x - e x, by change e (x - e x) = 0; rw [map_sub, he, sub_self]⟩)
  invFun x := x.1.1 + x.2.1
  left_inv x := by dsimp; abel
  right_inv := by
    rintro ⟨⟨_,x,rfl⟩,⟨y,hy⟩⟩
    apply Prod.ext <;> apply Subtype.ext
    · exact (map_add e _ _).trans (by rw [he, LinearMap.mem_ker.mp hy, add_zero])
    · change e x + y - e (e x + y) = y
      rw [map_add, he, LinearMap.mem_ker.mp hy, add_zero]
      abel
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext
    · exact map_add e _ _
    · change x+y-e (x+y) = (x-e x) + (y-e y)
      rw [map_add]; abel
  map_smul' c x := by
    apply Prod.ext <;> apply Subtype.ext
    · exact map_smul e _ _
    · change c • x - e (c • x) = c • (x - e x)
      rw [map_smul, smul_sub]

variable (f : V →ₗ[K] W) (e : V →ₗ[S] V) (d : W →ₗ[T] W)
  (hs : ∀ x, d (f x) = f (e x))

def imageArrow (hs : ∀ x, d (f x) = f (e x)) : LinearMap.range e →ₗ[K] LinearMap.range d :=
  (f.comp ((LinearMap.range e).subtype.restrictScalars K)).codRestrict (d.range.restrictScalars K) (fun x ↦ by
    obtain ⟨y,hy⟩ := x.property
    exact ⟨f y, (hs y).trans (congrArg f hy)⟩)

def kernelArrow (hs : ∀ x, d (f x) = f (e x)) : LinearMap.ker e →ₗ[K] LinearMap.ker d :=
  (f.comp ((LinearMap.ker e).subtype.restrictScalars K)).codRestrict (d.ker.restrictScalars K) (fun x ↦ by
    change d (f x.1) = 0
    rw [hs, LinearMap.mem_ker.mp x.2, map_zero])

theorem split_square (he : ∀ x, e (e x) = e x) (hd : ∀ y, d (d y) = d y) (x : V) :
    idempotentSplit d hd (f x) =
      ((imageArrow f e d hs).prodMap (kernelArrow f e d hs)) (idempotentSplit e he x) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact hs x
  · change f x - d (f x) = f (x - e x)
    rw [map_sub, hs]

theorem zero_of_range_subsingleton (e : V →ₗ[S] V) (hs : Subsingleton (LinearMap.range e)) :
    e = 0 := by
  ext x
  exact congrArg Subtype.val (hs.elim (e.rangeRestrict x) 0)

theorem id_of_ker_subsingleton (e : V →ₗ[S] V) (he : ∀ x, e (e x) = e x)
    (hs : Subsingleton (LinearMap.ker e)) : e = LinearMap.id := by
  have hi := LinearMap.ker_eq_bot.mp ((Submodule.subsingleton_iff_eq_bot).mp hs)
  exact LinearMap.ext (fun x ↦ hi (he x))

end MixedSpecies

end

section

namespace MixedSpecies

variable {R A P Q : Type*} [Field R] [AddCommGroup A] [Module R A]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- Projection to the first factor, transported across a given decomposition. -/
def splitProj (e : A ≃ₗ[R] P × Q) : A →ₗ[R] A :=
  e.symm.toLinearMap.comp (((LinearMap.id : P →ₗ[R] P).prodMap (0 : Q →ₗ[R] Q)).comp e.toLinearMap)

theorem splitProj_apply (e : A ≃ₗ[R] P × Q) (x : A) :
    e (splitProj e x) = ((e x).1,0) := by change e (e.symm _) = _; simp

theorem splitProj_idempotent (e : A ≃ₗ[R] P × Q) (x : A) :
    splitProj e (splitProj e x) = splitProj e x := by
  apply e.injective
  rw [splitProj_apply, splitProj_apply]

theorem subsingleton_of_proj_zero (e : A ≃ₗ[R] P × Q) (h : splitProj e = 0) : Subsingleton P := by
  apply subsingleton_of_forall_eq (x := 0)
  intro p
  have hp := congrArg Prod.fst (splitProj_apply e (e.symm (p,0)))
  simpa [h] using hp.symm

theorem subsingleton_of_proj_id (e : A ≃ₗ[R] P × Q) (h : splitProj e = LinearMap.id) :
    Subsingleton Q := by
  apply subsingleton_of_forall_eq (x := 0)
  intro q
  have hq := congrArg Prod.snd (splitProj_apply e (e.symm (0,q)))
  simpa [h] using hq

variable {K S T V W V₁ V₂ W₁ W₂ : Type*} [Field K] [Field S] [Field T]
  [AddCommGroup V] [Module K V] [Module S V] [AddCommGroup W] [Module K W] [Module T W]
  [AddCommGroup V₁] [Module K V₁] [Module S V₁] [AddCommGroup V₂] [Module K V₂] [Module S V₂]
  [AddCommGroup W₁] [Module K W₁] [Module T W₁] [AddCommGroup W₂] [Module K W₂] [Module T W₂]

theorem splitProj_square (f : V →ₗ[K] W) (p : V₁ →ₗ[K] W₁) (q : V₂ →ₗ[K] W₂)
    (A : V ≃ₗ[S] V₁ × V₂) (B : W ≃ₗ[T] W₁ × W₂)
    (sq : ∀ x, B (f x) = (p.prodMap q) (A x)) (x : V) :
    splitProj B (f x) = f (splitProj A x) := by
  apply B.injective
  rw [splitProj_apply, sq, sq, splitProj_apply]
  simp

end MixedSpecies

end

section

open MixedSpecies QuadraticSpecies
namespace SpeciesReflection
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable {W V : Type u} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup V] [Module K V]

def TrivialIdempotents (square : (W →ₗ[L] W) → (V →ₗ[K] V) → Prop) : Prop :=
  ∀ (d : W →ₗ[L] W) (e : V →ₗ[K] V), square d e →
    (∀ y, d (d y) = d y) → (∀ x, e (e x) = e x) →
    (d = 0 ∧ e = 0) ∨ (d = LinearMap.id ∧ e = LinearMap.id)

theorem forward_indecomp_end (f : V →ₗ[K] W) :
    ForwardIndecomp K L f ↔ (Nontrivial W ∨ Nontrivial V) ∧
      TrivialIdempotents (K := K) (L := L) (V := V) (W := W) (fun d e ↦ ∀ x, d (f x) = f (e x)) := by
  constructor
  · rintro ⟨hn,hs⟩
    refine ⟨hn, fun d e sq hd he ↦ ?_⟩
    have fac := hs (LinearMap.range d) (LinearMap.ker d) (LinearMap.range e) (LinearMap.ker e)
      (imageArrow f e d sq) (MixedSpecies.kernelArrow f e d sq)
      ⟨idempotentSplit e he,idempotentSplit d hd,split_square f e d sq he hd⟩
    exact fac.imp (fun ⟨a,b⟩ ↦ ⟨zero_of_range_subsingleton d a,zero_of_range_subsingleton e b⟩)
      (fun ⟨a,b⟩ ↦ ⟨id_of_ker_subsingleton d hd a,id_of_ker_subsingleton e he b⟩)
  · rintro ⟨hn,ht⟩
    refine ⟨hn,?_⟩
    intro X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ p q
    rintro ⟨A,B,sq⟩
    have proj := ht (splitProj B) (splitProj A) (splitProj_square f p q A B sq)
      (splitProj_idempotent B) (splitProj_idempotent A)
    exact proj.imp (fun ⟨a,b⟩ ↦ ⟨subsingleton_of_proj_zero B a,subsingleton_of_proj_zero A b⟩)
      (fun ⟨a,b⟩ ↦ ⟨subsingleton_of_proj_id B a,subsingleton_of_proj_id A b⟩)

theorem reverse_indecomp_end (g : W →ₗ[K] V) :
    ReverseIndecomp K L g ↔ (Nontrivial W ∨ Nontrivial V) ∧
      TrivialIdempotents (K := K) (L := L) (V := V) (W := W) (fun d e ↦ ∀ x, e (g x) = g (d x)) := by
  constructor
  · rintro ⟨hn,hs⟩
    refine ⟨hn, fun d e sq hd he ↦ ?_⟩
    have fac := hs (LinearMap.range d) (LinearMap.ker d) (LinearMap.range e) (LinearMap.ker e)
      (imageArrow g d e sq) (MixedSpecies.kernelArrow g d e sq)
      ⟨idempotentSplit d hd,idempotentSplit e he,split_square g d e sq hd he⟩
    exact fac.imp (fun ⟨a,b⟩ ↦ ⟨zero_of_range_subsingleton d a,zero_of_range_subsingleton e b⟩)
      (fun ⟨a,b⟩ ↦ ⟨id_of_ker_subsingleton d hd a,id_of_ker_subsingleton e he b⟩)
  · rintro ⟨hn,ht⟩
    refine ⟨hn,?_⟩
    intro X Y P Q _ _ _ _ _ _ _ _ _ _ _ _ p q
    rintro ⟨A,B,sq⟩
    have proj := ht (splitProj A) (splitProj B) (splitProj_square g p q A B sq)
      (splitProj_idempotent A) (splitProj_idempotent B)
    exact proj.imp (fun ⟨a,b⟩ ↦ ⟨subsingleton_of_proj_zero A a,subsingleton_of_proj_zero B b⟩)
      (fun ⟨a,b⟩ ↦ ⟨subsingleton_of_proj_id A a,subsingleton_of_proj_id B b⟩)

end SpeciesReflection

end

section

open Module TensorProduct SpeciesReflection
namespace ValuedReflection
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable {W V : Type u} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  [AddCommGroup V] [Module K V]

omit [Algebra K L] in
private theorem detect_at_vertex {X : Type u} [AddCommGroup X] [Module L X]
    (s : (X →ₗ[L] X) → (V →ₗ[K] V) → Prop)
    (hzero : s 0 0) (hid : s LinearMap.id LinearMap.id)
    (hsq : ∀ d e, s d e → s (d.comp d) (e.comp e))
    (huniq : ∀ d d' e, s d e → s d' e → d = d') :
    TrivialIdempotents s ↔ ∀ (e : V →ₗ[K] V), (∃ d, s d e) →
      (∀ x, e (e x) = e x) → e = 0 ∨ e = LinearMap.id := by
  constructor
  · intro ht e ⟨d,h⟩ he
    have hcomp := hsq d e h
    have hh : e.comp e = e := LinearMap.ext he
    rw [hh] at hcomp
    exact (ht d e h (LinearMap.congr_fun (huniq _ _ e hcomp h)) he).imp And.right And.right
  · intro ht d e h _ he
    rcases ht e ⟨d,h⟩ he with rfl | rfl
    · exact Or.inl ⟨huniq _ _ _ h hzero,rfl⟩
    · exact Or.inr ⟨huniq _ _ _ h hid,rfl⟩

variable (φ : L →ₗ[K] K) (f : V →ₗ[K] W) (hφ : φ ≠ 0)
  (hf : Function.Surjective (f.liftBaseChange L))

include hf in
private theorem lift_square_uniq (d d' : W →ₗ[L] W) (e : V →ₗ[K] V)
    (hd : ∀ x, d (f x) = f (e x)) (hd' : ∀ x, d' (f x) = f (e x)) : d = d' := by
  have h := linearized_square f f e d (LinearMap.ext hd)
  have h' := linearized_square f f e d' (LinearMap.ext hd')
  ext w
  obtain ⟨z,rfl⟩ := hf w
  exact LinearMap.congr_fun (h.trans h'.symm) z

include hφ in
private theorem kernel_square_uniq
    (d d' : ↥(LinearMap.ker (f.liftBaseChange L)) →ₗ[L] ↥(LinearMap.ker (f.liftBaseChange L)))
    (e : V →ₗ[K] V)
    (hd : ∀ x, e (extensionSink φ f x) = extensionSink φ f (d x))
    (hd' : ∀ x, e (extensionSink φ f x) = extensionSink φ f (d' x)) : d = d' := by
  have h := extension_reflected_square φ f f hφ ⟨(d,e),hd⟩
  have h' := extension_reflected_square φ f f hφ ⟨(d',e),hd'⟩
  apply LinearMap.ext
  intro x
  exact Subtype.ext (LinearMap.congr_fun (h.symm.trans h') x)

include hφ hf in
theorem extension_reflection_idempotents :
    TrivialIdempotents (K := K) (L := L) (V := V) (W := W) (fun d e ↦ ∀ x, d (f x) = f (e x)) ↔
      TrivialIdempotents (W := ↥(LinearMap.ker (f.liftBaseChange L))) (K := K) (L := L)
        (fun d e ↦ ∀ x, e (extensionSink φ f x) = extensionSink φ f (d x)) := by
  let g := extensionSink φ f
  rw [detect_at_vertex _ (fun x ↦ (map_zero f).symm) (fun _ ↦ rfl)
    (fun d e h x ↦ (congrArg d (h x)).trans (h (e x))) (lift_square_uniq f hf)]
  rw [detect_at_vertex _ (fun x ↦ (map_zero g).symm) (fun _ ↦ rfl)
    (fun d e h x ↦ (congrArg e (h x)).trans (h (d x))) (kernel_square_uniq φ f hφ)]
  constructor
  · intro ht e ⟨d,h⟩ he
    let p : ExtensionReflectedHom φ f f := ⟨(d,e),h⟩
    let q := extensionUnreflectHom φ f f hφ hf p
    exact ht e ⟨q.1.1,q.property⟩ he
  · intro ht e ⟨d,h⟩ he
    let p : ForwardHom K L f f := ⟨(d,e),h⟩
    let q := extensionReflectHom φ f f p
    exact ht e ⟨q.1.1,q.property⟩ he

include hφ hf in
theorem extension_reflection_indecomp_iff :
    ForwardIndecomp K L f ↔
      ReverseIndecomp K L (V := V) (W := ↥(LinearMap.ker (f.liftBaseChange L))) (extensionSink φ f) := by
  rw [forward_indecomp_end, reverse_indecomp_end, extension_reflection_idempotents φ f hφ hf]
  apply and_congr_left
  intro _
  by_cases hv : Nontrivial V
  · simp [hv]
  · have : Subsingleton V := (not_nontrivial_iff_subsingleton).mp hv
    have : Subsingleton (L ⊗[K] V) := inferInstance
    have : Subsingleton W := hf.subsingleton
    simp [hv, not_nontrivial]

end ValuedReflection

end
