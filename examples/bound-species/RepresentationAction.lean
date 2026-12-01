import TensorArrowIdeal

/-!
# Actions and intertwining maps for a relative tensor algebra

An action on a fixed vector space is determined by the action of the coefficient algebra
and compatible arrow operators. A linear map intertwines two actions precisely when it
intertwines their coefficient operators and their arrow operators.
-/
namespace SpeciesTensor
open MulOpposite

variable {K S V : Type*} [Field K] [Ring S] [_root_.Algebra K S] [AddCommGroup V]
  [Module K V] [Module S V] [Module Sᵐᵒᵖ V]
variable {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Generator data for a representation of a relative tensor algebra on a fixed space. -/
@[ext] structure GeneratorAction (K S V M : Type*) [Field K] [Ring S] [_root_.Algebra K S]
    [AddCommGroup V] [Module K V] [Module S V] [Module Sᵐᵒᵖ V] [AddCommGroup M] [Module K M] where
  coefficients : S →ₐ[K] Module.End K M
  arrows : V →ₗ[K] Module.End K M
  left_action : ∀ s v, arrows (s • v) = coefficients s * arrows v
  right_action : ∀ s v, arrows (op s • v) = arrows v * coefficients s

namespace GeneratorAction

def realize (a : GeneratorAction K S V M) : Algebra K S V →ₐ[K] Module.End K M :=
  lift a.coefficients a.arrows a.left_action a.right_action

def restrict (f : Algebra K S V →ₐ[K] Module.End K M) : GeneratorAction K S V M where
  coefficients := f.comp (base K S V)
  arrows := f.toLinearMap.comp (arrow K S V)
  left_action s v := by simp [arrow_left]
  right_action s v := by simp [arrow_right]

/-- Restriction to generators and extension by the tensor universal property are inverse. -/
def representationEquiv : (Algebra K S V →ₐ[K] Module.End K M) ≃ GeneratorAction K S V M where
  toFun := restrict
  invFun := realize
  left_inv f := by apply hom_ext <;> intro x <;> simp [realize, restrict]
  right_inv a := by
    apply GeneratorAction.ext
    · ext x w
      simp [realize, restrict]
    · ext x w
      simp [realize, restrict]

end GeneratorAction

/-- Any subalgebra containing the two kinds of generators contains every element. -/
theorem mem_of_generators (U : Subalgebra K (Algebra K S V))
    (hs : ∀ s, base K S V s ∈ U) (hv : ∀ v, arrow K S V v ∈ U) (x : Algebra K S V) : x ∈ U := by
  let c : S →ₐ[K] U := (base K S V).codRestrict U hs
  let a : V →ₗ[K] U := (arrow K S V).codRestrict U.toSubmodule hv
  let g : Algebra K S V →ₐ[K] U := lift (B := U) c a
    (fun s v ↦ Subtype.ext (arrow_left K S V s v)) (fun s v ↦ Subtype.ext (arrow_right K S V s v))
  have hg : U.val.comp g = AlgHom.id K _ := by
    apply hom_ext <;> intro y <;> simp [g,c,a]
    rfl
  have hx : (g x : Algebra K S V) = x := AlgHom.congr_fun hg x
  rw [← hx]
  exact (g x).property

/-- A map of the underlying vector spaces intertwines all operators if it does so on
the coefficient algebra and on each arrow. -/
theorem intertwines_iff_generators (F : Algebra K S V →ₐ[K] Module.End K M)
    (G : Algebra K S V →ₐ[K] Module.End K N) (f : M →ₗ[K] N) :
    (∀ x m, f (F x m) = G x (f m)) ↔
      (∀ s m, f (F (base K S V s) m) = G (base K S V s) (f m)) ∧
      (∀ v m, f (F (arrow K S V v) m) = G (arrow K S V v) (f m)) := by
  refine ⟨fun h ↦ ⟨fun _ ↦ h _,fun _ ↦ h _⟩,fun ⟨hs,hv⟩ ↦ ?_⟩
  let U : Subalgebra K (Algebra K S V) :=
    { carrier := {x | ∀ m, f (F x m) = G x (f m)}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := by intro x y hx hy m; simp_all
      mul_mem' := by intro x y hx hy m; simp only [map_mul, mul_apply_eq_comp]; rw [hx,hy]
      algebraMap_mem' := by intro k m; simp }
  exact fun x ↦ mem_of_generators U hs hv x

#print axioms GeneratorAction.representationEquiv
#print axioms intertwines_iff_generators
end SpeciesTensor
