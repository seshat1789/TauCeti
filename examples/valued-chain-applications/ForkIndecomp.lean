import ForkReflection
namespace ValuedFork
open LinearMap
variable {K L : Type*} [Field K] [Field L] {A B T : Type*}
 [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
 [AddCommGroup T] [Module K T] [Module L T]

def Idem {R E : Type*} [Field R] [AddCommGroup E] [Module R E] (p : E →ₗ[R] E) := ∀ x, p (p x) = p x
def Whole {R E : Type*} [Field R] [AddCommGroup E] [Module R E] (p : E →ₗ[R] E) (b : Bool) :=
  if b then p = LinearMap.id else p = 0

def ForkIndecomp (L : Type*) [Field L] [Module L T] (f : B →ₗ[K] A) (t : B →ₗ[K] T) :=
  (Nontrivial A ∨ Nontrivial B ∨ Nontrivial T) ∧
  ∀ z : ForkHom L f t f t, Idem z.val.1 → Idem z.val.2.1 → Idem z.val.2.2 →
    ∃ b, Whole z.val.1 b ∧ Whole z.val.2.1 b ∧ Whole z.val.2.2 b

def ChainIndecomp (L : Type*) [Field L] [Module L T] (i : A →ₗ[K] B) (t : B →ₗ[K] T) :=
  (Nontrivial A ∨ Nontrivial B ∨ Nontrivial T) ∧
  ∀ z : ChainHom L i t i t, Idem z.val.1 → Idem z.val.2.1 → Idem z.val.2.2 →
    ∃ b, Whole z.val.1 b ∧ Whole z.val.2.1 b ∧ Whole z.val.2.2 b

private theorem target_idem (f : B →ₗ[K] A) (t : B →ₗ[K] T) (hf : Function.Surjective f)
    (z : ForkHom L f t f t) (h : Idem z.val.2.1) : Idem z.val.1 := by
  intro a
  obtain ⟨x,rfl⟩ := hf a
  rw [z.property.1,z.property.1,h]

private theorem kernel_idem (f : B →ₗ[K] A) (t : B →ₗ[K] T)
    (z : ChainHom L (ker f).subtype t (ker f).subtype t) (h : Idem z.val.2.1) : Idem z.val.1 := by
  intro x
  apply Subtype.ext
  exact ((z.property.1 _).symm.trans ((congrArg z.val.2.1 (z.property.1 x).symm).trans
    ((h x).trans (z.property.1 x))))

private theorem target_whole (f : B →ₗ[K] A) (t : B →ₗ[K] T) (hf : Function.Surjective f)
    (z : ForkHom L f t f t) (b : Bool) (h : Whole z.val.2.1 b) : Whole z.val.1 b := by
  cases b <;> simp only [Whole,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
    apply LinearMap.ext <;> intro a <;> obtain ⟨x,rfl⟩ := hf a <;> simp [z.property.1,h]

private theorem kernel_whole (f : B →ₗ[K] A) (t : B →ₗ[K] T)
    (z : ChainHom L (ker f).subtype t (ker f).subtype t) (b : Bool) (h : Whole z.val.2.1 b) : Whole z.val.1 b := by
  cases b <;> simp only [Whole,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
    apply LinearMap.ext <;> intro x <;> apply Subtype.ext <;>
    simpa [h] using (z.property.1 x).symm

/-- The nonzero idempotent-indecomposable condition is preserved and reflected on
surjective ordinary sink arrows, retaining the terminal field action. -/
theorem reflect_indecomp_iff (f : B →ₗ[K] A) (t : B →ₗ[K] T) (hf : Function.Surjective f) :
    ForkIndecomp L f t ↔ ChainIndecomp L (ker f).subtype t := by
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨?_,fun z _ hm ht ↦ ?_⟩
    · rcases hn with ha | hb | ht
      · exact Or.inr (Or.inl hf.nontrivial)
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr ht)
    · let y := (homEquiv f t f t hf).symm z
      obtain ⟨b,_,hb,ht'⟩ := h y (target_idem f t hf y hm) hm ht
      exact ⟨b,kernel_whole f t z b hb,hb,ht'⟩
  · rintro ⟨hn,h⟩
    refine ⟨?_,fun z _ hm ht ↦ ?_⟩
    · rcases hn with ha | hb | ht
      · exact Or.inr (Or.inl (Subtype.val_injective (p := fun x ↦ x ∈ ker f)).nontrivial)
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr ht)
    · let y := reflectHom f t f t z
      obtain ⟨b,_,hb,ht'⟩ := h y (kernel_idem f t y hm) hm ht
      exact ⟨b,target_whole f t hf z b hb,hb,ht'⟩

#print axioms reflect_indecomp_iff
end ValuedFork
