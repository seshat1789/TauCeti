import ForkClassification

namespace ValuedFork
open LinearMap Module
variable {K L : Type*} [Field K] [Field L] {A B T : Type*}
 [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
 [AddCommGroup T] [Module K T] [Module L T]

/-- An indecomposable whose ordinary sink map is not surjective is concentrated
entirely at that sink. This conclusion needs no finiteness assumption. -/
theorem surjective_or_sink_supported (f : B →ₗ[K] A) (t : B →ₗ[K] T) (hi : ForkIndecomp L f t) :
    Function.Surjective f ∨ (Subsingleton B ∧ Subsingleton T) := by
  obtain ⟨r,hr⟩ := (range f).subtype.exists_leftInverse_of_injective (range f).ker_subtype
  let p := (range f).subtype.comp r
  have fixes (x : range f) : p x = x := congrArg Subtype.val (LinearMap.congr_fun hr x)
  let z : ForkHom L f t f t := ⟨(p,LinearMap.id,LinearMap.id),fun x ↦ fixes ((f.rangeRestrict) x),fun _ ↦ rfl⟩
  obtain ⟨b,hp,hB,hT⟩ := hi.2 z (fun x ↦ fixes (r x)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  cases b
  · right
    exact ⟨⟨fun x y ↦ (LinearMap.congr_fun (show (LinearMap.id : B →ₗ[K] B) = 0 from hB) x).trans (LinearMap.congr_fun hB y).symm⟩,
      ⟨fun x y ↦ (LinearMap.congr_fun (show (LinearMap.id : T →ₗ[L] T) = 0 from hT) x).trans (LinearMap.congr_fun hT y).symm⟩⟩
  · left
    intro x
    have eq : p x = x := LinearMap.congr_fun (show p = LinearMap.id from hp) x
    exact eq ▸ (r x).property

/-- For nonzero terminal space the complete orientation-specific criterion has no
surjectivity assumption; surjectivity is part of the conclusion. -/
theorem fork_indecomp_iff [Algebra K L] [IsScalarTower K L T] [Algebra.IsQuadraticExtension K L]
    [FiniteDimensional L T] [Nontrivial T] (f : B →ₗ[K] A) (t : B →ₗ[K] T) :
    ForkIndecomp L f t ↔ Function.Surjective f ∧ Function.Injective t ∧ finrank L T = 1 := by
  constructor
  · intro h
    obtain hf | ⟨_,hs⟩ := surjective_or_sink_supported f t h
    · exact ⟨hf,(fork_classification f t hf).1 h⟩
    · exact (not_nontrivial T inferInstance).elim
  · rintro ⟨hf,h⟩
    exact (fork_classification f t hf).2 h

#print axioms fork_indecomp_iff
end ValuedFork
