import ForkZero
import ForkModels

/-!
# Nine indecomposable forks for the quadratic three-vertex species

The three zero-terminal models are the ordinary intervals on the middle and sink.
The six nonzero-terminal models have one extension-field line, middle dimension
at most two, and sink dimension at most the middle dimension.
-/
namespace ValuedFork
open TerminalFlags
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
universe v
variable {A B : Type v} {T : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
 [AddCommGroup T] [Module K T] [Module L T]

abbrev ForkShape := IntervalEnds 2 ⊕ DimPair

def Matches (f : B →ₗ[K] A) (t : B →ₗ[K] T) : ForkShape → Prop
  | .inl ab => Nonempty (ForkIso L f t (edge (ordinaryChain K L ab)) ((ordinaryChain K L ab).into 0))
  | .inr d => Nonempty (ForkIso L f t (modelLeft K L d) (modelRight K L d))

/-- Every indecomposable fork is isomorphic to exactly one of the nine actual models. -/
theorem existsUnique_forkShape [IsScalarTower K L T] [FiniteDimensional L T]
    (f : B →ₗ[K] A) (t : B →ₗ[K] T) (hi : ForkIndecomp L f t) :
    ∃! s : ForkShape, Matches K L f t s := by
  rcases subsingleton_or_nontrivial T with hT | hT
  · obtain ⟨ab,h,hu⟩ := existsUnique_zero f t hi
    refine ⟨.inl ab,h,?_⟩
    rintro (cd | d) hh
    · exact congrArg Sum.inl (hu cd hh)
    · obtain ⟨e⟩ := hh
      have := e.term.surjective.subsingleton
      exact (not_nontrivial L inferInstance).elim
  · obtain ⟨d,h,hu⟩ := existsUnique_nonzero K L f t hi
    refine ⟨.inr d,h,?_⟩
    rintro (cd | c) hh
    · obtain ⟨e⟩ := hh
      have := e.term.injective.subsingleton
      exact (not_nontrivial T hT).elim
    · exact congrArg Sum.inr (hu c hh)

/-- Each index is realized by the stated indecomposable model. -/
theorem forkShape_realized (s : ForkShape) : match s with
    | .inl ab => ForkIndecomp L (edge (ordinaryChain K L ab)) ((ordinaryChain K L ab).into 0) ∧
        Matches K L (edge (ordinaryChain K L ab)) ((ordinaryChain K L ab).into 0) s
    | .inr d => ForkIndecomp L (modelLeft K L d) (modelRight K L d) ∧
        Matches K L (modelLeft K L d) (modelRight K L d) s := by
  cases s with
  | inl ab =>
    exact ⟨(zero_raw_iff _).2 (ordinaryChain_indecomp K L ab),
      ⟨⟨LinearEquiv.refl _ _,LinearEquiv.refl _ _,LinearEquiv.refl _ _,fun _ ↦ rfl,fun _ ↦ rfl⟩⟩⟩
  | inr d =>
    exact ⟨model_indecomp K L d,
      ⟨⟨LinearEquiv.refl _ _,LinearEquiv.refl _ _,LinearEquiv.refl _ _,fun _ ↦ rfl,fun _ ↦ rfl⟩⟩⟩

theorem nine_fork_classes : Fintype.card ForkShape = 9 := by decide
theorem three_zero_classes : Fintype.card (IntervalEnds 2) = 3 := by decide
theorem six_nonzero_classes : Fintype.card DimPair = 6 := by decide

#print axioms existsUnique_forkShape
#print axioms forkShape_realized
#print axioms nine_fork_classes
end ValuedFork
