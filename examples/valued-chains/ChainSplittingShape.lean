import ChainSplittingCuts
import OrdinaryIntervalsModel

/-!
# Classification of indecomposable equioriented quadratic species chains

A finite chain is specified by its ordinary base-field vertices and its terminal
extension-field vertex. Each indecomposable is isomorphic to exactly one actual
representation from the ordinary interval and terminal cut families.
-/
namespace TerminalFlags
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  {m : ℕ}

private abbrev EndShape (m : ℕ) := (b : Fin m) × Fin (b.val+1)
private def ends : EndShape m ≃ IntervalEnds m where
  toFun := fun ⟨b,a⟩ ↦ ⟨(⟨a.val, lt_of_le_of_lt (Nat.le_of_lt_succ a.isLt) b.isLt⟩,b),Nat.le_of_lt_succ a.isLt⟩
  invFun := fun ⟨⟨a,b⟩,h⟩ ↦ ⟨b,⟨a.val,Nat.lt_succ_of_le h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {T : Type*} [AddCommGroup T] [Module K T] [Module L T] {V : Fin m → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Isomorphism to the actual model indexed by an ordinary interval or two terminal cuts. -/
def Represents (g : RawChain K T V) : ChainShape m → Prop
  | .inl ab => Nonempty (RawIso L g (ordinaryChain K L (ends ab)))
  | .inr c => Nonempty (RawIso L g (cutChain K L c))

/-- The two families jointly classify indecomposable chains up to isomorphism. -/
theorem existsUnique_chainShape [IsScalarTower K L T] [FiniteDimensional L T]
    (g : RawChain K T V) (hg : g.ValuedIndecomp L) :
    ∃! s : ChainShape m, Represents K L g s := by
  rcases subsingleton_or_nontrivial T with hT | hT
  · obtain ⟨ab,h,hu⟩ := existsUnique_ordinaryChain K L g hg
    refine ⟨.inl (ends.symm ab),by rcases ab with ⟨⟨a,b⟩,hab⟩; exact h,?_⟩
    rintro (cd | c) hh
    · exact congrArg Sum.inl (ends.symm_apply_eq.mpr (hu (ends cd) hh).symm).symm
    · obtain ⟨e⟩ := hh
      have he := e.terminal.surjective.subsingleton
      exact (not_nontrivial L inferInstance).elim
  · obtain ⟨c,h,hu⟩ := existsUnique_cutChain K L g hg
    refine ⟨.inr c,h,?_⟩
    rintro (ab | d) hh
    · obtain ⟨e⟩ := hh
      have he := e.terminal.injective.subsingleton
      exact (not_nontrivial T hT).elim
    · exact congrArg Sum.inr (hu d hh)

/-- Every index supplies an indecomposable representative in the corresponding model family. -/
theorem chainShape_realized (s : ChainShape m) : match s with
    | .inl ab => (ordinaryChain K L (ends ab)).ValuedIndecomp L ∧ Represents K L (ordinaryChain K L (ends ab)) s
    | .inr c => (cutChain K L c).ValuedIndecomp L ∧ Represents K L (cutChain K L c) s := by
  cases s with
  | inl ab => exact ⟨ordinaryChain_indecomp K L _, (ordinaryChain_iso_iff K L _ _).2 rfl⟩
  | inr c => exact ⟨cutChain_indecomp K L _, (cutChain_iso_iff K L _ _).2 rfl⟩

#print axioms existsUnique_chainShape
#print axioms chainShape_realized
end TerminalFlags
