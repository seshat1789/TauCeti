import ChainSplittingValued
import QuadraticFlagClassification

namespace TerminalFlags.RawChain
open LinearMap Module
variable {K L T : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup T]
  [Module K T] [Module L T] [IsScalarTower K L T] [Nontrivial T]
  {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (g : RawChain K T V)

/-- With nonzero terminal vertex, endomorphism idempotents of an injective chain are
exactly the extension-field-linear idempotents preserving its image flag. -/
theorem valuedIndecomp_iff_injective_flag : g.ValuedIndecomp L ↔
    (∀ i, Function.Injective (g.into i)) ∧ FlagIndecomposable (L := L) (fun i ↦ range (g.into i)) := by
  constructor
  · intro hg
    have hi := g.injective_of_valuedIndecomp L hg
    refine ⟨hi,fun a ha hr ↦ ?_⟩
    let e i := LinearEquiv.ofInjective (g.into i) (hi i)
    let p (i) := (e i).symm.toLinearMap.comp (((a.restrictScalars K).restrict (fun x hx ↦ hr i x hx)).comp (e i).toLinearMap)
    have comm (i) (x : V i) : g.into i (p i x) = a (g.into i x) := by
      exact congrArg Subtype.val ((e i).apply_symm_apply _)
    apply (hg.2 a p ha _ comm _).imp And.left And.left
    · intro i x
      exact hi i (by rw [comm,comm,ha])
    · intro i j h x
      apply hi j
      rw [g.compat,comm,comm,g.compat]
  · rintro ⟨hi,hflag⟩
    refine ⟨Or.inl inferInstance,fun a p ha _ hc _ ↦ ?_⟩
    have hr : ∀ i x, x ∈ range (g.into i) → a x ∈ range (g.into i) := by
      rintro i _ ⟨x,rfl⟩
      exact ⟨p i x,hc i x⟩
    rcases hflag a ha hr with h | h
    · exact Or.inl ⟨h,fun i ↦ LinearMap.ext fun x ↦ hi i (by rw [hc,h]; simp)⟩
    · exact Or.inr ⟨h,fun i ↦ LinearMap.ext fun x ↦ hi i (by rw [hc,h]; rfl)⟩

/-- For an arbitrary finite equioriented chain over a quadratic extension, a nonzero
terminal vertex yields an indecomposable precisely for injective terminal composites
and extension-field terminal dimension one. -/
theorem valuedIndecomp_iff [Algebra.IsQuadraticExtension K L] [FiniteDimensional L T] :
    g.ValuedIndecomp L ↔ (∀ i, Function.Injective (g.into i)) ∧ finrank L T = 1 := by
  rw [g.valuedIndecomp_iff_injective_flag, quadratic_flag_indecomposable_iff]
  intro i j h x hx
  exact (g.inc h ⟨x,hx⟩).property

#print axioms valuedIndecomp_iff
end TerminalFlags.RawChain
