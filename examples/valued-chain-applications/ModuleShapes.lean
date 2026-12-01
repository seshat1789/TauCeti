import CornerIndecomposable
import ColumnOrdinary
import ColumnCuts
import RawIsoTransport
import ChainSplittingShape

namespace TerminalChainAlgebra
open TerminalFlags
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  {n : ℕ}

private def intervalEnds (q : (b : Fin n) × Fin (b.val+1)) : IntervalEnds n :=
  ⟨(⟨q.2.val,lt_of_le_of_lt (Nat.le_of_lt_succ q.2.isLt) q.1.isLt⟩,q.1), Nat.le_of_lt_succ q.2.isLt⟩

/-- An actual column module over the finite chain path algebra for each classified shape. -/
noncomputable def modelColumn (s : ChainShape n) : ColumnShape K L n :=
  match s with
  | .inl ab => ordinaryShape K L (intervalEnds ab)
  | .inr c => cutShape K L c

abbrev ShapeModule (s : ChainShape n) := (modelColumn K L s).Carrier

instance shapeFinite (s : ChainShape n) : FiniteDimensional K (ShapeModule K L s) := by
  change Module.Finite K ↥(Submodule.pi Set.univ (modelColumn K L s).row)
  infer_instance

theorem shapeIndecomp (s : ChainShape n) :
    TauCeti.IsIndecomposableModule (Ring K L n) (ShapeModule K L s) := by
  apply (indecomposable_iff K L n _).2
  cases s with
  | inl ab =>
    exact (ordinaryModule_iso K L (intervalEnds ab)).some.indecomp_of_iso
      (ordinaryChain_indecomp K L _)
  | inr c => exact (cutModule_iso K L c).some.indecomp_of_iso (cutChain_indecomp K L c)

variable (M : Type*) [AddCommGroup M] [Module (Ring K L n) M] [Module K M] [IsScalarTower K (Ring K L n) M]

theorem moduleEquiv_iff_represents (s : ChainShape n) :
    Nonempty (M ≃ₗ[Ring K L n] ShapeModule K L s) ↔ Represents K L (moduleChain K L n M) s := by
  rw [← nonempty_rawIso_iff K L n]
  cases s with
  | inl ab =>
    let e := (ordinaryModule_iso K L (intervalEnds ab)).some
    exact ⟨fun ⟨h⟩ ↦ ⟨h.compIso e⟩,fun ⟨h⟩ ↦ ⟨h.compIso e.inverse⟩⟩
  | inr c =>
    let e := (cutModule_iso K L c).some
    exact ⟨fun ⟨h⟩ ↦ ⟨h.compIso e⟩,fun ⟨h⟩ ↦ ⟨h.compIso e.inverse⟩⟩

/-- Every finite-dimensional indecomposable left module is isomorphic to exactly one actual
shape module. The quadratic extension may be inseparable. -/
theorem existsUnique_shapeModule [FiniteDimensional K M] (h : TauCeti.IsIndecomposableModule (Ring K L n) M) :
    ∃! s : ChainShape n, Nonempty (M ≃ₗ[Ring K L n] ShapeModule K L s) := by
  obtain ⟨s,hs,hu⟩ := existsUnique_chainShape K L (moduleChain K L n M) ((indecomposable_iff K L n M).1 h)
  exact ⟨s,(moduleEquiv_iff_represents K L M s).2 hs,fun t ht ↦ hu t ((moduleEquiv_iff_represents K L M t).1 ht)⟩

/-- The representatives are pairwise nonisomorphic unless their shapes coincide. -/
theorem shapeModule_iso_iff (s t : ChainShape n) :
    Nonempty (ShapeModule K L s ≃ₗ[Ring K L n] ShapeModule K L t) ↔ s = t := by
  constructor
  · intro h
    obtain ⟨u,_,hu⟩ := existsUnique_shapeModule K L (ShapeModule K L s) (shapeIndecomp K L s)
    exact (hu s ⟨LinearEquiv.refl _ _⟩).trans (hu t h).symm
  · rintro rfl
    exact ⟨LinearEquiv.refl _ _⟩

#print axioms existsUnique_shapeModule
#print axioms shapeModule_iso_iff
end TerminalChainAlgebra

