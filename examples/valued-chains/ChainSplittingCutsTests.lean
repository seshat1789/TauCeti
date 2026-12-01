import ChainSplittingCuts

namespace TerminalFlags
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

/-- At the single ordinary vertex the empty and full image cut models are nonisomorphic. -/
example : ¬ Nonempty (RawIso L (cutChain K L (m := 1) ⟨0,0⟩) (cutChain K L (m := 1) ⟨1,1⟩)) := by
  intro h
  have he := (cutChain_iso_iff K L _ _).1 h
  exact (by decide : (⟨0,0⟩ : Cuts 1) ≠ ⟨1,1⟩) he

/-- With no ordinary vertices the only cut gives the terminal simple. -/
example : ∃! c : Cuts 0, Nonempty (RawIso L (cutChain K L (m := 0) ⟨0,0⟩) (cutChain K L c)) :=
  existsUnique_cutChain K L _ (cutChain_indecomp K L _)

end TerminalFlags
