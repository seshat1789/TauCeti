import ColumnCuts

namespace TerminalChainAlgebra
open TerminalFlags Module
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

/-- With no ordinary vertices the only corner is one-dimensional over L. -/
example (c : Cuts 0) :
    finrank L (corner K L 0 ((cutShape K L c).Carrier K L) (Fin.last 0)) = 1 := by
  rw [(cutTerminalEquiv K L c).finrank_eq, finrank_self]

/-- For a two-arrow cut model, each ordinary matrix corner has exactly the prescribed
base-field dimension. -/
example (c : Cuts 2) (i : Fin 2) :
    finrank K (corner K L 2 ((cutShape K L c).Carrier K L) i.castSucc) =
      ((profileEquivCuts.symm c).1 i : ℕ) := by
  obtain ⟨e⟩ := cutModule_iso K L c
  exact (e.node i).finrank_eq.trans (cutSpace_finrank K L c i)

/-- The path jumping directly from ordinary vertex zero to the terminal vertex transports
the surviving scalar unchanged. -/
example (c : Cuts 2) (x : corner K L 2 ((cutShape K L c).Carrier K L) 0) :
    (cornerMap K L 2 _ (Fin.le_last (0 : Vertex 2)) x).val.val (Fin.last 2) = x.val.val 0 := by
  rw [ColumnShape.cornerMap_value]
  simp [cutShape]

end TerminalChainAlgebra
