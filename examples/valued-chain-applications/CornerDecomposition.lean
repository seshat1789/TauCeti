import ModuleCorners

namespace TerminalChainAlgebra
variable (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ)

theorem diagonal_sum : (∑ i : Vertex n, unitPath K L n (le_refl i)) = 1 := by
  apply Subtype.ext
  change (pathAlgebra K L n).val (∑ i : Vertex n, unitPath K L n (le_refl i)) = 1
  rw [map_sum]
  exact Matrix.sum_single_one

theorem diagonal_orthogonal {i j : Vertex n} (h : i ≠ j) :
    unitPath K L n (le_refl i) * unitPath K L n (le_refl j) = 0 := by
  apply Subtype.ext
  exact Matrix.single_mul_single_of_ne _ _ _ _ h _

variable (M : Type*) [AddCommGroup M] [Module (Ring K L n) M] [Module K M]
  [IsScalarTower K (Ring K L n) M]

/-- Every element of the original left module is recovered uniquely as the sum of its diagonal
components. This applies to infinite-dimensional modules as well. -/
noncomputable def cornerDecomposition : M ≃ₗ[K] ((i : Vertex n) → corner K L n M i) where
  toFun x i := ⟨unitPath K L n (le_refl i) • x, by
    change unitPath K L n (le_refl i) • (unitPath K L n (le_refl i) • x) = _
    rw [← mul_smul,unitPath_comp]⟩
  invFun v := ∑ i, (v i : M)
  left_inv x := by
    change (∑ i : Vertex n, unitPath K L n (le_refl i) • x) = x
    rw [← Finset.sum_smul,diagonal_sum,one_smul]
  right_inv v := by
    funext j
    apply Subtype.ext
    change unitPath K L n (le_refl j) • (∑ i, (v i : M)) = (v j : M)
    rw [Finset.smul_sum, Finset.sum_eq_single j]
    · exact (v j).property
    · intro i _ h
      conv_lhs => arg 2; rw [← (v i).property]
      rw [← mul_smul,diagonal_orthogonal K L n h.symm,zero_smul]
    · simp
  map_add' x y := by funext i; exact Subtype.ext (smul_add _ _ _)
  map_smul' c x := by funext i; exact Subtype.ext ((Algebra.lsmul K K M _).map_smul c x)

/-- A finite-dimensional module has finite spaces at all ordinary and terminal vertices. -/
instance finiteTerminal [FiniteDimensional K M] : FiniteDimensional L (corner K L n M (Fin.last n)) :=
  Module.Finite.of_restrictScalars_finite K L _

#print axioms cornerDecomposition
end TerminalChainAlgebra
