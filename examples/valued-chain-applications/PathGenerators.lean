import CornerDecomposition

/-!
# Testing linearity on the generators of the chain algebra

Ordinary paths and terminal scalar multiplication determine the entire matrix
action on every left module. The argument works for arbitrary field extensions.
-/
namespace TerminalChainAlgebra
variable (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ)
local notation "last" => Fin.last n

private def piece (A : Ring K L n) (i j : Vertex n) : Ring K L n :=
  if h : j ≤ i then entry K L n i j h (A.val i j) (A.property.2 i j) else 0

private theorem piece_val (A : Ring K L n) (i j : Vertex n) :
    (piece K L n A i j).val = Matrix.single i j (A.val i j) := by
  by_cases h : j ≤ i
  · simp [piece,h,entry]
  · simp [piece,h,A.property.1 i j (lt_of_not_ge h)]

theorem sum_path_entries (A : Ring K L n) :
    (∑ i, ∑ j, piece K L n A i j) = A := by
  apply Subtype.ext
  change (pathAlgebra K L n).val (∑ i, ∑ j, piece K L n A i j) = A.val
  simp only [map_sum]
  change (∑ i, ∑ j, (piece K L n A i j).val) = A.val
  simp only [piece_val]
  exact (Matrix.matrix_eq_sum_single A.val).symm

private theorem ordinary_entry {i j : Vertex n} (h : j ≤ i) (r : K)
    (hr : i ≠ last → algebraMap K L r ∈ (⊥ : Subalgebra K L)) :
    entry K L n i j h (algebraMap K L r) hr = r • unitPath K L n h := by
  apply Subtype.ext
  change Matrix.single i j (algebraMap K L r) = r • Matrix.single i j (1 : L)
  rw [Matrix.smul_single,Algebra.smul_def,mul_one]

private theorem terminal_entry {j : Vertex n} (h : j ≤ last) (c : L) :
    entry K L n last j h c (by simp) =
      terminalScalar K L n c * unitPath K L n h := by
  apply Subtype.ext
  change Matrix.single last j c = Matrix.single last last c * Matrix.single last j 1
  rw [Matrix.single_mul_single_same,mul_one]

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [Module K M] [Module K N] [Module (Ring K L n) M] [Module (Ring K L n) N]
  [IsScalarTower K (Ring K L n) M] [IsScalarTower K (Ring K L n) N]

theorem commute_all (F : M →ₗ[K] N)
    (hp : ∀ {i j : Vertex n} (h : i ≤ j) (x : M), F (unitPath K L n h • x) = unitPath K L n h • F x)
    (ht : ∀ (c : L) (x : M), F (terminalScalar K L n c • x) = terminalScalar K L n c • F x)
    (A : Ring K L n) (x : M) : F (A • x) = A • F x := by
  have on_piece (i j : Vertex n) :
      F (piece K L n A i j • x) = piece K L n A i j • F x := by
    by_cases h : j ≤ i
    · rw [piece,dite_eq_left h]
      by_cases hi : i = last
      · subst i
        rw [terminal_entry,mul_smul,mul_smul,ht,hp]
      · obtain ⟨r,hr⟩ : ∃ r : K, algebraMap K L r = A.val i j := A.property.2 i j hi
        have he : entry K L n i j h (A.val i j) (A.property.2 i j) =
            r • unitPath K L n h := by
          simpa only [hr] using ordinary_entry K L n h r (fun _ ↦ Subalgebra.algebraMap_mem _ _)
        rw [he,smul_assoc,smul_assoc,F.map_smul,hp]
    · simp [piece,h]
  conv_lhs => rw [← sum_path_entries K L n A]
  conv_rhs => rw [← sum_path_entries K L n A]
  simp only [Finset.sum_smul,map_sum,on_piece]

#print axioms commute_all
end TerminalChainAlgebra
