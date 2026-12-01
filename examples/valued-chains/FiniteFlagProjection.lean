import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A common rank-one projection preserving a finite flag

For quadratic extensions it suffices to find a linear coordinate which takes
base-field values on a single subspace. Apply this to the last member of the
flag that fails to contain the entire chosen field line.
-/
namespace TerminalFlags
open Module Submodule
variable {K L W : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup W]
  [Module L W] [Module K W] [IsScalarTower K L W] {n : ℕ}

/-- Local separation by a field-linear coordinate which is base-field-valued on U. -/
def SeparatesSubspaces (K L W : Type*) [Field K] [Field L] [Algebra K L] [AddCommGroup W]
    [Module L W] [Module K W] : Prop :=
  ∀ (U : Submodule K W) (x : W), x ∈ U → (¬ ∀ c : L, c • x ∈ U) →
    ∃ f : W →ₗ[L] L, f x = 1 ∧ ∀ z ∈ U, ∃ k : K, f z = algebraMap K L k

private theorem first_vector [Nontrivial W] (F : Fin n → Submodule K W) (hm : Monotone F) :
    ∃ x : W, x ≠ 0 ∧ ∀ i, F i ≠ ⊥ → x ∈ F i := by
  classical
  let t := Finset.univ.filter fun i ↦ F i ≠ ⊥
  by_cases ht : t.Nonempty
  · let i := t.min' ht
    have hi : F i ≠ ⊥ := (Finset.mem_filter.mp (t.min'_mem ht)).2
    obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    refine ⟨x,h0,fun j hj ↦ ?_⟩
    have hmin : i ≤ j := t.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    exact hm hmin hx
  · obtain ⟨x,hx⟩ := exists_ne (0 : W)
    exact ⟨x,hx,fun j hj ↦ (ht ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩).elim⟩

/-- A nonzero terminal space has a field line and projection onto it preserving
every subspace in the flag. The scalar map and vector are given explicitly. -/
theorem exists_flag_projection [Nontrivial W] (sep : SeparatesSubspaces K L W)
    (F : Fin n → Submodule K W) (hm : Monotone F) :
    ∃ (x : W) (f : W →ₗ[L] L), x ≠ 0 ∧ f x = 1 ∧ ∀ i z, z ∈ F i → f z • x ∈ F i := by
  classical
  obtain ⟨x,h0,hfirst⟩ := first_vector F hm
  obtain ⟨any,ha⟩ := Module.Projective.exists_dual_eq_one L h0
  let bad := Finset.univ.filter (fun i ↦ ¬ ∀ c : L, c • x ∈ F i)
  have hbad (i : Fin n) : i ∈ bad ↔ ¬ ∀ c : L, c • x ∈ F i := by simp [bad]
  by_cases hn : bad.Nonempty
  · let j := bad.max' hn
    have hj := (hbad j).mp (Finset.max'_mem _ _)
    by_cases hj0 : F j = ⊥
    · refine ⟨x,any,h0,ha,fun i z hz ↦ ?_⟩
      by_cases hi : ∀ c : L, c • x ∈ F i
      · exact hi _
      have hle : F i ≤ ⊥ := hj0 ▸ hm (Finset.le_max' _ _ ((hbad i).2 hi))
      have hz0 : z = 0 := hle hz
      simp [hz0]
    · obtain ⟨f,hf,hU⟩ := sep (F j) x (hfirst j hj0) hj
      refine ⟨x,f,h0,hf,fun i z hz ↦ ?_⟩
      by_cases hi : ∀ c : L, c • x ∈ F i
      · exact hi _
      by_cases hi0 : F i = ⊥
      · have hz0 : z = 0 := by simpa [hi0] using hz
        simp [hz0]
      obtain ⟨k,hk⟩ := hU z (hm (Finset.le_max' _ _ ((hbad i).2 hi)) hz)
      rw [hk,algebraMap_smul]
      exact (F i).smul_mem _ (hfirst i hi0)
  · refine ⟨x,any,h0,ha,fun i z _ ↦ ?_⟩
    have hi : ∀ c : L, c • x ∈ F i := by by_contra hf; exact hn ⟨i,(hbad i).2 hf⟩
    exact hi _

/-- Triviality of all idempotents preserving a flag forces a nonzero terminal
space to have dimension one whenever local subspace separation holds. -/
theorem finrank_eq_one_of_indecomposable_flag [Nontrivial W] (sep : SeparatesSubspaces K L W)
    (F : Fin n → Submodule K W) (hm : Monotone F)
    (hi : ∀ p : W →ₗ[L] W, (∀ z, p (p z) = p z) →
      (∀ i z, z ∈ F i → p z ∈ F i) → p = 0 ∨ p = LinearMap.id) : finrank L W = 1 := by
  obtain ⟨x,f,h0,hf,hpres⟩ := exists_flag_projection sep F hm
  let p := f.smulRight x
  have hfix : p x = x := by simp [p,hf]
  have hid : ∀ z, p (p z) = p z := by intro z; simp [p,hf]
  rcases hi p hid hpres with hz | ho
  · exact (h0 (by simpa [hz] using hfix.symm)).elim
  · apply (finrank_eq_one_iff_of_ne_zero' x h0).2
    intro z
    exact ⟨f z, show p z = z by rw [ho]; rfl⟩

#print axioms exists_flag_projection
#print axioms finrank_eq_one_of_indecomposable_flag
end TerminalFlags
