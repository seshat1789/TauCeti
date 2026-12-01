import QuadraticSpeciesClassification
import FiniteFlagProjection

open Module Submodule Set

namespace TerminalFlags

theorem quadratic_separates_subspaces (K L W : Type*) [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
    [Algebra.IsQuadraticExtension K L] [FiniteDimensional L W] :
    SeparatesSubspaces K L W := by
  classical
  intro U x hx hxcore
  obtain ⟨k, t, a, b, hi, hU, _, _⟩ := QuadraticSpecies.exists_axes K L U
  let H := span L (range a)
  have hHU : H.restrictScalars K ≤ U := hU ▸ le_sup_left
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hU ▸ hx)
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).mp hz
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! h
    apply hxcore
    intro l
    simpa [h] using hHU (H.smul_mem l hy)
  let A := Finsupp.linearCombination L (Sum.elim a b)
  let f : W →ₗ[L] L := (Finsupp.lapply (Sum.inr j)).comp A.leftInverse
  have haxis (i : Fin k ⊕ Fin t) :
      f (Sum.elim a b i) = if i = Sum.inr j then 1 else 0 := by
    have h := A.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi.finsuppLinearCombination_injective)
      (Finsupp.single i 1)
    have hA : A (Finsupp.single i 1) = Sum.elim a b i := by simp [A]
    rw [hA] at h
    simp [f, h, Finsupp.single_apply]
  have hH (u) (hu : u ∈ H) : f u = 0 := by
    obtain ⟨d, rfl⟩ := (mem_span_range_iff_exists_fun L).mp hu
    have ha (i : Fin k) : f (a i) = 0 := by simpa using haxis (.inl i)
    simp [map_sum, ha]
  have hb (d : Fin t → K) : f (∑ i, d i • b i) = algebraMap K L (d j) := by
    have hbi (i : Fin t) : f (b i) = if i = j then 1 else 0 := by simpa using haxis (.inr i)
    simp [map_sum, ← algebraMap_smul L, hbi]
  refine ⟨(algebraMap K L (c j))⁻¹ • f, ?_, ?_⟩
  · simp [hH y hy, hb, hj]
  · intro u hu
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp (hU ▸ hu)
    obtain ⟨d, rfl⟩ := (mem_span_range_iff_exists_fun K).mp hw
    refine ⟨(c j)⁻¹ * d j, ?_⟩
    simp [hH v hv, hb]

end TerminalFlags
