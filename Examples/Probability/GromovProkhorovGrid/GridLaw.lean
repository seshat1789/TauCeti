/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Examples.Probability.GromovProkhorovGrid.FiniteSupport
import Examples.Probability.GromovProkhorovGrid.OptimalBlock
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov.UnitIntervalGrid

/-!
# Exact closed-grid distance to a singleton
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace ClosedGrid
open TauCeti.unitInterval

private noncomputable abbrev nodes (n : ℕ) (s : Finset (Fin (n + 1))) : Set unitInterval :=
  closedGridPoint n '' (s : Set (Fin (n + 1)))

private theorem missing_mass (n : ℕ) (s : Finset (Fin (n + 1))) :
    uniformOn (range (closedGridPoint n)) (nodes n s)ᶜ =
      ((n + 1 - s.card : ℕ) : ℝ≥0∞) / (n + 1) := by
  classical
  let f := closedGridPoint n
  let S := Finset.univ.image f
  let B := sᶜ.image f
  have hS : (S : Set unitInterval) = range f := by simp [S]
  have hB : (B : Set unitInterval) = range f ∩ (nodes n s)ᶜ := by
    ext x
    simp only [B, Finset.coe_image, Finset.coe_compl, mem_image, mem_compl_iff,
      mem_inter_iff, mem_range, nodes]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨_, rfl⟩, fun ⟨j, hj, he⟩ ↦ hi ((closedGridPoint_injective n he) ▸ hj)⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, fun hs ↦ hi ⟨_, hs, rfl⟩, rfl⟩
  rw [← uniformOn_inter_self (finite_range f), ← hB, ← hS, uniformOn_apply_finset]
  have hsub : B ⊆ S := Finset.image_mono f (Finset.subset_univ _)
  rw [Finset.inter_eq_right.mpr hsub,
    Finset.card_image_of_injective _ (closedGridPoint_injective n),
    Finset.card_image_of_injective _ (closedGridPoint_injective n)]
  simp [Finset.card_compl]

private theorem node_edist (n : ℕ) {i j : Fin (n + 1)} (h : i ≤ j) :
    edist (closedGridPoint n i) (closedGridPoint n j) =
      ENNReal.ofReal ((j.val - i.val : ℝ) / n) := by
  rw [edist_dist]
  congr 1
  change dist ((i.val : ℝ) / n) ((j.val : ℝ) / n) = _
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)))]
  ring

private theorem nodes_ediam (n : ℕ) (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
    Metric.ediam (nodes n s) =
      ENNReal.ofReal ((((s.max' hs).val : ℝ) - (s.min' hs).val) / n) := by
  apply le_antisymm
  · apply Metric.ediam_le
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    have H (a b : Fin (n + 1)) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :
        edist (closedGridPoint n a) (closedGridPoint n b) ≤
          ENNReal.ofReal ((((s.max' hs).val : ℝ) - (s.min' hs).val) / n) := by
      rw [node_edist n hab]
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact sub_le_sub (by exact_mod_cast s.le_max' b hb) (by exact_mod_cast s.min'_le a ha)
    rcases le_total i j with hij | hji
    · exact H i j hi hj hij
    · rw [edist_comm]; exact H j i hj hi hji
  · rw [← node_edist n (s.min'_le _ (s.max'_mem hs))]
    exact Metric.edist_le_ediam_of_mem ⟨_, s.min'_mem hs, rfl⟩ ⟨_, s.max'_mem hs, rfl⟩

/-- A threshold for the actual closed grid law is achieved by some set of
indices whose omitted fraction and half-span each meet that threshold. -/
theorem grid_threshold (n : ℕ) (r : ℝ≥0∞) :
    TauCeti.gromovProkhorovEDist (uniformOn (range (closedGridPoint n))) (Measure.dirac ()) ≤ r ↔
      ∃ s : Finset (Fin (n + 1)),
        ((n + 1 - s.card : ℕ) : ℝ≥0∞) / (n + 1) ≤ r ∧
        ∀ hs : s.Nonempty,
          ENNReal.ofReal ((((s.max' hs).val : ℝ) - (s.min' hs).val) / n) ≤ r + r := by
  classical
  let f := closedGridPoint n
  have hf := finite_range f
  let := isProbabilityMeasure_uniformOn hf (range_nonempty f)
  have hz : uniformOn (range f) (range f)ᶜ = 0 := (uniformOn_eq_zero_iff hf).mpr (by simp)
  rw [TauCeti.gromovProkhorovEDist_dirac_le_iff_of_finite_support _ hf hf.measurableSet hz]
  constructor
  · rintro ⟨A, hA, _, hm, hd⟩
    let s := Finset.univ.filter (fun i ↦ f i ∈ A)
    have he : nodes n s = A := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
      · intro hx
        obtain ⟨i, rfl⟩ := hA hx
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    exact ⟨s, by rwa [← missing_mass, he], fun hs ↦ by rwa [← nodes_ediam n s hs, he]⟩
  · rintro ⟨s, hm, hd⟩
    refine ⟨nodes n s, image_subset_range _ _, (s.finite_toSet.image _).measurableSet,
      (missing_mass n s).le.trans hm, ?_⟩
    rcases s.eq_empty_or_nonempty with h | hs
    · simp [h, nodes]
    · rw [nodes_ediam n s hs]
      exact hd hs

/-- For the uniform grid, testing initial consecutive blocks suffices. -/
theorem grid_threshold_block (n : ℕ) (r : ℝ≥0∞) :
    TauCeti.gromovProkhorovEDist (uniformOn (range (closedGridPoint n))) (Measure.dirac ()) ≤ r ↔
      ∃ j ≤ n, ((n - j : ℕ) : ℝ≥0∞) / (n + 1) ≤ r ∧
        ENNReal.ofReal ((j : ℝ) / n) ≤ r + r := by
  rw [grid_threshold]
  constructor
  · rintro ⟨s, hm, hd⟩
    rcases s.eq_empty_or_nonempty with h | hs
    · subst s
      refine ⟨0, Nat.zero_le _, ?_, by simp⟩
      have hle : ((n - 0 : ℕ) : ℝ≥0∞) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : n - 0 ≤ n + 1)
      exact (ENNReal.div_le_div_right hle _).trans (by simpa using hm)
    · let j := (s.max' hs).val - (s.min' hs).val
      have hj : j ≤ n := (Nat.sub_le ..).trans (by omega)
      have hle := s.min'_le _ (s.max'_mem hs)
      have hc : s.card ≤ j + 1 := by
        have hsub : s ⊆ Finset.Icc (s.min' hs) (s.max' hs) :=
          fun i hi ↦ Finset.mem_Icc.mpr ⟨s.min'_le _ hi, s.le_max' _ hi⟩
        have hh := Finset.card_le_card hsub
        rw [Fin.card_Icc] at hh
        dsimp [j]
        change (s.min' hs).val ≤ (s.max' hs).val at hle
        omega
      have hn : n - j ≤ n + 1 - s.card := by omega
      refine ⟨j, hj, (ENNReal.div_le_div_right (by exact_mod_cast hn) _
        ).trans hm, ?_⟩
      simpa [j, Nat.cast_sub hle] using hd hs
  · rintro ⟨j, hj, hm, hd⟩
    let k : Fin (n + 1) := ⟨j, by omega⟩
    let s := Finset.Iic k
    have hc : s.card = j + 1 := by simp [s, k, Fin.card_Iic]
    refine ⟨s, by simpa [hc] using hm, fun hs ↦ ?_⟩
    have hmax := Finset.mem_Iic.mp (s.max'_mem hs)
    apply le_trans _ hd
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hu : ((s.max' hs).val : ℝ) ≤ j := by exact_mod_cast hmax
    have hl : (0 : ℝ) ≤ (s.min' hs).val := by positivity
    linarith

private theorem scaled_cost (n j : ℕ) (hn : 0 < n) :
    ENNReal.ofReal ((cost n j : ℝ) / (2 * n * (n + 1))) =
      max (ENNReal.ofReal ((j : ℝ) / n) / 2)
        (((n - j : ℕ) : ℝ≥0∞) / (n + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hdiv : ((n + 1 : ℝ) * j) / (2 * n * (n + 1)) = j / (n : ℝ) / 2 := by
    field_simp
  have hmass : (2 * (n : ℝ) * ((n - j : ℕ) : ℝ)) / (2 * n * (n + 1)) =
      ((n - j : ℕ) : ℝ) / (n + 1) := by field_simp
  simp only [cost, Nat.cast_max, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [← max_div_div_right (by positivity), hdiv, hmass, ENNReal.ofReal_max]
  simp [ENNReal.ofReal_div_of_pos, hn', hn1, ENNReal.ofReal_add]

/-- Exact Gromov–Prokhorov distance from the closed uniform grid to one point. -/
theorem grid_to_singleton (n : ℕ) (hn : 0 < n) :
    TauCeti.gromovProkhorovEDist (uniformOn (range (closedGridPoint n))) (Measure.dirac ()) =
      ENNReal.ofReal ((cost n ((2 * n + 1) / 3) : ℝ) / (2 * n * (n + 1))) := by
  let k := (2 * n + 1) / 3
  have hk : k ≤ n := by dsimp [k]; omega
  apply le_antisymm
  · rw [grid_threshold_block, scaled_cost _ _ hn]
    refine ⟨k, hk, le_max_right _ _, ?_⟩
    rw [← mul_two]
    exact (ENNReal.div_le_iff (by norm_num) (by finiteness)).mp (le_max_left _ _)
  · obtain ⟨j, hj, hm, hd⟩ := (grid_threshold_block n _).mp le_rfl
    have hc : (cost n ((2 * n + 1) / 3) : ℝ) ≤ cost n j := by
      exact_mod_cast optimal_block n j hj
    refine le_trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hc (by positivity))) ?_
    rw [scaled_cost _ _ hn]
    apply max_le _ hm
    exact (ENNReal.div_le_iff (by norm_num) (by finiteness)).mpr (by simpa [mul_two] using hd)

/-- The uniform grid has the interval limit exactly in two residue classes.
The remaining class exceeds it by one sixth of the mesh width. -/
theorem grid_to_singleton_closed_form (n : ℕ) (hn : 0 < n) :
    TauCeti.gromovProkhorovEDist (uniformOn (range (closedGridPoint n))) (Measure.dirac ()) =
      ENNReal.ofReal (1 / 3 + if n % 3 = 1 then 1 / (6 * (n : ℝ)) else 0) := by
  rw [grid_to_singleton n hn]
  congr 1
  let m := n / 3
  have H := optimal_cost_residues m
  rcases (show n = 3 * m ∨ n = 3 * m + 1 ∨ n = 3 * m + 2 by dsimp [m]; omega) with h | h | h
  · rw [h, H.1, ite_eq_right (by omega)]
    have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    push_cast
    field_simp
    ring
  · rw [h, H.2.1, ite_eq_left (by omega)]
    push_cast
    field_simp
    ring
  · rw [h, H.2.2, ite_eq_right (by omega)]
    push_cast
    field_simp
    ring

end ClosedGrid
