/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Examples.Probability.GromovProkhorovGrid.LocalConcentration

/-!
# Concentration on finite supports
-/

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- A probability law carried by finitely many points admits a minimizing
cluster inside that support, even when its ambient space is infinite. -/
theorem gromovProkhorovEDist_dirac_le_iff_of_finite_support {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {S : Set X} (hS : S.Finite)
    (hSm : MeasurableSet S) (hμ : μ Sᶜ = 0) (r : ℝ≥0∞) :
    gromovProkhorovEDist μ (Measure.dirac ()) ≤ r ↔
      ∃ A ⊆ S, MeasurableSet A ∧ μ Aᶜ ≤ r ∧ Metric.ediam A ≤ r + r := by
  constructor
  · intro h
    let cost := fun A : Set X ↦ max (μ Aᶜ) (Metric.ediam A / 2)
    let choices := {A : Set X | A ⊆ S ∧ MeasurableSet A}
    have hf : choices.Finite := hS.finite_subsets.subset fun _ ha ↦ ha.1
    obtain ⟨A, hA, hmin⟩ := Set.exists_min_image choices cost hf
      (show choices.Nonempty from ⟨∅, empty_subset _, MeasurableSet.empty⟩)
    have hbound : cost A ≤ r := by
      refine le_trans ?_ h
      rw [gromovProkhorovEDist_dirac_eq_iInf]
      refine le_iInf₂ fun B hB ↦ (hmin (B ∩ S) ⟨inter_subset_right, hB.inter hSm⟩).trans ?_
      apply max_le_max _ (by gcongr; exact inter_subset_left)
      rw [compl_inter]
      simpa only [hμ, add_zero] using measure_union_le Bᶜ Sᶜ (μ := μ)
    obtain ⟨hm, hd⟩ := max_le_iff.mp hbound
    refine ⟨A, hA.1, hA.2, hm, ?_⟩
    simpa [mul_two] using (ENNReal.div_le_iff (by norm_num) (by finiteness)).mp hd
  · rintro ⟨A, _, hA, hm, hd⟩
    exact gromovProkhorovEDist_dirac_le_of_concentration μ hA hm hd

end TauCeti
