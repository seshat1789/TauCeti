/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Gromov–Prokhorov distance to a point

For a probability measure on an extended pseudometric space with measurable open sets, the GP
distance to a point is the infimum, over measurable sets, of the maximum of their omitted mass
and half their extended diameter. Equivalently, the distance is below a threshold if and only
if some smaller radius bounds the omitted mass and twice that radius bounds the diameter.
On a finite carrier, a measurable set attaining the infimum certifies a closed bound.

For the upper bound, place the singleton at cross distance `infEDist x A + r` from each point
`x`. Conversely, in any coupling realizing a strict upper bound, take the points within the
chosen radius of the singleton.

In the metric probability setting this formula follows by specializing Wolfgang Löhr's
comparison with the box metric, *Equivalence of Gromov–Prohorov- and Gromov's □λ-metric on the
space of metric measure spaces*, Electron. Commun. Probab. 18 (2013), no. 17,
[doi:10.1214/ECP.v18-2268](https://doi.org/10.1214/ECP.v18-2268).
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal

namespace TauCeti

private theorem edist_le_two_infEDist_add_ediam {X : Type*} [PseudoEMetricSpace X]
    (x z : X) (A : Set X) :
    edist x z ≤ Metric.infEDist x A + Metric.ediam A + Metric.infEDist z A := by
  simp_rw [Metric.infEDist, ENNReal.add_iInf]
  refine le_iInf₂ fun a ha ↦ ?_
  calc
    edist x z ≤ edist x a + edist a z := edist_triangle _ _ _
    _ ≤ _ := by
      rw [edist_comm a z]
      gcongr
      exact Metric.edist_le_infEDist_add_ediam ha

/-- A set of small diameter carrying all but a small mass gives a bound for GP to a point. -/
theorem gromovProkhorovEDist_dirac_le_of_concentration {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) {r : ℝ≥0∞} (hm : μ Aᶜ ≤ r) (hd : Metric.ediam A ≤ r + r) :
    gromovProkhorovEDist μ (Measure.dirac ()) ≤ r := by
  let f : X → Unit → ℝ≥0∞ := fun x _ ↦ Metric.infEDist x A + r
  have hf : IsMetricCoupling f := by
    constructor
    · intro x z y
      dsimp [f]
      rw [← add_assoc]
      exact add_le_add_left (Metric.infEDist_le_edist_add_infEDist (x := x) (y := z) (s := A)) _
    · intro x y y'
      simp [f]
    · intro x z y
      calc
        edist x z ≤ _ := edist_le_two_infEDist_add_ediam x z A
        _ ≤ Metric.infEDist x A + (r + r) + Metric.infEDist z A := by gcongr
        _ = _ := by dsimp [f]; ac_rfl
    · intro y z x
      simp
  apply le_of_forall_gt_imp_ge_of_dense
  intro δ hδ
  apply gromovProkhorovEDist_le_of_isMetricCoupling hf
  · intro B _
    by_cases h : (B ∩ A).Nonempty
    · obtain ⟨x, hx, ha⟩ := h
      have hmem : () ∈ {y : Unit | ∃ z ∈ B, f z y < δ} :=
        ⟨x, hx, by simpa [f, Metric.infEDist_zero_of_mem ha] using hδ⟩
      rw [Measure.dirac_apply_of_mem hmem]
      exact prob_le_one.trans le_self_add
    · exact (measure_mono (show B ⊆ Aᶜ from fun x hx ha ↦ h ⟨x, hx, ha⟩)).trans
        ((hm.trans hδ.le).trans le_add_self)
  · intro C hC
    by_cases h : () ∈ C
    · rw [Measure.dirac_apply_of_mem h, ← measure_univ (μ := μ), ← measure_add_measure_compl hA]
      apply add_le_add _ (hm.trans hδ.le)
      exact measure_mono fun x hx ↦ ⟨(), h, by simpa [f, Metric.infEDist_zero_of_mem hx] using hδ⟩
    · simp [Measure.dirac_apply' _ hC, Set.indicator_of_notMem h]

/-- GP is below a threshold exactly when a small-diameter set discards sufficiently little mass. -/
theorem gromovProkhorovEDist_dirac_lt_iff_concentration {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {δ : ℝ≥0∞} : gromovProkhorovEDist μ (Measure.dirac ()) < δ ↔
      ∃ r < δ, ∃ A : Set X, MeasurableSet A ∧ μ Aᶜ ≤ r ∧ Metric.ediam A ≤ r + r := by
  constructor
  · intro h
    obtain ⟨r, hr, hδ⟩ := exists_between h
    obtain ⟨f, hf, hA, -⟩ := exists_isMetricCoupling_of_gromovProkhorovEDist_lt hr
    let A := {x | f x () < r}
    have hme : MeasurableSet A :=
      (isOpen_lt (hf.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const).measurableSet
    refine ⟨r, hδ, A, hme, ?_, ?_⟩
    · have hmass := hA Aᶜ hme.compl
      have hempty : {y : Unit | ∃ x ∈ Aᶜ, f x y < r} = ∅ := by
        ext u
        cases u
        simp [A]
      simpa only [hempty, measure_empty, zero_add] using hmass
    · exact Metric.ediam_le fun x hx z hz ↦
        (hf.edist_left_le x z ()).trans (add_le_add (le_of_lt hx) (le_of_lt hz))
  · rintro ⟨r, hδ, A, hA, hm, hd⟩
    exact (gromovProkhorovEDist_dirac_le_of_concentration μ hA hm hd).trans_lt hδ

/-- Exact distance to a point, expressed as a tradeoff between omitted mass and diameter. -/
theorem gromovProkhorovEDist_dirac_eq_iInf {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    gromovProkhorovEDist μ (Measure.dirac ()) =
      ⨅ (A : Set X) (_ : MeasurableSet A), max (μ Aᶜ) (Metric.ediam A / 2) := by
  apply le_antisymm
  · refine le_iInf₂ fun A hA ↦ gromovProkhorovEDist_dirac_le_of_concentration μ hA
      (le_max_left _ _) ?_
    have he : Metric.ediam A = Metric.ediam A / 2 + Metric.ediam A / 2 := by
      rw [← mul_two, ENNReal.div_mul_cancel (by norm_num) (by finiteness)]
    exact he.le.trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  · apply le_of_forall_gt_imp_ge_of_dense
    intro δ hδ
    obtain ⟨r, hr, A, hA, hm, hd⟩ :=
      (gromovProkhorovEDist_dirac_lt_iff_concentration μ).mp hδ
    refine (iInf₂_le A hA).trans ((max_le hm ?_).trans hr.le)
    exact (ENNReal.div_le_iff (by norm_num) (by finiteness)).mpr (by simpa [mul_two] using hd)

/-- On a finite carrier, a single measurable set certifies a closed bound for GP to a point. -/
theorem gromovProkhorovEDist_dirac_le_iff_exists_set_of_finite {X : Type*} [Finite X]
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (r : ℝ≥0∞) :
    gromovProkhorovEDist μ (Measure.dirac ()) ≤ r ↔
      ∃ A : Set X, MeasurableSet A ∧ μ Aᶜ ≤ r ∧ Metric.ediam A ≤ r + r := by
  constructor
  · intro h
    let cost := fun A : Set X ↦ max (μ Aᶜ) (Metric.ediam A / 2)
    let sets := {A : Set X | MeasurableSet A}
    obtain ⟨A, hA, hmin⟩ := Set.exists_min_image sets cost (Set.toFinite _)
      (show sets.Nonempty from ⟨∅, MeasurableSet.empty⟩)
    have hbound : cost A ≤ r := by
      refine le_trans ?_ h
      rw [gromovProkhorovEDist_dirac_eq_iInf]
      exact le_iInf₂ fun B hB ↦ hmin B hB
    obtain ⟨hm, hd⟩ := max_le_iff.mp hbound
    refine ⟨A, hA, hm, ?_⟩
    simpa [mul_two] using (ENNReal.div_le_iff (by norm_num) (by finiteness)).mp hd
  · rintro ⟨A, hA, hm, hd⟩
    exact gromovProkhorovEDist_dirac_le_of_concentration μ hA hm hd

end TauCeti
