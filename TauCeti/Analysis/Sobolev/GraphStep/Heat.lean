/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
import TauCeti.Analysis.Sobolev.GraphStep.Convolution

/-!
# Heat evolution through the initial time in the first-order Sobolev graph

Convolution with the spatial heat kernel evolves both the field and its first weak derivative
by their respective heat semigroups. Strong continuity and contraction in each component give
a continuous path of Sobolev fields and separate estimates for the graph and derivative norms.
-/

public section
noncomputable section

namespace TauCeti

open Filter MeasureTheory Semigroups Set TopologicalSpace WeakDerivStep
open scoped Convolution ENNReal NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The heat operator evolves a Sobolev field and its first weak derivative componentwise. -/
theorem exists_topBaseL_eq_heatSemigroup_and_topWeakFDerivL_eq (hp : p ≠ ∞) (s : ℝ≥0)
    (a : WeakDerivStep volume ⊤ p (ContinuousLinearMap.id ℝ
      (Lp F p ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ∃ b : WeakDerivStep volume ⊤ p (ContinuousLinearMap.id ℝ
      (Lp F p ((volume : Measure E).restrict (⊤ : Opens E)))),
      topBaseL _ b = heatSemigroup hp s (topBaseL _ a) ∧
      topWeakFDerivL _ b = heatSemigroup hp s (topWeakFDerivL _ a) := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact ⟨a, by simp, by simp⟩
  have hpos : 0 < (s : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
  let k := (integrable_heatKernel (E := E) hpos).toL1 (heatKernel (s : ℝ))
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have h : (1 : ℝ≥0∞)⁻¹ + p⁻¹ = 1 + p⁻¹ := by simp
  refine ⟨L.convolutionW1pL (μ := (volume : Measure E)) hp h k a, Lp.ext ?_, Lp.ext ?_⟩
  · rw [coeFn_topBaseL]
    refine (L.coeFn_prev_convolutionW1pL hp h k a).trans ?_
    rw [convolution_congr _ (integrable_heatKernel hpos).coeFn_toL1 EventuallyEq.rfl]
    simpa only [coeFn_topBaseL, ContinuousLinearMap.id_apply] using
      (heatSemigroup_ae_eq_convolution_coeFn hp hs (topBaseL _ a)).symm
  · rw [coeFn_topWeakFDerivL]
    refine (L.coeFn_weakFDeriv_convolutionW1pL hp h k a).trans ?_
    have hL : L.precompR E = ContinuousLinearMap.lsmul ℝ ℝ := by ext; rfl
    rw [hL, convolution_congr _ (integrable_heatKernel hpos).coeFn_toL1 EventuallyEq.rfl]
    simpa only [coeFn_topWeakFDerivL] using
      (heatSemigroup_ae_eq_convolution_coeFn hp hs (topWeakFDerivL _ a)).symm

private theorem continuous_heat_orbit (hp : p ≠ ∞) (ν : ℝ)
      (f : Lp F p (volume : Measure E)) :
      Continuous (fun t : ℝ ↦ (heatSemigroup hp).realOperator (ν * t) f) :=
    ((heatSemigroup hp).continuous_realOperator_apply f).comp
      (continuous_const.mul continuous_id)

private theorem norm_heat_orbit_le (hp : p ≠ ∞) (ν : ℝ)
      (f : Lp F p (volume : Measure E)) (t : ℝ) :
      ‖(heatSemigroup hp).realOperator (ν * t) f‖ ≤ ‖f‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ ((heatSemigroup hp).contracting_real _) _
      |>.trans_eq (one_mul _)

/-- Heat evolution of Sobolev initial data is continuous through time zero and contracts both
the graph norm and the weak derivative. -/
theorem exists_continuous_heat_sobolev_path (hp : p ≠ ∞) (ν : ℝ)
    (a : WeakDerivStep volume ⊤ p (ContinuousLinearMap.id ℝ
      (Lp F p ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ∃ U : ℝ → WeakDerivStep volume ⊤ p (ContinuousLinearMap.id ℝ
      (Lp F p ((volume : Measure E).restrict (⊤ : Opens E)))), Continuous U ∧ U 0 = a ∧
      (∀ t, topBaseL _ (U t) = (heatSemigroup hp).realOperator
        (ν * t) (topBaseL _ a)) ∧ (∀ t, ‖U t‖ ≤ ‖a‖) ∧
      ∀ t, ‖weakFDeriv _ (U t)‖ ≤ ‖weakFDeriv _ a‖ := by
  choose U hU' hD' using fun t : ℝ ↦
    exists_topBaseL_eq_heatSemigroup_and_topWeakFDerivL_eq hp (ν * t).toNNReal a
  have hU (t : ℝ) : topBaseL _ (U t) = (heatSemigroup hp).realOperator
      (ν * t) (topBaseL _ a) := by
    simpa only [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply] using hU' t
  have hD (t : ℝ) : topWeakFDerivL _ (U t) = (heatSemigroup hp).realOperator
      (ν * t) (topWeakFDerivL _ a) := by
    simpa only [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply] using hD' t
  have hd t : ‖weakFDeriv _ (U t)‖ ≤ ‖weakFDeriv _ a‖ := by
    simpa only [← hD t, norm_topWeakFDerivL] using norm_heat_orbit_le hp ν (topWeakFDerivL _ a) t
  refine ⟨U, continuous_iff_continuousAt.2 (fun t ↦ ?_), ?_, hU, fun t ↦ ?_, hd⟩
  · apply tendsto_iff_prev_weakFDeriv.2
    constructor
    · have hcont := (continuous_heat_orbit hp ν (topBaseL _ a)).congr (fun t ↦ (hU t).symm)
      have hcast := (castLpₗᵢ (𝕜 := ℝ) (E := F) (p := p)
        (Measure.restrict_coe_opens_top (volume : Measure E))).symm.continuous
      simpa only [ContinuousAt, Function.comp_def, topBaseL_apply, ContinuousLinearMap.id_apply,
        LinearIsometryEquiv.symm_apply_apply] using (hcast.comp hcont).continuousAt (x := t)
    · have hcont := (continuous_heat_orbit hp ν (topWeakFDerivL _ a)).congr (fun t ↦ (hD t).symm)
      have hcast := (castLpₗᵢ (𝕜 := ℝ) (E := E →L[ℝ] F) (p := p)
        (Measure.restrict_coe_opens_top (volume : Measure E))).symm.continuous
      simpa only [ContinuousAt, Function.comp_def, topWeakFDerivL_apply,
        LinearIsometryEquiv.symm_apply_apply] using (hcast.comp hcont).continuousAt (x := t)
  · apply topBaseL_injective Function.injective_id
    simpa [StronglyContinuousSemigroup.realOperator_zero_apply] using hU 0
  · have hb := norm_heat_orbit_le hp ν (topBaseL _ a) t
    rw [← hU t, norm_topBaseL, norm_topBaseL] at hb
    simp only [ContinuousLinearMap.id_apply] at hb
    have hsq := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hb 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hd t) 2)
    rw [← norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq,
      ← norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq] at hsq
    exact le_of_sq_le_sq hsq (norm_nonneg _)

end TauCeti
