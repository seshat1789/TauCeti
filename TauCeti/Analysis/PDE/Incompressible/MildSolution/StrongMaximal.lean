/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.FujitaKato
public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Continuation
import all TauCeti.Analysis.PDE.Incompressible.MildSolution.Continuation

/-!
# Maximal gradient lifespan of continuous three-dimensional Sobolev solutions

On a finite maximal interval of existence in the strong graph norm, the fourth power of the
gradient obeys a pointwise lower bound up to the initial time. Its time integral diverges.
-/

public section
noncomputable section
namespace TauCeti

open Filter MeasureTheory Module Set TopologicalSpace Topology WeakDerivStep
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : ENNReal.HolderTriple 6 6 3 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).1
  rw [ENNReal.toReal_add (by simp) (by simp)]
  norm_num

local notation "H¹(" E ")" => WeakDerivStep (volume : Measure E) ⊤ 2 (ContinuousLinearMap.id ℝ
  (Lp E 2 (Measure.restrict (volume : Measure E) (⊤ : Opens E))))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The spatial Sobolev conjugate of two is six in dimension three. -/
theorem inv_six_add_inv_finrank_eq_inv_two (hd : finrank ℝ E = 3) :
    (6 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹ := by
  rw [hd]
  apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).1
  rw [ENNReal.toReal_add (by simp) (by simp)]
  norm_num

/-- Admissible horizons in the continuous three-dimensional Sobolev class. -/
def strongSobolevExistenceTimes (hd : finrank ℝ E = 3) (ν : ℝ) (a : H¹(E)) : Set ℝ :=
  let B : H¹(E) →L[ℝ] Lp E 6 (volume : Measure E) :=
    sobolevEmbeddingTopL (by norm_num : (6 : ℝ≥0∞) ≠ ∞) (inv_six_add_inv_finrank_eq_inv_two hd)
  embeddedMildTimes B 3 (by norm_num) ν a

private theorem sobolevEmbedding_ae_eq_base (hd : finrank ℝ E = 3) (a : H¹(E)) :
    ⇑(sobolevEmbeddingTopL (by norm_num : (6 : ℝ≥0∞) ≠ ∞)
      (inv_six_add_inv_finrank_eq_inv_two hd) a) =ᵐ[volume] ⇑(topBaseL _ a) := by
  simpa only [coeFn_topBaseL, ContinuousLinearMap.id_apply] using
    coeFn_sobolevEmbeddingTopL (by norm_num : (6 : ℝ≥0∞) ≠ ∞)
      (inv_six_add_inv_finrank_eq_inv_two hd) a

/-- Admissibility is equivalent to solving the mild equation with the initial velocity in its
energy space and attaining the datum in the strong graph norm. -/
theorem mem_strongSobolevExistenceTimes_iff (hd : finrank ℝ E = 3) {ν T : ℝ} (hν : 0 ≤ ν)
    (a : H¹(E)) : T ∈ strongSobolevExistenceTimes hd ν a ↔ 0 ≤ T ∧ ∃ u : ℝ → H¹(E),
      u 0 = a ∧ ContinuousOn u (Icc 0 T) ∧ IsNavierStokesMildSolution 3 ENNReal.ofNat_ne_top
        ν T (topBaseL _ a) (fun t ↦ sobolevEmbeddingTopL (by norm_num : (6 : ℝ≥0∞) ≠ ∞)
          (inv_six_add_inv_finrank_eq_inv_two hd) (u t)) := by
  simp only [strongSobolevExistenceTimes, embeddedMildTimes, mem_ofPred_eq]
  constructor
  · rintro ⟨ht, u, h₀, cu, hu⟩
    exact ⟨ht, u, h₀, cu, hu.congr_initial_ae hν (sobolevEmbedding_ae_eq_base hd a)⟩
  · rintro ⟨ht, u, h₀, cu, hu⟩
    exact ⟨ht, u, h₀, cu, hu.congr_initial_ae hν (sobolevEmbedding_ae_eq_base hd a).symm⟩

/-- Finite maximal lifespan in the continuous three-dimensional Sobolev class entails gradient
blow-up, including the lower bound on the initial gradient and divergence of the critical time
integral. The mild equation is stated with the actual initial field in its energy space. -/
theorem exists_strongSobolev_maximal_solution (hd : finrank ℝ E = 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ν : ℝ}, 0 < ν → ∀ a : H¹(E), ∃ u : ℝ → H¹(E), u 0 = a ∧
      let S := strongSobolevExistenceTimes hd ν a
      (∀ T ∈ S, ContinuousOn u (Icc 0 T) ∧ IsNavierStokesMildSolution 3 ENNReal.ofNat_ne_top
        ν T (topBaseL _ a) (fun t ↦ sobolevEmbeddingTopL (by norm_num : (6 : ℝ≥0∞) ≠ ∞)
          (inv_six_add_inv_finrank_eq_inv_two hd) (u t))) ∧ (¬ BddAbove S → S = Ici 0) ∧
      (BddAbove S → 0 < sSup S ∧ S = Ico 0 (sSup S) ∧
        (∀ t ∈ Ico 0 (sSup S), c * ν ^ 3 ≤ (sSup S - t) * ‖weakFDeriv _ (u t)‖ ^ 4) ∧
        Tendsto (fun t ↦ ‖weakFDeriv _ (u t)‖) (𝓝[<] (sSup S)) atTop ∧
        ∫⁻ t in Ioo 0 (sSup S), ‖weakFDeriv _ (u t)‖ₑ ^ 4 = ∞) := by
  let s := ((2 : ℝ≥0∞)⁻¹ + 6⁻¹)⁻¹
  let : ENNReal.HolderTriple 2 6 s := ENNReal.HolderTriple.of 2 6
  let : Fact (1 ≤ s) := ⟨by
    apply ENNReal.one_le_inv.2
    exact (add_le_add_right (ENNReal.inv_le_inv.mpr (by norm_num : (2 : ℝ≥0∞) ≤ 6)) _).trans_eq
      ENNReal.inv_two_add_inv_two⟩
  have hr : (6 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hs : s ≠ ∞ := by simp [s]
  let B : H¹(E) →L[ℝ] Lp E 6 (volume : Measure E) :=
    sobolevEmbeddingTopL hr (inv_six_add_inv_finrank_eq_inv_two hd)
  obtain ⟨c, hc, h⟩ := exists_continuousOn_isNavierStokesMildSolution_of_gradient_time
    (p := 3) hd hr (inv_six_add_inv_finrank_eq_inv_two hd) hs
  refine ⟨c, hc, ?_⟩
  intro ν hν a
  have hC : 0 < c * ν ^ 3 := by positivity
  obtain ⟨u, h₀, hu, hg, hf⟩ := exists_maximal_embedded_mild_path B
    (sobolevEmbeddingTopL_injective hr (inv_six_add_inv_finrank_eq_inv_two hd))
    (fun b ↦ ‖weakFDeriv _ b‖) hr
    (p := 3) (by rw [hd]; norm_num) hν hC (fun T hT b htime ↦ by
      obtain ⟨v, cv, hv₀, hv, -⟩ := h hν hT b htime
      exact ⟨v, hv₀, cv, hv.congr_initial_ae hν.le (sobolevEmbedding_ae_eq_base hd b).symm⟩) a
  refine ⟨u, h₀, fun T hT ↦ ⟨(hu T hT).1,
    (hu T hT).2.congr_initial_ae hν.le (sobolevEmbedding_ae_eq_base hd a)⟩, hg, ?_⟩
  intro hb
  obtain ⟨hpos, hset, hrate⟩ := hf hb
  exact ⟨hpos, hset, hrate, tendsto_norm_and_lintegral_enorm_four_of_lifespan_bound hpos hC hrate⟩

end TauCeti
