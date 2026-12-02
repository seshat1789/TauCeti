/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Restart
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Maximal lifespan of subcritical mild solutions

For initial velocity in `L^{2d}`, local uniqueness identifies solutions on overlapping intervals.
The admissible nonnegative horizons form either `[0, ∞)` or `[0, T*)`. In the second case the
solution obeys `(T* - t) ‖u(t)‖⁴ ≥ c ν³` for `0 < t < T*`, its norm tends to infinity at the
endpoint, and the time integral of its fourth power diverges. The lower bound follows by restarting
at `u(t)` with the quantitative subcritical lifespan and splicing that solution onto the old one.
-/

public section
noncomputable section
namespace TauCeti
open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p]

/-- Nonnegative times up to which the initial velocity admits a mild solution continuous in
the subcritical space, taking its prescribed initial value there. -/
def subcriticalExistenceTimes (p : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderTriple r r p]
    (hr : r ≠ ∞) (ν : ℝ) (a : Lp E r (volume : Measure E)) : Set ℝ :=
  {T | 0 ≤ T ∧ ∃ u : ℝ → Lp E r (volume : Measure E),
    IsNavierStokesMildSolution p hr ν T a u ∧ ContinuousOn u (Icc 0 T) ∧ u 0 = a}

variable (E p r) in
/-- The existence times include a positive time. If their supremum is finite, any solution at
any positive endpoint obeys the quantitative lower blow-up bound there. -/
theorem exists_subcritical_lifespan_bound (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hr : r ≠ ∞) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ν : ℝ}, 0 < ν → ∀ a : Lp E r (volume : Measure E),
      (∃ t ∈ subcriticalExistenceTimes p hr ν a, 0 < t) ∧
      ∀ {t : ℝ} {u : ℝ → Lp E r (volume : Measure E)},
        BddAbove (subcriticalExistenceTimes p hr ν a) → 0 < t →
        IsNavierStokesMildSolution p hr ν t a u → ContinuousOn u (Icc 0 t) → u 0 = a →
        c * ν ^ 3 ≤ (sSup (subcriticalExistenceTimes p hr ν a) - t) * ‖u t‖ ^ 4 := by
  obtain ⟨c, hc, hlocal⟩ := exists_isNavierStokesMildSolution_of_time_mul_norm_pow_le E p r hd hr
  refine ⟨c, hc, ?_⟩
  intro ν hν a
  let C := c * ν ^ 3
  have hC : 0 < C := by dsimp [C]; positivity
  constructor
  · let t := C / (‖a‖ ^ 4 + 1)
    have ht : 0 < t := div_pos hC (by positivity)
    have hmul : t * (‖a‖ ^ 4 + 1) = C := div_mul_cancel₀ _ (by positivity)
    obtain ⟨u, hu, cu, h₀, -⟩ := hlocal hν ht.le a (show t * ‖a‖ ^ 4 ≤ C by nlinarith)
    exact ⟨t, ⟨ht.le, u, hu, cu, h₀⟩, ht⟩
  · intro t u hb ht hu cu h₀
    let m := sSup (subcriticalExistenceTimes p hr ν a) - t
    have hmem : t ∈ subcriticalExistenceTimes p hr ν a := ⟨ht.le, u, hu, cu, h₀⟩
    have hm : 0 ≤ m := sub_nonneg.mpr (le_csSup hb hmem)
    change C ≤ m * ‖u t‖ ^ 4
    by_contra! hsmall
    let ε := (C - m * ‖u t‖ ^ 4) / (‖u t‖ ^ 4 + 1)
    have hε : 0 < ε := div_pos (sub_pos.mpr hsmall) (by positivity)
    have hmul : ε * (‖u t‖ ^ 4 + 1) = C - m * ‖u t‖ ^ 4 := div_mul_cancel₀ _ (by positivity)
    obtain ⟨v, hv, cv, hv₀, -⟩ :=
      hlocal hν (add_nonneg hm hε.le) (u t) (show (m + ε) * ‖u t‖ ^ 4 ≤ C by nlinarith)
    obtain ⟨z, hz, cz, he, -⟩ := hu.exists_continuation_of_restart hr hd hν ht cu hv cv hv₀
    have hmem' : t + (m + ε) ∈ subcriticalExistenceTimes p hr ν a :=
      ⟨by linarith, z, hz, cz, (he ⟨le_rfl, ht.le⟩).trans h₀⟩
    have h := le_csSup hb hmem'
    dsimp [m] at h
    linarith

private theorem subcritical_mild_mono {hr : r ≠ ∞} {ν s t : ℝ} {a : Lp E r (volume : Measure E)}
    {u : ℝ → Lp E r (volume : Measure E)} (hu : IsNavierStokesMildSolution p hr ν t a u)
    (hst : s ≤ t) : IsNavierStokesMildSolution p hr ν s a u :=
  (isNavierStokesMildSolution_iff hr).2 fun q hq ↦
    (isNavierStokesMildSolution_iff hr).1 hu q ⟨hq.1, hq.2.trans hst⟩

private theorem subcritical_time_mem_of_le {hr : r ≠ ∞} {ν s t : ℝ}
    {a : Lp E r (volume : Measure E)}
    (ht : t ∈ subcriticalExistenceTimes p hr ν a) (hs : 0 ≤ s) (hst : s ≤ t) :
    s ∈ subcriticalExistenceTimes p hr ν a := by
  obtain ⟨-, u, hu, cu, h₀⟩ := ht
  exact ⟨hs, u, subcritical_mild_mono hu hst, cu.mono (Icc_subset_Icc_right hst), h₀⟩

/-- Local uniqueness selects a single path defined consistently on every admissible horizon. -/
theorem exists_subcritical_solution_on_existenceTimes (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hr : r ≠ ∞) {ν : ℝ} (hν : 0 < ν) (a : Lp E r (volume : Measure E)) :
    ∃ u : ℝ → Lp E r (volume : Measure E), u 0 = a ∧
      ∀ T ∈ subcriticalExistenceTimes p hr ν a, IsNavierStokesMildSolution p hr ν T a u ∧
        ContinuousOn u (Icc 0 T) ∧ ∀ v : ℝ → Lp E r (volume : Measure E),
          IsNavierStokesMildSolution p hr ν T a v → ContinuousOn v (Icc 0 T) → v 0 = a →
          EqOn u v (Icc 0 T) := by
  classical
  let times := subcriticalExistenceTimes p hr ν a
  let u (t : ℝ) := if h : t ∈ times then h.2.choose t else a
  have h₀ : u 0 = a := by
    by_cases h : 0 ∈ times
    · simpa only [u, dite_eq_left h] using h.2.choose_spec.2.2
    · simp [u, h]
  refine ⟨u, h₀, ?_⟩
  intro T hT
  have he (v : ℝ → Lp E r (volume : Measure E)) (hv : IsNavierStokesMildSolution p hr ν T a v)
      (cv : ContinuousOn v (Icc 0 T)) (hv₀ : v 0 = a) : EqOn u v (Icc 0 T) := by
    intro t ht
    obtain rfl | htpos := ht.1.eq_or_lt
    · exact h₀.trans hv₀.symm
    have ht' : t ∈ times := subcritical_time_mem_of_le hT ht.1 ht.2
    rw [show u t = ht'.2.choose t by simp [u, ht']]
    have cw : ContinuousOn (fun s : ℝ ↦ s ^ (1 / 4 : ℝ)) (Icc 0 t) :=
      (show Continuous (fun s : ℝ ↦ s ^ (1 / 4 : ℝ)) by fun_prop).continuousOn
    exact ht'.2.choose_spec.1.eqOn (subcritical_mild_mono hv ht.2) hd hν
      (cw.smul ht'.2.choose_spec.2.1) (cw.smul (cv.mono (Icc_subset_Icc_right ht.2)))
      ⟨htpos, le_rfl⟩
  obtain ⟨-, v, hv, cv, hv₀⟩ := hT
  have h := he v hv cv hv₀
  refine ⟨(isNavierStokesMildSolution_iff hr).2 ?_, cv.congr h, he⟩
  intro t ht
  have hD : oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t =
      oseenDuhamel (ENNReal.HolderTriple.le r r p) ν v v t := by
    simp only [oseenDuhamel_def]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1.le] at hs
    dsimp only
    rw [h ⟨hs.1, hs.2.trans ht.2⟩]
  rw [h (Ioc_subset_Icc_self ht), hD]
  exact (isNavierStokesMildSolution_iff hr).1 hv t ht

private theorem tendsto_norm_of_time_mul_pow_bound {F : Type*} [SeminormedAddCommGroup F]
    {u : ℝ → F} {T C : ℝ} (hT : 0 < T) (hC : 0 < C)
    (hrate : ∀ t ∈ Ioo 0 T, C ≤ (T - t) * ‖u t‖ ^ 4) :
    Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T) atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  let K := |b| ^ 4 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hδ := div_pos hC hK
  filter_upwards [Ioo_mem_nhdsLT hT, Ioo_mem_nhdsLT (sub_lt_self T hδ)] with t ht ht'
  by_contra! hsmall
  have hn : ‖u t‖ ^ 4 ≤ |b| ^ 4 := by gcongr; exact hsmall.le.trans (le_abs_self b)
  have hlt : T - t < C / K := by linarith [ht'.1]
  have htop := (lt_div_iff₀ hK).1 hlt
  have hb := hrate t ht
  have he := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr ht.2.le)
  dsimp [K] at htop
  nlinarith [ht.2]

private theorem lintegral_enorm_pow_eq_top_of_time_mul_pow_bound {F : Type*}
    [SeminormedAddCommGroup F] {u : ℝ → F} {T C : ℝ} (hT : 0 < T) (hC : 0 < C)
    (hrate : ∀ t ∈ Ioo 0 T, C ≤ (T - t) * ‖u t‖ ^ 4) :
    ∫⁻ t in Ioo 0 T, ‖u t‖ₑ ^ 4 = ∞ := by
  by_contra hn
  have hnon : 0 ≤ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ C / (T - t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact div_nonneg hC.le (sub_nonneg.mpr ht.2.le)
  have hb : ∫⁻ t in Ioo 0 T, ENNReal.ofReal (C / (T - t)) ≤ ∫⁻ t in Ioo 0 T, ‖u t‖ₑ ^ 4 := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have h := (div_le_iff₀ (sub_pos.mpr ht.2)).2 (show C ≤ ‖u t‖ ^ 4 * (T - t) by
      simpa only [mul_comm] using hrate t ht)
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using ENNReal.ofReal_le_ofReal h
  have hi : IntegrableOn (fun t ↦ C / (T - t)) (Ioo 0 T) :=
    ⟨(show Measurable (fun t : ℝ ↦ C / (T - t)) by fun_prop).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnon).2 (hb.trans_lt (lt_top_iff_ne_top.mpr hn))⟩
  have hj : IntervalIntegrable (fun t ↦ (T - t)⁻¹) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    simpa only [IntegrableOn, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] using
      hi.const_mul C⁻¹
  have hk : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 T := by
    simpa using (hj.comp_sub_left T).symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le] at hk
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo 0 T) := by
    simpa only [Real.rpow_neg_one] using hk
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hT).1 hpow)

variable (E p r) in
/-- **Subcritical maximal-lifespan alternative.** A single path solves the mild equation on every
admissible interval. Unbounded existence times give a global solution. Otherwise their supremum
is positive and excluded. The norm tends to infinity from the left with
`(T - t) ‖u(t)‖⁴ ≥ c ν³` throughout the positive interval of existence, and its fourth power
has infinite time integral. -/
theorem exists_subcritical_maximal_solution (hd : (Module.finrank ℝ E : ℝ≥0∞) = p) (hr : r ≠ ∞) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ν : ℝ}, 0 < ν → ∀ a : Lp E r (volume : Measure E),
      ∃ u : ℝ → Lp E r (volume : Measure E), u 0 = a ∧
      let S := subcriticalExistenceTimes p hr ν a
      (∀ t ∈ S, IsNavierStokesMildSolution p hr ν t a u ∧ ContinuousOn u (Icc 0 t)) ∧
      (¬ BddAbove S → S = Ici 0) ∧ (BddAbove S → 0 < sSup S ∧ S = Ico 0 (sSup S) ∧
        (∀ t ∈ Ioo 0 (sSup S), c * ν ^ 3 ≤ (sSup S - t) * ‖u t‖ ^ 4) ∧
        Tendsto (fun t ↦ ‖u t‖) (𝓝[<] (sSup S)) atTop ∧
        ∫⁻ t in Ioo 0 (sSup S), ‖u t‖ₑ ^ 4 = ∞) := by
  obtain ⟨c, hc, hbound⟩ := exists_subcritical_lifespan_bound E p r hd hr
  refine ⟨c, hc, ?_⟩
  intro ν hν a
  obtain ⟨u, h₀, hu⟩ := exists_subcritical_solution_on_existenceTimes hd hr hν a
  obtain ⟨⟨t₀, ht₀, ht₀pos⟩, hrate⟩ := hbound hν a
  let S := subcriticalExistenceTimes p hr ν a
  refine ⟨u, h₀, fun t ht ↦ ⟨(hu t ht).1, (hu t ht).2.1⟩, ?_, ?_⟩
  · intro hn
    ext t
    refine ⟨fun ht ↦ ht.1, fun ht ↦ ?_⟩
    obtain ⟨b, hb, htb⟩ := not_bddAbove_iff.mp hn t
    exact subcritical_time_mem_of_le hb ht htb.le
  · intro hb
    have hpos : 0 < sSup S := lt_csSup_of_lt hb ht₀ ht₀pos
    have hC : 0 < c * ν ^ 3 := by positivity
    have hmax : sSup S ∉ S := by
      intro h
      have H := hrate hb hpos (hu _ h).1 (hu _ h).2.1 h₀
      change c * ν ^ 3 ≤ (sSup S - sSup S) * _ at H
      simp only [sub_self, zero_mul] at H
      exact hC.not_ge H
    have he : S = Ico 0 (sSup S) := by
      ext t
      refine ⟨fun h ↦ ⟨h.1, (le_csSup hb h).lt_of_ne (fun he ↦ hmax (he ▸ h))⟩, fun h ↦ ?_⟩
      obtain ⟨b, hb', htb⟩ := exists_lt_of_lt_csSup ⟨_, ht₀⟩ h.2
      exact subcritical_time_mem_of_le hb' h.1 htb.le
    have H (t : ℝ) (ht : t ∈ Ioo 0 (sSup S)) : c * ν ^ 3 ≤ (sSup S - t) * ‖u t‖ ^ 4 := by
      have hm : t ∈ S := he ▸ ⟨ht.1.le, ht.2⟩
      exact hrate hb ht.1 (hu t hm).1 (hu t hm).2.1 h₀
    exact ⟨hpos, he, H, tendsto_norm_of_time_mul_pow_bound hpos hC H,
      lintegral_enorm_pow_eq_top_of_time_mul_pow_bound hpos hC H⟩

end TauCeti
