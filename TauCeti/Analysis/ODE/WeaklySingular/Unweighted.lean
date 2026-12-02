/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.WeaklySingular.Basic
public import TauCeti.Analysis.Normed.Operator.QuadraticCorrection.BilinearFixedPoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Quadratic Volterra equations on unweighted continuous paths

For an operator kernel bounded by `C t^(-a)` with `0 < a < 1`, the quadratic integral operator
has norm bounded by a constant times `T^(1-a)` on continuous paths over `[0,T]`.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory Set

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {T a C K : ℝ} {S : ℝ → Y →L[ℝ] X} (B : X →L[ℝ] X →L[ℝ] Y)

private noncomputable def intervalPath (hT : 0 ≤ T) (w : C(Icc 0 T, X)) (t : ℝ) : X :=
  w (projIcc 0 T hT t)

omit [NormedSpace ℝ X] in
private theorem intervalPath_continuous (hT : 0 ≤ T) (w : C(Icc 0 T, X)) :
    Continuous (intervalPath hT w) := w.continuous.comp continuous_projIcc

private theorem continuousOn_weighted_bilinear_intervalPath (ha : a < 1) (hT : 0 ≤ T)
    (w z : C(Icc 0 T, X)) :
    ContinuousOn (fun s ↦ s ^ (1 - a) • B (intervalPath hT w s) (intervalPath hT z s))
      (Icc 0 T) := by
  have hcont := (B.continuous.comp (intervalPath_continuous hT w)).clm_apply
    (intervalPath_continuous hT z)
  exact (Real.continuous_rpow_const (by linarith : 0 ≤ 1 - a)).continuousOn.smul hcont.continuousOn

private theorem exists_unweighted_duhamel_bilin (ha₀ : 0 < a) (ha : a < 1) (hT : 0 ≤ T)
    (hS : ∀ y, ContinuousOn (S · y) (Ioi 0)) (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-a))
    (hK : 0 ≤ K) (hB : ∀ x y, ‖B x y‖ ≤ K * ‖x‖ * ‖y‖) :
    ∃ D : C(Icc 0 T, X) →L[ℝ] C(Icc 0 T, X) →L[ℝ] C(Icc 0 T, X),
      (∀ w z, ‖D w z‖ ≤ C * beta a (1 - a) * T ^ (1 - a) * K * ‖w‖ * ‖z‖) ∧
      ∀ w z (t : Icc 0 T), D w z t =
        ∫ s in 0..(t : ℝ), S (t - s) (B (intervalPath hT w s) (intervalPath hT z s)) := by
  have hzero : a + (1 - a) - 1 = 0 := by ring
  let F (w z : C(Icc 0 T, X)) s := B (intervalPath hT w s) (intervalPath hT z s)
  have hcont (w z : C(Icc 0 T, X)) : ContinuousOn
      (fun t ↦ ∫ s in 0..t, S (t - s) (F w z s)) (Icc 0 T) := by
    simpa only [hzero, Real.rpow_zero, one_smul] using continuousOn_rpow_smul_integral_clm_apply
      hS hSC (continuousOn_weighted_bilinear_intervalPath B ha hT w z) ha (by linarith)
      (by linarith)
  have hint (w z : C(Icc 0 T, X)) (t : Icc 0 T) :
      IntervalIntegrable (fun s ↦ S (t - s) (F w z s)) volume 0 t :=
    intervalIntegrable_clm_apply_of_norm_le_rpow hS hSC
      (continuousOn_weighted_bilinear_intervalPath B ha hT w z) ha (by linarith) t.property
  let I (w z : C(Icc 0 T, X)) : C(Icc 0 T, X) :=
    ⟨_, continuousOn_iff_continuous_domRestrict.mp (hcont w z)⟩
  let D : C(Icc 0 T, X) →ₗ[ℝ] C(Icc 0 T, X) →ₗ[ℝ] C(Icc 0 T, X) :=
    LinearMap.mk₂ ℝ I
      (fun w v z ↦ ContinuousMap.ext fun t ↦ by
        simpa [I, F, intervalPath, map_add, add_apply] using
          intervalIntegral.integral_add (hint w z t) (hint v z t))
      (fun c w z ↦ ContinuousMap.ext fun t ↦ by
        simp [I, F, intervalPath, map_smul, smul_apply, intervalIntegral.integral_smul])
      (fun w z v ↦ ContinuousMap.ext fun t ↦ by
        simpa [I, F, intervalPath, map_add] using
          intervalIntegral.integral_add (hint w z t) (hint w v t))
      (fun c w z ↦ ContinuousMap.ext fun t ↦ by
        simp [I, F, intervalPath, map_smul, intervalIntegral.integral_smul])
  have hC := nonneg_of_norm_le_rpow hSC
  have hβ := (beta_pos ha₀ (sub_pos.mpr ha)).le
  have hD (w z : C(Icc 0 T, X)) : ‖D w z‖ ≤
      C * beta a (1 - a) * T ^ (1 - a) * K * ‖w‖ * ‖z‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    have hbound (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
        ‖s ^ (1 - a) • F w z s‖ ≤ T ^ (1 - a) * (K * ‖w‖ * ‖z‖) := by
      rw [norm_smul_of_nonneg (Real.rpow_nonneg hs.1 _)]
      exact mul_le_mul (Real.rpow_le_rpow hs.1 (hs.2.trans t.property.2) (by linarith))
        ((hB _ _).trans (by gcongr <;> apply ContinuousMap.norm_coe_le_norm))
        (norm_nonneg _) (Real.rpow_nonneg hT _)
    have h := norm_rpow_smul_integral_clm_apply_le_beta ha (by linarith : 1 - a < 1)
      hSC t.property.1 hbound
    change ‖∫ s in 0..(t : ℝ), S (t - s) (F w z s)‖ ≤ _
    simpa only [hzero, Real.rpow_zero, one_smul, sub_sub_cancel, mul_assoc] using h
  exact ⟨D.mkContinuous₂ _ hD, hD, fun _ _ _ ↦ rfl⟩

/-- A quadratic Volterra equation on continuous, unweighted paths with an integrably singular
kernel has a solution of norm at most twice the free term bound on every sufficiently short
interval. The time scale is explicit in the smallness condition. -/
theorem exists_continuousOn_eq_add_integral_clm_apply_bilin [CompleteSpace X]
    (ha₀ : 0 < a) (ha : a < 1) (hT : 0 ≤ T)
    (hS : ∀ y, ContinuousOn (S · y) (Ioi 0)) (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-a))
    (hK : 0 ≤ K) (hB : ∀ x y, ‖B x y‖ ≤ K * ‖x‖ * ‖y‖)
    {U : ℝ → X} {M : ℝ} (hU : ContinuousOn U (Icc 0 T))
    (hM : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ M)
    (hsmall : 4 * (C * beta a (1 - a) * T ^ (1 - a) * K) * M < 1) :
    ∃ u : ℝ → X, ContinuousOn u (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, ‖u t‖ ≤ 2 * M) ∧
      ∀ t ∈ Icc 0 T, u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s)) := by
  obtain ⟨D, hD, hDt⟩ := exists_unweighted_duhamel_bilin B ha₀ ha hT hS hSC hK hB
  let v : C(Icc 0 T, X) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hU⟩
  have hM₀ := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hv : ‖v‖ ≤ M := (ContinuousMap.norm_le _ hM₀).2 fun t ↦ hM _ t.property
  have hC := nonneg_of_norm_le_rpow hSC
  have hβ := (beta_pos ha₀ (sub_pos.mpr ha)).le
  obtain ⟨w, hw, hwM, -⟩ := D.exists_add_apply_apply_eq (by positivity) hD (a := v)
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_lt hsmall)
  refine ⟨intervalPath hT w, (intervalPath_continuous hT w).continuousOn, fun t _ ↦
    (ContinuousMap.norm_coe_le_norm _ _).trans (hwM.trans (by gcongr)), fun t ht ↦ ?_⟩
  have heq := DFunLike.congr_fun hw ⟨t, ht⟩
  rw [ContinuousMap.add_apply, hDt] at heq
  simpa [intervalPath, projIcc_of_mem hT ht, v] using heq.symm

/-- Integrating a pointwise `(t-s)^{-a}` bound gains `t^{1-a}/(1-a)`. -/
private theorem norm_intervalIntegral_le_rpow_sub {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : ℝ → G} {t a M : ℝ} (ht : 0 ≤ t) (ha : a < 1)
    (hf : ∀ s ∈ Ioo 0 t, ‖f s‖ ≤ (t - s) ^ (-a) * M) :
    ‖∫ s in 0..t, f s‖ ≤ t ^ (1 - a) / (1 - a) * M := by
  have ha' : -1 < -a := by linarith
  have hI : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-a)) volume 0 t := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.intervalIntegrable_rpow' (a := t) (b := 0) ha').comp_sub_left t
  calc
    _ ≤ ∫ s in 0..t, (t - s) ^ (-a) * M := by
      apply intervalIntegral.norm_integral_le_of_norm_le ht _ (hI.mul_const M)
      filter_upwards [Measure.ae_ne volume t] with s hst hs
      exact hf s ⟨hs.1, hs.2.lt_of_ne hst⟩
    _ = _ := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ (-a)) t, sub_self, sub_zero,
        integral_rpow (Or.inl ha'), Real.zero_rpow (by linarith : -a + 1 ≠ 0), sub_zero,
        show -a + 1 = 1 - a by ring]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A continuous quadratic Volterra solution with smallness measured only by a projected norm.
The full norm of the free path may be arbitrary. The two mixed estimates control contraction
in the full Banach space, and the projected estimate bounds the derivative component separately. -/
theorem exists_continuousOn_eq_add_integral_clm_apply_bilin_of_seminorm
    [CompleteSpace X] [CompleteSpace Z] (P : X →L[ℝ] Z)
    (ha₀ : 0 < a) (ha : a < 1) (hT : 0 ≤ T)
    (hS : ∀ y, ContinuousOn (S · y) (Ioi 0)) (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-a))
    (hK : 0 ≤ K)
    (hB : ∀ t, 0 < t → ∀ x y, ‖P (S t (B x y))‖ ≤ K * t ^ (-a) * (‖P x‖ * ‖P y‖) ∧
      ‖S t (B x y)‖ ≤ K * t ^ (-a) * (‖P x‖ * ‖y‖) ∧
      ‖S t (B x y)‖ ≤ K * t ^ (-a) * (‖x‖ * ‖P y‖))
    {U : ℝ → X} {M N : ℝ} (hU : ContinuousOn U (Icc 0 T))
    (hM : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ M) (hN : ∀ t ∈ Icc 0 T, ‖P (U t)‖ ≤ N)
    (hsmall : 4 * (T ^ (1 - a) / (1 - a) * K) * N < 1) :
    ∃ u : ℝ → X, ContinuousOn u (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, ‖u t‖ ≤ 2 * M) ∧
      (∀ t ∈ Icc 0 T, ‖P (u t)‖ ≤ 2 * N) ∧
      (∀ t ∈ Icc 0 T, IntervalIntegrable (fun s ↦ S (t - s) (B (u s) (u s))) volume 0 t) ∧
      ∀ t ∈ Icc 0 T, u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s)) := by
  obtain ⟨D, -, hD⟩ := exists_unweighted_duhamel_bilin B ha₀ ha hT hS hSC
    (norm_nonneg B) B.le_opNorm₂
  let L := ContinuousLinearMap.compLeftContinuous ℝ (Icc 0 T) P
  let v : C(Icc 0 T, X) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hU⟩
  let η := T ^ (1 - a) / (1 - a) * K
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hP (w : C(Icc 0 T, X)) (t : Icc 0 T) : ‖P (w t)‖ ≤ ‖L w‖ :=
    ContinuousMap.norm_coe_le_norm (L w) t
  have hfix (Q : X →L[ℝ] Z) (w z : C(Icc 0 T, X)) {A : ℝ} (hA : 0 ≤ A)
      (hq : ∀ t, 0 < t → ∀ s, ‖Q (S t (B (intervalPath hT w s) (intervalPath hT z s)))‖ ≤
        K * t ^ (-a) * A) (t : Icc 0 T) : ‖Q (D w z t)‖ ≤ η * A := by
    have hint := intervalIntegrable_clm_apply_of_norm_le_rpow hS hSC
      (continuousOn_weighted_bilinear_intervalPath B ha hT w z) ha (by linarith) t.property
    rw [hD, ← Q.intervalIntegral_comp_comm hint]
    apply (norm_intervalIntegral_le_rpow_sub t.property.1 ha (M := K * A) ?_).trans
    · dsimp [η]
      rw [← mul_assoc]
      gcongr <;> first | exact t.property.1 | exact t.property.2
    · intro s hs
      exact (hq _ (sub_pos.2 hs.2) s).trans_eq (by ring)
  have hall (w z : C(Icc 0 T, X)) {A : ℝ} (hA : 0 ≤ A)
      (hq : ∀ t, 0 < t → ∀ s, ‖S t (B (intervalPath hT w s) (intervalPath hT z s))‖ ≤
        K * t ^ (-a) * A) : ‖D w z‖ ≤ η * A := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hη hA)).2
    intro t
    rw [hD]
    apply (norm_intervalIntegral_le_rpow_sub t.property.1 ha (M := K * A) ?_).trans
    · dsimp [η]
      rw [← mul_assoc]
      gcongr <;> first | exact t.property.1 | exact t.property.2
    · intro s hs
      exact (hq _ (sub_pos.2 hs.2) s).trans_eq (by ring)
  have hDp (w z : C(Icc 0 T, X)) : ‖L (D w z)‖ ≤ η * ‖L w‖ * ‖L z‖ := by
    rw [mul_assoc]
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    apply hfix P w z (by positivity) _ t
    intro t ht s
    exact (hB t ht _ _).1.trans (by gcongr <;> apply hP)
  have hDl (w z : C(Icc 0 T, X)) : ‖D w z‖ ≤ η * ‖L w‖ * ‖z‖ := by
    rw [mul_assoc]
    apply hall w z (by positivity)
    intro t ht s
    exact (hB t ht _ _).2.1.trans (by
      gcongr
      · apply hP
      · apply ContinuousMap.norm_coe_le_norm)
  have hDr (w z : C(Icc 0 T, X)) : ‖D w z‖ ≤ η * ‖w‖ * ‖L z‖ := by
    rw [mul_assoc]
    apply hall w z (by positivity)
    intro t ht s
    exact (hB t ht _ _).2.2.trans (by
      gcongr
      · apply ContinuousMap.norm_coe_le_norm
      · apply hP)
  have hv : ‖v‖ ≤ M := (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩))).2
    fun t ↦ hM _ t.property
  have hvP : ‖L v‖ ≤ N :=
    (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hN 0 ⟨le_rfl, hT⟩))).2 fun t ↦ hN _ t.property
  obtain ⟨w, hw, hwp, hwm, -⟩ := D.exists_add_apply_apply_eq_of_seminorm
    (p := (normSeminorm ℝ _).comp L.toLinearMap) (continuous_norm.comp L.continuous)
    hη hDp hDl hDr ((mul_le_mul_of_nonneg_left hvP (by positivity)).trans_lt hsmall)
  refine ⟨intervalPath hT w, (intervalPath_continuous hT w).continuousOn, fun t _ ↦
    (ContinuousMap.norm_coe_le_norm _ _).trans (hwm.trans (by gcongr)), fun t _ ↦
    (hP w _).trans (hwp.trans (by change 2 * ‖L v‖ ≤ 2 * N; gcongr)), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact intervalIntegrable_clm_apply_of_norm_le_rpow hS hSC
      (continuousOn_weighted_bilinear_intervalPath B ha hT w w) ha (by linarith) ht
  have heq := DFunLike.congr_fun hw ⟨t, ht⟩
  rw [ContinuousMap.add_apply, hD] at heq
  simpa [intervalPath, projIcc_of_mem hT ht, v] using heq.symm

/-- A component of a continuous Volterra solution is controlled by its own free component
when the other factor in the quadratic term is small. -/
theorem norm_clm_apply_le_two_mul_of_eq_add_integral [CompleteSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (Q : X →L[ℝ] Z) {U u : ℝ → X} {M k : ℝ} (hT : 0 ≤ T) (ha : a < 1)
    (hu : ContinuousOn u (Icc 0 T)) (hM : ∀ t ∈ Icc 0 T, ‖Q (U t)‖ ≤ M)
    (hI : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s ↦ S (t - s) (B (u s) (u s))) volume 0 t)
    (heq : ∀ t ∈ Icc 0 T, u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s)))
    (hk : 0 ≤ k) (hsmall : T ^ (1 - a) / (1 - a) * k ≤ 1 / 2)
    (hb : ∀ t ∈ Icc 0 T, ∀ s ∈ Ioo 0 t,
      ‖Q (S (t - s) (B (u s) (u s)))‖ ≤ (t - s) ^ (-a) * (k * ‖Q (u s)‖)) :
    ∀ t ∈ Icc 0 T, ‖Q (u t)‖ ≤ 2 * M := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT)
    (Q.continuous.comp_continuousOn hu).norm
  have hD : ‖Q (∫ s in 0..t, S (t - s) (B (u s) (u s)))‖ ≤
      (1 / 2 : ℝ) * ‖Q (u t)‖ := by
    rw [← Q.intervalIntegral_comp_comm (hI t ht)]
    apply (norm_intervalIntegral_le_rpow_sub ht.1 ha (M := k * ‖Q (u t)‖) ?_).trans
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) (by linarith))
        hk).trans hsmall) (norm_nonneg _)
    · intro s hs
      exact (hb t ht s hs).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hmax ⟨hs.1.le, hs.2.le.trans ht.2⟩) hk) (Real.rpow_nonneg (sub_nonneg.2 hs.2.le) _))
  have h := congrArg Q (heq t ht)
  rw [map_add] at h
  have hh := (congrArg norm h).le.trans (norm_add_le _ _)
  intro x hx
  exact (hmax hx).trans (show ‖Q (u t)‖ ≤ 2 * M by linarith [hM t ht])

end TauCeti
