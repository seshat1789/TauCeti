module

public import TauCeti.Probability.HiddenMarkovModel.Trajectory

/-! # Forward-filter normalization along the infinite HMM trajectory -/

public section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace TauCeti.HMM
variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y) (y : ℕ → Y)

/-- The forward weights normalized by the observation likelihood. -/
def filter (n : ℕ) (s : S) : ℝ≥0∞ := M.forward y n s / M.likelihood y n

/-- The filter sums to one at observations of positive finite likelihood. -/
theorem filter_sum {n : ℕ} (h0 : M.likelihood y n ≠ 0) (htop : M.likelihood y n ≠ ∞) :
    (∑' s, M.filter y n s) = 1 := by
  simp only [filter, div_eq_mul_inv, ENNReal.tsum_mul_right, ← likelihood_eq_tsum_forward]
  exact ENNReal.mul_inv_cancel h0 htop

/-- Zero likelihood forces every forward weight and filter entry to vanish. -/
theorem filter_of_zero {n : ℕ} (h : M.likelihood y n = 0) : M.filter y n = 0 := by
  have hf := tsum_eq_zero_iff.mp ((M.likelihood_eq_tsum_forward y n).symm.trans h)
  funext s
  simp [filter, hf s]

/-- At infinite likelihood the extended-real division convention gives the zero filter. -/
theorem filter_of_top {n : ℕ} (h : M.likelihood y n = ∞) : M.filter y n = 0 := by
  funext s
  simp [filter, h]

/-- The first likelihood, followed by each predictive emission density. -/
def normalizer : ℕ → ℝ≥0∞
  | 0 => M.likelihood y 0
  | n+1 => ∑' s, (∑' r, M.filter y n r * M.trans r s) * M.dens s (y (n+1))

private theorem predicted_mul {n : ℕ} (hn : M.likelihood y n ≠ ∞) (s : S) :
    ((∑' r, M.filter y n r * M.trans r s) * M.dens s (y (n + 1))) * M.likelihood y n =
      M.forward y (n + 1) s := by
  by_cases hz : M.likelihood y n = 0
  · have hf := tsum_eq_zero_iff.mp ((M.likelihood_eq_tsum_forward y n).symm.trans hz)
    simp [hz, forward_succ, hf]
  · have hcancel := ENNReal.inv_mul_cancel hz hn
    rw [forward_succ]
    simp only [filter, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro r
    calc
      _ = (M.forward y n r * M.trans r s * M.dens s (y (n + 1))) *
          ((M.likelihood y n)⁻¹ * M.likelihood y n) := by ac_rfl
      _ = _ := by rw [hcancel, mul_one]

/-- One predictive normalizer updates the likelihood, also when the previous likelihood is zero. -/
theorem normalizer_mul_likelihood {n : ℕ} (hn : M.likelihood y n ≠ ∞) :
    M.normalizer y (n + 1) * M.likelihood y n = M.likelihood y (n + 1) := by
  rw [normalizer, ← ENNReal.tsum_mul_right, likelihood_eq_tsum_forward M y (n + 1)]
  exact tsum_congr (predicted_mul M y hn)

/-- The next filter is predicted, emission-weighted, and divided by the new normalizer. -/
theorem filter_succ {n : ℕ} (hn : M.likelihood y n ≠ ∞) (s : S) :
    M.filter y (n + 1) s =
      (∑' r, M.filter y n r * M.trans r s) * M.dens s (y (n + 1)) / M.normalizer y (n + 1) := by
  by_cases hz : M.likelihood y n = 0
  · have hf := M.filter_of_zero y hz
    have hznext : M.likelihood y (n + 1) = 0 := by
      rw [← M.normalizer_mul_likelihood y hn, hz, mul_zero]
    simp [hf, M.filter_of_zero y hznext]
  · change M.forward y (n + 1) s / M.likelihood y (n + 1) = _
    rw [← M.predicted_mul y hn s, ← M.normalizer_mul_likelihood y hn,
      ENNReal.mul_div_mul_right _ _ hz hn]

/-- The full likelihood equals the product of successive predictive normalizers. -/
theorem likelihood_eq_prod_normalizer (n : ℕ) (h : ∀ t < n, M.likelihood y t ≠ ∞) :
    M.likelihood y n = ∏ t ∈ Finset.range (n + 1), M.normalizer y t := by
  induction n with
  | zero => simp [normalizer]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih (fun t ht ↦ h t (by omega)), mul_comm,
      normalizer_mul_likelihood _ _ (h n (by omega))]

/-- The likelihood is measurable as a function of the finite observation record. -/
theorem measurable_likelihood_record [Countable S] (n : ℕ) :
    Measurable fun w : Fin (n + 1) → Y ↦ M.likelihood (fun t ↦ w (Fin.clamp t n)) n := by
  simp_rw [likelihood_eq_tsum_jointDensity]
  exact Measurable.tsum fun x ↦ M.measurable_jointDensity_clamp _ n

/-- Under the observation-prefix law of the infinite pair process, the filter sums to one
almost everywhere. -/
theorem ae_filter_sum [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    [SigmaFinite M.ref] (n : ℕ) :
    ∀ᵐ w ∂(M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ (p i.val).2)),
      (∑' s, M.filter (fun t ↦ w (Fin.clamp t n)) n s) = 1 := by
  let L (w : Fin (n + 1) → Y) := M.likelihood (fun t ↦ w (Fin.clamp t n)) n
  let μ := Measure.pi fun _ : Fin (n + 1) ↦ M.ref
  have hm : Measurable L := M.measurable_likelihood_record n
  have hnorm : ∫⁻ w, L w ∂μ = 1 := by
    have q := M.jointLaw_map_obs n
    have hu := congrArg (fun ν : Measure (Fin (n + 1) → Y) ↦ ν Set.univ) q
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    exact hu.symm
  rw [jointLaw_map_obs, ae_withDensity_iff hm]
  filter_upwards [ae_lt_top hm (by rw [hnorm]; simp)] with w hw
  exact fun h0 ↦ M.filter_sum _ h0 hw.ne

end TauCeti.HMM
