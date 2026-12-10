import TauCeti.Probability.Sampling.Stratified
import Mathlib.Data.Fintype.Lattice

/-! # Optimal integer Neyman allocation by one-draw exchanges -/

namespace ProbabilityTheory

/-- Bounding the one-draw addition and deletion prices at a feasible count bounds every
finite change of that count. A zero lower bound permits only a zero weight. -/
theorem neyman_integer_support {a p : ℝ} {l n m : ℕ} (hn : l ≤ n) (hm : l ≤ m)
    (hz : l = 0 → a = 0)
    (hadd : a ^ 2 / ((n : ℝ) * (n + 1)) ≤ p)
    (hdel : l < n → p ≤ a ^ 2 / ((n : ℝ) * (n - 1))) :
    -p * ((m : ℝ) - n) ≤ a ^ 2 / m - a ^ 2 / n := by
  by_cases ha : a = 0
  · subst a
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hadd hdel ⊢
    rcases le_or_gt n m with h | h
    · have h' : (n : ℝ) ≤ m := by exact_mod_cast h
      nlinarith [mul_nonneg hadd (sub_nonneg.mpr h')]
    · have hp := hdel (hm.trans_lt h)
      have := le_antisymm hp hadd
      simp [this]
  have hl : 0 < l := Nat.pos_of_ne_zero (fun h ↦ ha (hz h))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hl.trans_le hn
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hl.trans_le hm
  have diff : a ^ 2 / m - a ^ 2 / n =
      -(a ^ 2 / ((n : ℝ) * m)) * ((m : ℝ) - n) := by
    field_simp
    ring
  rw [diff]
  rcases lt_trichotomy n m with h | rfl | h
  · have step : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    have hc : a ^ 2 / ((n : ℝ) * m) ≤ a ^ 2 / ((n : ℝ) * (n+1)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left step hn'.le)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hc.trans hadd)) (by linarith)
  · simp
  · have step : (m : ℝ) ≤ n - 1 := by
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith
    have hc : a ^ 2 / ((n : ℝ) * (n - 1)) ≤ a ^ 2 / ((n : ℝ) * m) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left step hn'.le)
    exact mul_le_mul_of_nonpos_right (neg_le_neg ((hdel (hm.trans_lt h)).trans hc)) (by linarith)

end ProbabilityTheory

namespace ProbabilityTheory

/-- A finite family of gains admits a common upper price below all eligible donor costs
whenever every gain is below each such cost. -/
theorem exists_price_of_forall_gain_le_cost {ι : Type*} [Finite ι]
    (gain cost : ι → ℝ) (donor : ι → Prop)
    (h : ∀ i j, donor j → gain i ≤ cost j) :
    ∃ p : ℝ, (∀ i, gain i ≤ p) ∧ ∀ j, donor j → p ≤ cost j := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he => exact ⟨0, fun i ↦ isEmptyElim i, fun j ↦ isEmptyElim j⟩
  | inr hn =>
    obtain ⟨i, hi⟩ := Finite.exists_max gain
    exact ⟨gain i, hi, h i⟩

end ProbabilityTheory

namespace ProbabilityTheory

theorem neyman_add_gain {a : ℝ} {l n : ℕ} (hn : l ≤ n) (hz : l = 0 → a = 0) :
    a ^ 2 / n - a ^ 2 / (n + 1 : ℕ) = a ^ 2 / ((n : ℝ) * (n + 1)) := by
  by_cases he : n = 0
  · simp [he, hz (by omega)]
  · push_cast
    have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero he
    field_simp
    ring

theorem neyman_remove_cost {a : ℝ} {l n : ℕ} (hn : l < n) (hz : l = 0 → a = 0) :
    a ^ 2 / (n - 1 : ℕ) - a ^ 2 / n = a ^ 2 / ((n : ℝ) * (n - 1)) := by
  by_cases he : l = 0
  · simp [hz he]
  · have hn' : 1 < n := by omega
    have hp : (1 : ℝ) < n := by exact_mod_cast hn'
    rw [Nat.cast_sub hn'.le, Nat.cast_one]
    field_simp
    ring

theorem neyman_add_gain_le_remove_cost {a : ℝ} {l n : ℕ} (hn : l < n) (hz : l = 0 → a = 0) :
    a ^ 2 / ((n : ℝ) * (n + 1)) ≤ a ^ 2 / ((n : ℝ) * (n - 1)) := by
  by_cases he : l = 0
  · simp [hz he]
  · have hn' : 1 < n := by omega
    have hp : (1 : ℝ) < n := by exact_mod_cast hn'
    apply div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by linarith) (by linarith))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end ProbabilityTheory

open Finset

namespace IntegerAllocation

theorem sum_transfer {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → ℕ → ℝ)
    (n : ι → ℕ) {i j : ι} (hij : i ≠ j) :
    let m := Function.update (Function.update n i (n i - 1)) j (n j + 1)
    (∑ k, F k (m k)) - ∑ k, F k (n k) =
      (F i (n i - 1) - F i (n i)) + (F j (n j + 1) - F j (n j)) := by
  intro m
  rw [← sum_sub_distrib]
  trans ∑ k, ((if k = i then F i (n i - 1) - F i (n i) else 0) +
    (if k = j then F j (n j + 1) - F j (n j) else 0))
  · apply sum_congr rfl
    intro k _
    by_cases hi : k = i
    · subst k
      simp [m, hij]
    by_cases hj : k = j
    · subst k
      simp [m, hi]
    simp [m, hi, hj]
  simp [sum_add_distrib]

theorem sum_le_of_supporting_price {ι : Type*} [Fintype ι] (F : ι → ℕ → ℝ)
    {n m : ι → ℕ} (p : ℝ) (budget : ∑ i, n i = ∑ i, m i)
    (support : ∀ i, -p * ((m i : ℝ) - n i) ≤ F i (m i) - F i (n i)) :
    ∑ i, F i (n i) ≤ ∑ i, F i (m i) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ support i
  have hb : ∑ i, (n i : ℝ) = ∑ i, (m i : ℝ) := by exact_mod_cast budget
  simpa only [← mul_sum, sum_sub_distrib, hb, sub_self, mul_zero, sub_nonneg] using h

/-- At a feasible minimum, moving one draw from an eligible donor to a different
stratum cannot decrease the total cost. -/
theorem gain_le_cost_of_minimal {ι : Type*} [Fintype ι] (F : ι → ℕ → ℝ)
    {n floor : ι → ℕ} (hn : ∀ k, floor k ≤ n k)
    (hmin : ∀ m : ι → ℕ, (∀ k, floor k ≤ m k) → (∑ k, m k) = ∑ k, n k →
      (∑ k, F k (n k)) ≤ ∑ k, F k (m k))
    {i j : ι} (hij : i ≠ j) (hi : floor i < n i) :
    F j (n j) - F j (n j + 1) ≤ F i (n i - 1) - F i (n i) := by
  classical
  let m := Function.update (Function.update n i (n i - 1)) j (n j + 1)
  have hm (k : ι) : floor k ≤ m k := by
    by_cases hj : k = j
    · subst k
      simpa [m] using (hn j).trans (Nat.le_succ _)
    by_cases hk : k = i
    · subst k
      simp [m, hj]
      omega
    simpa [m, hk, hj] using hn k
  have hb : (∑ k, m k) = ∑ k, n k := by
    have ht := sum_transfer (fun _ x ↦ (x : ℝ)) n hij
    change (∑ k, (m k : ℝ)) - ∑ k, (n k : ℝ) = _ at ht
    have hpos : 1 ≤ n i := by omega
    simp [Nat.cast_sub hpos] at ht
    exact_mod_cast (show (∑ k, (m k : ℝ)) = ∑ k, (n k : ℝ) by linarith)
  have ht := sum_transfer F n hij
  change (∑ k, F k (m k)) - ∑ k, F k (n k) = _ at ht
  linarith [hmin m hm hb]

end IntegerAllocation

namespace IntegerAllocation

open ProbabilityTheory

/-- A feasible allocation minimizes the fixed-budget Neyman variance exactly when no
one-draw transfer between distinct strata improves it. The floor is effective: it is
at least one on nonzero amplitudes. Both marginal formulas use real division at zero. -/
theorem optimal_iff_one_draw {ι : Type*} [Fintype ι] (a : ι → ℝ) (l n : ι → ℕ)
    (hn : ∀ i, l i ≤ n i) (hz : ∀ i, l i = 0 → a i = 0) :
    (∀ m : ι → ℕ, (∀ i, l i ≤ m i) → (∑ i, n i) = ∑ i, m i →
      ∑ i, (a i)^2 / (n i : ℝ) ≤ ∑ i, (a i)^2 / (m i : ℝ)) ↔
    ∀ i j, l i < n i → i ≠ j →
      (a j)^2 / ((n j : ℝ) * (n j + 1)) ≤ (a i)^2 / ((n i : ℝ) * (n i - 1)) := by
  classical
  constructor
  · intro h i j hd hij
    rw [← neyman_add_gain (hn j) (hz j), ← neyman_remove_cost hd (hz i)]
    exact gain_le_cost_of_minimal (fun k t ↦ (a k)^2 / (t : ℝ)) hn
      (fun m hm hb ↦ h m hm hb.symm) hij hd
  · intro h m hm budget
    obtain ⟨p, ha, hr⟩ := exists_price_of_forall_gain_le_cost
      (fun j ↦ (a j)^2 / ((n j : ℝ) * (n j + 1)))
      (fun i ↦ (a i)^2 / ((n i : ℝ) * (n i - 1))) (fun i ↦ l i < n i)
      (fun j i hd ↦ by
        by_cases hij : i = j
        · subst j
          exact neyman_add_gain_le_remove_cost hd (hz i)
        exact h i j hd hij)
    apply sum_le_of_supporting_price (fun i k ↦ (a i)^2 / (k : ℝ)) p budget
    exact fun i ↦ neyman_integer_support (hn i) (hm i) (hz i) (ha i) (hr i)

end IntegerAllocation

#print axioms IntegerAllocation.optimal_iff_one_draw
