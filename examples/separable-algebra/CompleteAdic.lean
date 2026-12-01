import CompleteChecks
import Mathlib.RingTheory.AdicCompletion.Basic

/-! # The standard commutative adic completeness class supplies the representative property -/

namespace HochschildLift

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

theorem completePowerQuotients_of_isAdicComplete (I : Ideal A) [IsAdicComplete I A] :
    CompletePowerQuotients K I := by
  intro x hx
  choose r hr using fun n ↦ Ideal.Quotient.mk_surjective (x n)
  have hc {m n : ℕ} (hmn : m ≤ n) :
      Ideal.Quotient.mk (I ^ (m + 1)) (r m) = Ideal.Quotient.mk _ (r n) :=
    (hr m).trans (residue_of_le I x hx hmn (hr n)).symm
  have hcauchy {m n : ℕ} (hmn : m ≤ n) : r m ≡ r n [SMOD (I ^ m • ⊤ : Submodule A A)] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right (Nat.le_succ m) (Ideal.Quotient.eq.mp (hc hmn))
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) r @hcauchy
  have hrep (n : ℕ) : Ideal.Quotient.mk (I ^ (n + 1)) L = x n := by
    have hh := hL (n + 1)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hh
    exact (Ideal.Quotient.eq.mpr hh).symm.trans (residue_of_le I x hx (Nat.le_succ n) (hr _))
  refine ⟨L, hrep, fun b hb ↦ (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact Ideal.pow_le_pow_right (Nat.le_succ n)
    (Ideal.Quotient.eq.mp ((hb n).trans (hrep n).symm))

end HochschildLift
