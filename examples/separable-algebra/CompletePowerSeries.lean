import CompleteAdic
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! # A nonnilpotent, complete ideal and a concrete section -/

namespace HochschildLift

open PowerSeries

universe u
variable {K : Type u} [Field K]

theorem powerSeries_complete :
    CompletePowerQuotients K (Ideal.span {X} : Ideal (PowerSeries K)) :=
  completePowerQuotients_of_isAdicComplete _

theorem powerSeries_ideal_not_nilpotent :
    ¬ IsNilpotent (Ideal.span {X} : Ideal (PowerSeries K)) := by
  rintro ⟨n, hn⟩
  have hx : (X : PowerSeries K) ^ n ∈ (Ideal.span {X} : Ideal (PowerSeries K)) ^ n :=
    Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n
  rw [hn] at hx
  change (X : PowerSeries K) ^ n = 0 at hx
  exact pow_ne_zero _ X_ne_zero hx

theorem powerSeries_lift {S : Type*} [Ring S] [Algebra K S] (H : SquareZeroLifting.{u} K S)
    (f : S →ₐ[K] PowerSeries K ⧸ (Ideal.span {X} : Ideal (PowerSeries K))) :
    ∃ F : S →ₐ[K] PowerSeries K, (Ideal.Quotient.mkₐ K (Ideal.span {X})).comp F = f :=
  lift_of_complete_powerQuotients H _ (powerSeries_complete (K := K)) f

/-- Extracting the constant coefficient as an algebra homomorphism. -/
def constantTerm : PowerSeries K →ₐ[K] K where
  __ := constantCoeff
  commutes' k := by simp

theorem constantTerm_has_section :
    ∃ F : K →ₐ[K] PowerSeries K, (constantTerm (K := K)).comp F = AlgHom.id K K := by
  refine section_of_complete_kernel (K := K) (A := PowerSeries K) (B := K) ?_
    (constantTerm (K := K)) constantCoeff_surj ?_
  · intro A B _ _ _ _ q _ _ f
    refine ⟨Algebra.ofId K A, AlgHom.ext fun k ↦ ?_⟩
    exact (q.commutes k).trans (f.commutes k).symm
  · have hker : RingHom.ker (constantTerm (K := K)).toRingHom = Ideal.span {X} := by
      ext f
      exact X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm
    exact (congrArg (fun J : Ideal (PowerSeries K) ↦ CompletePowerQuotients K J) hker).mpr
      powerSeries_complete

/-- Prescribing only the first residue need not select a unique lift: evaluation at zero and
at the series variable become the same homomorphism after reduction modulo (X). -/
theorem first_residue_not_unique :
    ∃ F G : Polynomial K →ₐ[K] PowerSeries K, F ≠ G ∧
      (Ideal.Quotient.mkₐ K (Ideal.span {X})).comp F =
        (Ideal.Quotient.mkₐ K (Ideal.span {X})).comp G := by
  refine ⟨Polynomial.aeval 0, Polynomial.aeval X, fun h ↦ ?_, ?_⟩
  · have he := AlgHom.congr_fun h Polynomial.X
    exact (X_ne_zero (R := K)) (by simpa using he.symm)
  · apply Polynomial.algHom_ext
    simp

end HochschildLift
