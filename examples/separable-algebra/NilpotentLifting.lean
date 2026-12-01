import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace HochschildLift

universe u v w

variable {K : Type v} [CommRing K] {S : Type w} [Ring S] [Algebra K S]

/-- Every map out of the source lifts across every square-zero surjection in the target universe. -/
def SquareZeroLifting (K : Type v) [CommRing K] (S : Type w) [Ring S] [Algebra K S] : Prop :=
  ∀ (A B : Type u) [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (π : A →ₐ[K] B), Function.Surjective π → (RingHom.ker π.toRingHom)^2 = ⊥ →
      ∀ f : S →ₐ[K] B, ∃ g : S →ₐ[K] A, π.comp g = f

variable {A : Type u} [Ring A] [Algebra K A]

private theorem pow_succ_le (I : Ideal A) [I.IsTwoSided] (n : ℕ) : I^(n+1) ≤ I := by
  simpa only [Submodule.pow_one] using (Ideal.pow_le_pow_right (I := I) (show 1 ≤ n+1 by omega))

/-- The kernel of the transition from the (n+2)-nd quotient to the (n+1)-st has square zero. -/
theorem square_zero_pow_transition (I : Ideal A) [I.IsTwoSided] (n : ℕ) :
    (RingHom.ker (Ideal.Quotient.factorₐ K
      (Ideal.pow_le_pow_right (I := I) (Nat.le_succ (n+1)))).toRingHom)^2 = ⊥ := by
  let J := RingHom.ker (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (I := I) (Nat.le_succ (n+1)))).toRingHom
  change J ^ (1+1) = ⊥
  rw [Submodule.pow_succ J, Submodule.pow_one, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  have ha : a ∈ I^(n+1) := Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hb : b ∈ I^(n+1) := Ideal.Quotient.eq_zero_iff_mem.mp hy
  change Ideal.Quotient.mk (I^(n+2)) (a*b) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [Submodule.pow_succ]
  exact Ideal.mul_mem_mul ha (pow_succ_le I n hb)

private def down (I : Ideal A) [I.IsTwoSided] (n : ℕ) : A ⧸ I^(n+1) →ₐ[K] A ⧸ I :=
  Ideal.Quotient.factorₐ K (pow_succ_le I n)

private theorem lift_to_power (H : SquareZeroLifting.{u} K S) (I : Ideal A) [I.IsTwoSided]
    (f : S →ₐ[K] A ⧸ I) (n : ℕ) : ∃ g : S →ₐ[K] A ⧸ I^(n+1), (down I n).comp g = f := by
  induction n with
  | zero =>
    let R := Ideal.Quotient.factorₐ K (show I ≤ I^(0+1) by simp only [Nat.zero_add, Submodule.pow_one]; exact le_rfl)
    refine ⟨R.comp f, ?_⟩
    ext x
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (f x)
    change down (K := K) I 0 (R (f x)) = f x
    rw [← ha]
    rfl
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih
    let q := Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (I := I) (Nat.le_succ (n+1)))
    obtain ⟨g',hg'⟩ := H _ _ q (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I := I) (Nat.le_succ (n+1)))) (square_zero_pow_transition I n) g
    refine ⟨g',?_⟩
    have hc : (down (K := K) I n).comp q = down I (n+1) := by
      apply Ideal.Quotient.algHom_ext
      rfl
    rw [← hc, AlgHom.comp_assoc, hg', hg]

/-- A source with square-zero lifting lifts along every surjection with nilpotent kernel.
The intermediate quotients and target algebras can be noncommutative. -/
theorem lift_of_nilpotent_kernel (H : SquareZeroLifting.{u} K S)
    {B : Type u} [Ring B] [Algebra K B] (π : A →ₐ[K] B) (hπ : Function.Surjective π)
    (hnil : IsNilpotent (RingHom.ker π.toRingHom)) (f : S →ₐ[K] B) :
    ∃ g : S →ₐ[K] A, π.comp g = f := by
  let I : Ideal A := RingHom.ker π.toRingHom
  have : I.IsTwoSided := inferInstanceAs (RingHom.ker π.toRingHom).IsTwoSided
  obtain ⟨n,hn⟩ := hnil
  have hbot : I^(n+1) = ⊥ := le_antisymm ((Ideal.pow_le_pow_right (Nat.le_succ n)).trans (show I^n ≤ ⊥ from le_of_eq hn)) bot_le
  let E := Ideal.quotientKerAlgEquivOfSurjective hπ
  obtain ⟨l,hl⟩ := lift_to_power H I (E.symm.toAlgHom.comp f) n
  let Q := AlgEquiv.ofBijective (Ideal.Quotient.mkₐ K (I^(n+1)))
    ((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr hbot)
  refine ⟨Q.symm.toAlgHom.comp l,?_⟩
  ext x
  have hx := DFunLike.congr_fun hl x
  obtain ⟨a,ha⟩ := Q.surjective (l x)
  change π (Q.symm (l x)) = f x
  rw [← ha,Q.symm_apply_apply]
  apply E.symm.injective
  rw [show E.symm (π a) = Ideal.Quotient.mk (RingHom.ker π.toRingHom) a from Ideal.quotientKerAlgEquivOfSurjective_symm_apply hπ a]
  change down (K := K) I n (l x) = E.symm (f x) at hx
  rw [← ha] at hx
  exact hx

end HochschildLift
