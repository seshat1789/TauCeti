import NilpotentLifting

/-! # Lifting across a complete tower of powers of a two-sided ideal -/

noncomputable section

namespace HochschildLift

universe u v w
variable {K : Type v} [CommRing K] {S : Type w} [Ring S] [Algebra K S]
variable {A : Type u} [Ring A] [Algebra K A]

abbrev powerTransition (I : Ideal A) [I.IsTwoSided] (n : ℕ) :
    A ⧸ I ^ (n + 2) →ₐ[K] A ⧸ I ^ (n + 1) :=
  Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (I := I) (Nat.le_succ (n + 1)))

/-- Every compatible sequence of residues has exactly one representative in the ring.
This formulation uses two-sided ideals in possibly noncommutative algebras. -/
def CompletePowerQuotients (K : Type*) [CommRing K] {A : Type*} [Ring A] [Algebra K A]
    (I : Ideal A) [I.IsTwoSided] : Prop :=
  ∀ x : (n : ℕ) → A ⧸ I ^ (n + 1), (∀ n, powerTransition (K := K) I n (x (n + 1)) = x n) →
    ∃! a : A, ∀ n, Ideal.Quotient.mk (I ^ (n + 1)) a = x n

private def firstUp (I : Ideal A) [I.IsTwoSided] : A ⧸ I →ₐ[K] A ⧸ I ^ (0 + 1) :=
  Ideal.Quotient.factorₐ K (show I ≤ I ^ (0 + 1) by
    simp only [Nat.zero_add, Submodule.pow_one]
    exact le_rfl)

private theorem stepLift (H : SquareZeroLifting.{u} K S) (I : Ideal A) [I.IsTwoSided]
    (n : ℕ) (g : S →ₐ[K] A ⧸ I ^ (n + 1)) :
    ∃ l : S →ₐ[K] A ⧸ I ^ (n + 2), (powerTransition I n).comp l = g :=
  H _ _ (powerTransition I n)
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I := I) (Nat.le_succ (n + 1))))
    (square_zero_pow_transition I n) g

/-- A recursively chosen compatible tower lifting the specified map modulo I. -/
def powerLiftTower (H : SquareZeroLifting.{u} K S) (I : Ideal A) [I.IsTwoSided]
    (f : S →ₐ[K] A ⧸ I) : (n : ℕ) → S →ₐ[K] A ⧸ I ^ (n + 1)
  | 0 => (firstUp I).comp f
  | n + 1 => (stepLift H I n (powerLiftTower H I f n)).choose

theorem powerLiftTower_compat (H : SquareZeroLifting.{u} K S) (I : Ideal A) [I.IsTwoSided]
    (f : S →ₐ[K] A ⧸ I) (n : ℕ) :
    (powerTransition I n).comp (powerLiftTower H I f (n + 1)) = powerLiftTower H I f n :=
  (stepLift H I n _).choose_spec

/-- A compatible family of algebra maps has a unique algebra lift with all the prescribed
reductions when the underlying target ring is separated and complete for these quotients. -/
theorem existsUnique_of_compatible (I : Ideal A) [I.IsTwoSided] (hc : CompletePowerQuotients K I)
    (g : (n : ℕ) → S →ₐ[K] A ⧸ I ^ (n + 1))
    (hg : ∀ n, (powerTransition I n).comp (g (n + 1)) = g n) :
    ∃! F : S →ₐ[K] A, ∀ n, (Ideal.Quotient.mkₐ K (I ^ (n + 1))).comp F = g n := by
  let h (s : S) := hc (fun n ↦ g n s) (fun n ↦ AlgHom.congr_fun (hg n) s)
  let F (s : S) := (h s).exists.choose
  have hF (s : S) (n : ℕ) : Ideal.Quotient.mk (I ^ (n + 1)) (F s) = g n s :=
    (h s).exists.choose_spec n
  have uniq (s : S) (a : A) (ha : ∀ n, Ideal.Quotient.mk (I ^ (n + 1)) a = g n s) :
      a = F s := (h s).unique ha (hF s)
  let φ : S →ₐ[K] A :=
    { toFun := F
      map_zero' := (uniq 0 0 fun n ↦ by simp).symm
      map_one' := (uniq 1 1 fun n ↦ by simp).symm
      map_add' := fun x y ↦ (uniq _ _ fun n ↦ by simp [hF]).symm
      map_mul' := fun x y ↦ (uniq _ _ fun n ↦ by simp [hF]).symm
      commutes' := fun k ↦ (uniq _ _ fun n ↦ by
        change Ideal.Quotient.mkₐ K _ (algebraMap K A k) = g n (algebraMap K S k)
        simp only [AlgHom.commutes]).symm }
  exact ⟨φ, fun n ↦ AlgHom.ext fun x ↦ hF x n,
    fun ψ hψ ↦ AlgHom.ext fun x ↦ uniq x (ψ x) (fun n ↦ AlgHom.congr_fun (hψ n) x)⟩

theorem lift_of_complete_powerQuotients (H : SquareZeroLifting.{u} K S) (I : Ideal A)
    [I.IsTwoSided] (hc : CompletePowerQuotients K I) (f : S →ₐ[K] A ⧸ I) :
    ∃ F : S →ₐ[K] A, (Ideal.Quotient.mkₐ K I).comp F = f := by
  obtain ⟨F, hF⟩ := (existsUnique_of_compatible I hc _ (powerLiftTower_compat H I f)).exists
  refine ⟨F, AlgHom.ext fun s ↦ ?_⟩
  have he := AlgHom.congr_fun (hF 0) s
  change Ideal.Quotient.mk (I ^ (0 + 1)) (F s) = firstUp (K := K) I (f s) at he
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f s)
  rw [← ha] at he ⊢
  change Ideal.Quotient.mk (I ^ (0 + 1)) (F s) = Ideal.Quotient.mk _ a at he
  change Ideal.Quotient.mk I (F s) = Ideal.Quotient.mk I a
  apply Ideal.Quotient.eq.mpr
  simpa only [Nat.zero_add, Submodule.pow_one] using Ideal.Quotient.eq.mp he

/-- Lifting along a surjection whose kernel tower is separated and complete. -/
theorem lift_of_complete_kernel (H : SquareZeroLifting.{u} K S) {B : Type u} [Ring B]
    [Algebra K B] (π : A →ₐ[K] B) (hπ : Function.Surjective π)
    (hc : CompletePowerQuotients K (RingHom.ker π.toRingHom)) (f : S →ₐ[K] B) :
    ∃ F : S →ₐ[K] A, π.comp F = f := by
  let E := Ideal.quotientKerAlgEquivOfSurjective hπ
  obtain ⟨F, hF⟩ := lift_of_complete_powerQuotients H _ hc (E.symm.toAlgHom.comp f)
  refine ⟨F, AlgHom.ext fun x ↦ E.symm.injective ?_⟩
  change E.symm (π (F x)) = E.symm (f x)
  rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply hπ]
  exact AlgHom.congr_fun hF x

/-- A square-zero-lifting quotient admits a section under the complete-kernel hypothesis. -/
theorem section_of_complete_kernel {B : Type u} [Ring B] [Algebra K B]
    (H : SquareZeroLifting.{u} K B) (π : A →ₐ[K] B) (hπ : Function.Surjective π)
    (hc : CompletePowerQuotients K (RingHom.ker π.toRingHom)) :
    ∃ F : B →ₐ[K] A, π.comp F = AlgHom.id K B :=
  lift_of_complete_kernel H π hπ hc (AlgHom.id K B)

end HochschildLift
