import SeparableRadicalSection

/-!
# Conjugacy of algebra lifts

For two lifts of a map from a separable algebra, contracting their two components
against the separability element produces an intertwiner. Its image in the quotient
is one. A nilpotent kernel makes this intertwiner a unit.
-/
open TensorProduct
namespace HochschildLift
variable {K S A B : Type*} [CommRing K] [Ring S] [Ring A] [Ring B]
  [Algebra K S] [Algebra K A] [Algebra K B]

private def intertwiner (s t : S →ₐ[K] A) : S ⊗[K] S →ₗ[K] A :=
  (LinearMap.mul' K A).comp (TensorProduct.map s.toLinearMap t.toLinearMap)

private theorem intertwiner_tmul (s t : S →ₐ[K] A) (a b : S) :
    intertwiner s t (a ⊗ₜ[K] b) = s a * t b := rfl

private theorem intertwiner_left (s t : S →ₐ[K] A) (a : S) (e : S ⊗[K] S) :
    intertwiner s t ((a ⊗ₜ[K] (1:S)) * e) = s a * intertwiner s t e := by
  induction e using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul, intertwiner_tmul, mul_assoc]
  | add z w hz hw => simp [mul_add, hz, hw]

private theorem intertwiner_right (s t : S →ₐ[K] A) (a : S) (e : S ⊗[K] S) :
    intertwiner s t (e * ((1:S) ⊗ₜ[K] a)) = intertwiner s t e * t a := by
  induction e using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul, intertwiner_tmul, mul_assoc]
  | add z w hz hw => simp [add_mul, hz, hw]

private theorem map_intertwiner (q : A →ₐ[K] B) (s t : S →ₐ[K] A)
    (h : q.comp s = q.comp t) (e : S ⊗[K] S) :
    q (intertwiner s t e) = q (s (LinearMap.mul' K S e)) := by
  induction e using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [intertwiner_tmul, LinearMap.mul'_apply, map_mul]
    rw [show q (t y) = q (s y) from (AlgHom.congr_fun h y).symm]
  | add z w hz hw => simp [hz,hw]

/-- Two maps from a separable algebra that agree modulo a nilpotent kernel are conjugate
by a unit congruent to one. The base ring can be any commutative ring. -/
theorem conjugate_lifts {e : S ⊗[K] S} (he : TauCeti.IsSeparabilityIdempotent K S e)
    (q : A →ₐ[K] B) (hnil : IsNilpotent (RingHom.ker q.toRingHom))
    (s t : S →ₐ[K] A) (hst : q.comp s = q.comp t) :
    ∃ u : Aˣ, q (u : A) = 1 ∧ ∀ a : S, s a = (u : A) * t a * ↑u⁻¹ := by
  let c := intertwiner s t e
  have hq : q c = 1 := by rw [show q c = _ from map_intertwiner q s t hst e, he.mul'_eq_one, map_one, map_one]
  have hc : IsNilpotent (1 - c) := by
    obtain ⟨n,hn⟩ := hnil
    refine ⟨n,?_⟩
    have hmem : 1 - c ∈ RingHom.ker q.toRingHom := by change q (1-c) = 0; simp [hq]
    have hp := Ideal.pow_mem_pow hmem n
    rwa [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at hp
  have hunit : IsUnit c := by simpa using hc.isUnit_one_sub
  obtain ⟨u,hu⟩ := hunit
  refine ⟨u,hu ▸ hq, fun a ↦ ?_⟩
  have hc' : s a * c = c * t a := by
    rw [← intertwiner_left, he.tmul_one_mul_eq_mul_one_tmul, intertwiner_right]
  rw [← hu] at hc'
  rw [← hc', mul_assoc, Units.mul_inv, mul_one]

#print axioms conjugate_lifts
end HochschildLift
