import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # A quadratic inseparable field quotient with no algebra section -/

noncomputable section
open Polynomial AdjoinRoot
namespace InseparableExample
variable {K : Type*} [Field K]

abbrev rel (a : K) := (X : K[X]) ^ 2 - C a
abbrev thick (a : K) := AdjoinRoot (rel a ^ 2)
abbrev residue (a : K) := AdjoinRoot (rel a)

def quotient (a : K) : thick a →ₐ[K] residue a :=
  algHomOfDvd K _ _ (dvd_pow_self _ (by decide : 2 ≠ 0))

theorem quotient_mk (a : K) (f : K[X]) :
    quotient a (mk _ f) = mk _ f := by
  change aeval (root (rel a)) f = _
  exact aeval_eq f

theorem quotient_surjective (a : K) : Function.Surjective (quotient a) := by
  intro x
  obtain ⟨f, rfl⟩ := mk_surjective x
  exact ⟨mk _ f, quotient_mk a f⟩

theorem kernel_mul {a : K} {u v : thick a} (hu : quotient a u = 0)
    (hv : quotient a v = 0) : u * v = 0 := by
  obtain ⟨f, rfl⟩ := mk_surjective u
  obtain ⟨g, rfl⟩ := mk_surjective v
  rw [quotient_mk, mk_eq_zero] at hu hv
  rw [← map_mul, mk_eq_zero, pow_two]
  exact mul_dvd_mul hu hv

theorem kernel_square_zero (a : K) : RingHom.ker (quotient a).toRingHom ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two (RingHom.ker (quotient a).toRingHom), Ideal.mul_le]
  exact fun _ hx _ hy ↦ kernel_mul hx hy

theorem no_section [CharP K 2] (a : K) :
    ¬ ∃ s : residue a →ₐ[K] thick a, Function.RightInverse s (quotient a) := by
  rintro ⟨s, hs⟩
  let r := root (rel a ^ 2)
  let t := root (rel a)
  have ht : t ^ 2 = algebraMap K _ a := by
    apply sub_eq_zero.mp
    have h : mk (rel a) (rel a) = 0 := mk_self
    change mk _ (X ^ 2 - C a) = 0 at h
    rw [map_sub, map_pow, mk_C] at h
    exact h
  have hd : quotient a (s t - r) = 0 := by
    rw [map_sub, hs t]
    simp [r, t, quotient]
  have hnil := kernel_mul hd hd
  have two : (2 : thick a) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap K (thick a)) (show (2 : K) = 0 from CharP.cast_eq_zero K 2)
  have he : (s t) ^ 2 = r ^ 2 := by
    have hc : (s t - r + r) ^ 2 = (s t - r) ^ 2 + r ^ 2 := by rw [add_sq, two]; simp
    simpa [pow_two, hnil] using hc
  have hz : mk (rel a ^ 2) (rel a) = 0 := by
    change mk _ (X ^ 2 - C a) = 0
    rw [map_sub, map_pow, mk_C, sub_eq_zero]
    change r ^ 2 = algebraMap K _ a
    rw [← he, ← map_pow, ht, s.commutes]
  have hf : (rel a).natDegree = 2 := natDegree_X_pow_sub_C a
  have hn : rel a ≠ 0 := fun h ↦ by simp [h] at hf
  have hdvd := mk_eq_zero.mp hz
  have hh := natDegree_le_of_dvd hdvd hn
  rw [natDegree_pow, hf] at hh
  omega

abbrev Base := RatFunc (ZMod 2)
abbrev param : Base := RatFunc.X

theorem param_nonsquare (b : Base) : b ^ 2 ≠ param := by
  intro h
  have hb : b ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa [param] using h.symm)
  have he := congrArg RatFunc.intDegree h
  rw [pow_two, RatFunc.intDegree_mul hb hb, RatFunc.intDegree_X] at he
  omega

instance : Fact (Irreducible (rel param)) :=
  ⟨irreducible_X_pow_sub_C_of_prime Nat.prime_two param_nonsquare⟩

abbrev residueField : Field (residue param) := inferInstance

theorem finite_thick : Module.Finite Base (thick param) :=
  ((monic_X_pow_sub_C param (by decide : 2 ≠ 0)).pow 2).finite_adjoinRoot

theorem finite_residue : Module.Finite Base (residue param) :=
  (monic_X_pow_sub_C param (by decide : 2 ≠ 0)).finite_adjoinRoot

theorem dimensions : Module.finrank Base (thick param) = 4 ∧
    Module.finrank Base (residue param) = 2 := by
  change Module.finrank Base (Base[X] ⧸ Ideal.span {rel param ^ 2}) = 4 ∧
    Module.finrank Base (Base[X] ⧸ Ideal.span {rel param}) = 2
  rw [finrank_quotient_span_eq_natDegree, finrank_quotient_span_eq_natDegree,
    natDegree_pow, show (rel param).natDegree = 2 from natDegree_X_pow_sub_C param]
  decide

theorem concrete_nonsplit : ¬ ∃ s : residue param →ₐ[Base] thick param,
    Function.RightInverse s (quotient param) := no_section param

theorem root_not_separable : ¬ IsSeparable Base (root (rel param)) := by
  have hm := monic_X_pow_sub_C param (by decide : 2 ≠ 0)
  rw [IsSeparable, minpoly_root hm.ne_zero, hm.leadingCoeff, inv_one, C_1, mul_one,
    separable_iff_derivative_ne_zero (Fact.out : Irreducible (rel param))]
  simp [rel, derivative_pow, show (2 : Base) = 0 from CharP.cast_eq_zero Base 2]

end InseparableExample
