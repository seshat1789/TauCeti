import QuadraticFlagFunctional
import TerminalFlags

/-!
# Indecomposable image flags over a quadratic extension

A nonzero extension-field vector space with a finite increasing flag of
base-field subspaces is indecomposable exactly when its extension-field dimension
is one. A projector on a larger space is constructed directly, including for
inseparable quadratic extensions.
-/
namespace TerminalFlags
open Module
variable {K L W : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  [AddCommGroup W] [Module L W] [Module K W] [IsScalarTower K L W] [FiniteDimensional L W]
  [Nontrivial W] {n : ℕ}

def FlagIndecomposable (F : Fin n → Submodule K W) : Prop :=
  ∀ p : W →ₗ[L] W, (∀ z, p (p z) = p z) →
    (∀ i z, z ∈ F i → p z ∈ F i) → p = 0 ∨ p = LinearMap.id

theorem quadratic_flag_indecomposable_iff (F : Fin n → Submodule K W) (hm : Monotone F) :
    FlagIndecomposable (L := L) F ↔ finrank L W = 1 := by
  refine ⟨finrank_eq_one_of_indecomposable_flag (quadratic_separates_subspaces K L W) F hm,?_⟩
  intro dim p hid _
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one dim p
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  have h := hid v
  rw [hc] at h
  change c • (c • v) = c • v at h
  have hcv : (c*c-c) • v = 0 := by rw [sub_smul, mul_smul,h,sub_self]
  have hz : c*(c-1) = 0 := by simpa [mul_sub] using (smul_eq_zero.mp hcv).resolve_right hv
  rcases mul_eq_zero.mp hz with h0 | h1
  · left; simp [hc,h0]
  · right; simp [hc,sub_eq_zero.mp h1]

#print axioms quadratic_flag_indecomposable_iff
end TerminalFlags
