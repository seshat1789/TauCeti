import QuadraticSpeciesClassification

/-! # The scalar core as a single intersection -/

namespace QuadraticChainRanks
open Module Submodule
variable {K L W : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]

/-- Multiplication by an extension scalar as a linear map over the base field. -/
def scalarMul (z : L) : W →ₗ[K] W := z • (LinearMap.id : W →ₗ[K] W)

/-- For any basis (1,z), intersecting U with its image under multiplication by z gives
the entire extension-linear core. This also applies to inseparable quadratic extensions. -/
theorem scalarCore_eq_inf_map (B : Basis (Fin 2) K L) (h₀ : B 0 = 1) (U : Submodule K W) :
    (QuadraticSpecies.scalarCore K L U).restrictScalars K =
      U ⊓ U.map (scalarMul (K := K) (B 1)) := by
  ext x
  constructor
  · intro hx
    change ∀ c : L, c • x ∈ U at hx
    refine ⟨by simpa using hx 1, (B 1)⁻¹ • x, hx _, ?_⟩
    change B 1 • ((B 1)⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ (B.ne_zero 1), one_smul]
  · rintro ⟨hx, y, hy, hxy⟩
    change B 1 • y = x at hxy
    change ∀ c : L, c • x ∈ U
    intro c
    let d := B.repr (c * B 1)
    have h := B.sum_repr (c * B 1)
    rw [Fin.sum_univ_two, h₀] at h
    have hc : c • x = d 0 • y + d 1 • x := by
      conv_lhs => rw [← hxy, smul_smul, ← h, add_smul, smul_assoc, one_smul, smul_assoc, hxy]
    exact hc ▸ U.add_mem (U.smul_mem _ hy) (U.smul_mem _ hx)

/-- Every quadratic extension admits a single generator working for all base subspaces. -/
theorem exists_generator_core [Algebra.IsQuadraticExtension K L] :
    ∃ z : L, z ≠ 0 ∧ ∀ U : Submodule K W,
      (QuadraticSpecies.scalarCore K L U).restrictScalars K = U ⊓ U.map (scalarMul z) := by
  obtain ⟨B,h₀⟩ := Module.Free.isUnimodular_one.exists_basis_zero_eq
    (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  exact ⟨B 1, B.ne_zero _, scalarCore_eq_inf_map B h₀⟩

#print axioms scalarCore_eq_inf_map
#print axioms exists_generator_core

end QuadraticChainRanks
