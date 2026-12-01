import SpeciesVertexPresentation

namespace SpeciesPresentation
universe u v
variable {K : Type v} {B : Type u} [Field K] [Ring B] [Algebra K B]
  {n : ℕ} {D : Fin n → Type u} [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]

/-- The presented quotient recovers the original algebra, with the specified reduction of each arrow. -/
example (p : DivisionVertexPresentation (K := K) (B := B) n D) :
    ∃ E : (_ ⧸ RingHom.ker p.realization.toRingHom) ≃ₐ[K] B,
      ∀ x, Ideal.Quotient.mk ((Ring.jacobson B)^2)
        (E (Ideal.Quotient.mk _ (SpeciesTensor.arrow K _ _ x))) =
          layerIncl p.coefficient (Ring.jacobson B) x :=
  ⟨Ideal.quotientKerAlgEquivOfSurjective p.onto,p.on_arrows⟩

example (p : DivisionVertexPresentation (K := K) (B := B) n D)
    (ij : Fin n × Fin n) (a : D ij.1) (b : (D ij.2)ᵐᵒᵖ)
    (x : vertexCorner (K := K) D (FirstIdealLayer p.coefficient (Ring.jacobson B)) ij) :
    a • (b • x) = b • (a • x) := smul_comm a b x

end SpeciesPresentation

