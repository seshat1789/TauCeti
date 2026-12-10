import Order
import NoPV

open TauCeti.Contour

/-- Meromorphicity cannot be omitted from the unit half-disc result. -/
theorem halfDisc_meromorphicity_counterexample :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {0}ᶜ ∧
      -1 ≤ meromorphicOrderAt f 0 ∧ ¬ MeromorphicAt f 0 ∧
      ∀ v, ¬ HasCauchyPV (halfDiscBoundary 1) (-1) (1 + Real.pi) f v :=
  ⟨_, HalfDiscCounterexample.differentiableOn_f, HalfDiscCounterexample.order_bound,
    HalfDiscCounterexample.not_meromorphicAt_f, HalfDiscCertificate.not_hasCauchyPV_unit⟩

#print axioms halfDisc_meromorphicity_counterexample
