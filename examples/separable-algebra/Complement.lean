import SeparableRadicalSection

/-!
# A complementary subalgebra

The image of an algebra section is an actual subalgebra complementary, as a vector
subspace, to the kernel of the quotient map. Projection restricts to the inverse
of the indicated algebra equivalence.
-/

open TensorProduct
namespace HochschildLift
universe u v
variable {K : Type v} [Field K] {A B : Type u} [Ring A] [Ring B] [Algebra K A] [Algebra K B]

/-- A section gives a subalgebra which is linearly complementary to the kernel. -/
theorem isCompl_range_ker_of_section (q : A →ₐ[K] B) (s : B →ₐ[K] A)
    (hs : q.comp s = AlgHom.id K B) : IsCompl s.range.toSubmodule q.toLinearMap.ker := by
  have hqs (b : B) : q (s b) = b := AlgHom.congr_fun hs b
  constructor
  · rw [Submodule.disjoint_def]
    rintro a ⟨b, rfl⟩ hzero
    change q (s b) = 0 at hzero
    rw [hqs] at hzero
    simp [hzero]
  · rw [codisjoint_iff, eq_top_iff]
    intro a _
    apply Submodule.mem_sup.mpr
    refine ⟨s (q a), ⟨q a, rfl⟩, a - s (q a), ?_, ?_⟩
    · change q (a - s (q a)) = 0
      rw [map_sub, hqs, sub_self]
    · abel

/-- The Wedderburn complement, with the quotient projection identifying it as an algebra
with the radical quotient. -/
theorem exists_radical_complement [IsArtinianRing A]
    {e : (A ⧸ Ring.jacobson A) ⊗[K] (A ⧸ Ring.jacobson A)}
    (he : TauCeti.IsSeparabilityIdempotent K (A ⧸ Ring.jacobson A) e) :
    ∃ (T : Subalgebra K A) (E : (A ⧸ Ring.jacobson A) ≃ₐ[K] T),
      (∀ x, Ideal.Quotient.mkₐ K (Ring.jacobson A) (E x : A) = x) ∧
      IsCompl T.toSubmodule ((Ring.jacobson A).restrictScalars K) := by
  let q := Ideal.Quotient.mkₐ K (Ring.jacobson A)
  obtain ⟨s,hs⟩ := radical_quotient_section K A he
  have hqs (x) : q (s x) = x := AlgHom.congr_fun hs x
  refine ⟨s.range, AlgEquiv.ofLeftInverse hqs, hqs, ?_⟩
  have hker : q.toLinearMap.ker = (Ring.jacobson A).restrictScalars K := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [← hker]
  exact isCompl_range_ker_of_section q s hs

#print axioms isCompl_range_ker_of_section
#print axioms exists_radical_complement

end HochschildLift
