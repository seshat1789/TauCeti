import FirstIdealLayer

/-!
# Identify the first infinitesimal quotient

Given a section of A → A/I, multiplication and addition identify A/I² with
the trivial square-zero extension of A/I by I/I², with both module actions present.
-/
namespace SpeciesPresentation
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable (I : Ideal A) [I.IsTwoSided] (s : (A ⧸ I) →ₐ[K] A)
variable (hs : (Ideal.Quotient.mkₐ K I).comp s = AlgHom.id K (A ⧸ I))

noncomputable def squareRealization :
    TrivSqZeroExt (A ⧸ I) (FirstIdealLayer s I) →ₐ[K] A ⧸ I^2 :=
  TrivSqZeroExt.lift (squareCoeff s I) (layerIncl s I) (layerIncl_mul s I)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem squareRealization_apply (x : TrivSqZeroExt (A ⧸ I) (FirstIdealLayer s I)) :
    squareRealization I s x = squareCoeff s I x.fst + layerIncl s I x.snd := rfl

include hs in
@[simp] theorem squareDown_coeff (a : A ⧸ I) :
    squareDown (K := K) I (squareCoeff s I a) = a := AlgHom.congr_fun hs a

@[simp] theorem squareDown_layer (m : FirstIdealLayer s I) :
    squareDown (K := K) I (layerIncl s I m) = 0 := IdealModule.incl_mem _ _ m

include hs

theorem squareDown_realization (x : TrivSqZeroExt (A ⧸ I) (FirstIdealLayer s I)) :
    squareDown (K := K) I (squareRealization I s x) = x.fst := by
  rw [squareRealization_apply, map_add, squareDown_coeff I s hs, squareDown_layer, add_zero]

theorem squareRealization_bijective : Function.Bijective (squareRealization I s) := by
  constructor
  · intro x y he
    have hf := congrArg (squareDown (K := K) I) he
    simp only [squareDown_realization I s hs] at hf
    apply TrivSqZeroExt.ext hf
    apply IdealModule.incl_injective (squareCoeff s I) _
    rw [squareRealization_apply,squareRealization_apply,hf] at he
    exact add_left_cancel he
  · intro b
    let a := squareDown (K := K) I b
    have h : b - squareCoeff s I a ∈ RingHom.ker (squareDown (K := K) I).toRingHom := by
      change squareDown (K := K) I (b - squareCoeff s I a) = 0
      rw [map_sub,squareDown_coeff I s hs,sub_self]
    let m : FirstIdealLayer s I := IdealModule.ofMem _ _ _ h
    refine ⟨⟨a,m⟩, ?_⟩
    change squareCoeff s I a + (b - squareCoeff s I a) = b
    abel

/-- The square-zero first-order quotient as an actual algebra equivalence. -/
noncomputable def squareRealizationEquiv :
    TrivSqZeroExt (A ⧸ I) (FirstIdealLayer s I) ≃ₐ[K] A ⧸ I^2 :=
  AlgEquiv.ofBijective _ (squareRealization_bijective I s hs)

end SpeciesPresentation
