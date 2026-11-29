import UnitaryNegativeFormsDimension

/-! Exchange of the polynomial variables on actual full-level forms in one lattice class. -/

namespace K124.UnitaryPolynomial

open NumberField InfinitePlace Matrix MvPolynomial
open Formalism.UG Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

variable (K : Type) [Field K] [NumberField K] [IsCMField K]

/-- Apply CM conjugation entrywise to a rational unitary matrix. -/
def conjugateRationalUnitary (g : UE K 3) : UE K 3 := by
  let c := (IsCMField.complexConj K).toRingHom
  refine ⟨_root_.Units.map c.mapMatrix.toMonoidHom g.val, ?_⟩
  have h : ((c.mapMatrix g.val.val)ᵀ * 1) * g.val.val = 1 := g.property
  have ht : c.mapMatrix ((c.mapMatrix g.val.val)ᵀ) = (c.mapMatrix (c.mapMatrix g.val.val))ᵀ :=
    Matrix.ext fun _ _ => rfl
  change ((c.mapMatrix (c.mapMatrix g.val.val))ᵀ * 1) * c.mapMatrix g.val.val = 1
  simpa only [map_mul, map_one, ht] using congrArg c.mapMatrix h

theorem conjugateRationalUnitary_val (g : UE K 3) :
    (conjugateRationalUnitary K g).val.val =
      (IsCMField.complexConj K).toRingHom.mapMatrix g.val.val := rfl

theorem conjugateRationalUnitary_inv (g : UE K 3) :
    (conjugateRationalUnitary K g)⁻¹ = conjugateRationalUnitary K g⁻¹ := by
  apply Subtype.ext
  apply _root_.Units.ext
  rfl

variable (w : InfinitePlace K)

theorem conjugateRationalUnitary_involutive (w₀ : InfinitePlace K) (g : UE K 3) :
    conjugateRationalUnitary K (conjugateRationalUnitary K g) = g := by
  apply Subtype.ext
  apply _root_.Units.ext
  apply Matrix.ext
  intro i j
  let c := IsCMField.complexConj K
  change c (c (g.val.val i j)) = g.val.val i j
  apply w₀.embedding.injective
  calc
    w₀.embedding (c (c (g.val.val i j))) = star (w₀.embedding (c (g.val.val i j))) :=
      IsCMField.complexEmbedding_complexConj K w₀.embedding _
    _ = star (star (w₀.embedding (g.val.val i j))) :=
      congrArg star (IsCMField.complexEmbedding_complexConj K w₀.embedding _)
    _ = w₀.embedding (g.val.val i j) := star_star _

theorem unitaryArgument_conjugateRationalUnitary (g : UE K 3) :
    unitaryArgument K w (conjugateRationalUnitary K g) =
      conjugateEntries (unitaryArgument K w g) := by
  unfold unitaryArgument
  rw [conjugateRationalUnitary_inv, conjugateRationalUnitary_val]
  exact Matrix.ext fun i j => IsCMField.complexEmbedding_complexConj K w.embedding ((g⁻¹).val.val i j)

theorem exchangeQuotient_rationalUnitary (m : ℕ) (g : UE K 3) (x : fullContractionQuotient ℂ m) :
    exchangeQuotient ℂ 1 m (unitaryFullQuotientRepresentation K w m g x) =
      unitaryFullQuotientRepresentation K w m (conjugateRationalUnitary K g) (exchangeQuotient ℂ 1 m x) := by
  have hs : Function.Surjective (contractionProjection ℂ 1 m) :=
    LinearMap.range_eq_top.mp (Submodule.range_mkQ _)
  obtain ⟨p, rfl⟩ := hs x
  change exchangeQuotient ℂ 1 m
      (unitaryFullQuotientRepresentation K w m g (contractionProjection ℂ 1 m p)) =
    unitaryFullQuotientRepresentation K w m (conjugateRationalUnitary K g)
      (contractionProjection ℂ 1 m (exchangeBidegree ℂ 1 (m + 1) p))
  rw [unitaryFullQuotientRepresentation_projection, unitaryFullQuotientRepresentation_projection]
  apply congrArg (contractionProjection ℂ 1 m)
  apply Subtype.ext
  let A := unitaryArgument K w g
  let A' := unitaryArgument K w (conjugateRationalUnitary K g)
  have hA : A' = conjugateEntries A := unitaryArgument_conjugateRationalUnitary K w g
  have hStar : conjugateEntries (conjugateEntries A) = A := Matrix.ext fun i j => star_star (A i j)
  change rename variableExchange (matrixSubstitution A (conjugateEntries A) p.val) =
    matrixSubstitution A' (conjugateEntries A') (rename variableExchange p.val)
  rw [hA, hStar]
  exact congrArg (fun h : MvPolynomial Variables ℂ →ₐ[ℂ] MvPolynomial Variables ℂ => h p.val)
    (matrixSubstitution_exchange A (conjugateEntries A))

theorem conjugateRationalUnitary_mem_level (g : UE K 3) (hg : finPtHom g ∈ finiteUnitaryStandardLevel K 3) :
    finPtHom (conjugateRationalUnitary K g) ∈ finiteUnitaryStandardLevel K 3 := by
  obtain ⟨M, hM, hU⟩ := (rationalUnitaryStandardLevel_iff_integral K 3 g).mp hg
  let c := (IsCMField.ringOfIntegersComplexConj K).toRingHom
  apply (rationalUnitaryStandardLevel_iff_integral K 3 _).mpr
  refine ⟨c.mapMatrix M, ?_, ?_⟩
  · rw [conjugateRationalUnitary_val, ← hM]
    rfl
  · change (c.mapMatrix (c.mapMatrix M))ᵀ * c.mapMatrix M = 1
    change (c.mapMatrix M)ᵀ * M = 1 at hU
    have ht : c.mapMatrix ((c.mapMatrix M)ᵀ) = (c.mapMatrix (c.mapMatrix M))ᵀ :=
      Matrix.ext fun _ _ => rfl
    simpa only [map_mul, map_one, ht] using congrArg c.mapMatrix hU

variable (m : ℕ)

private abbrev levelInvariants :=
  rationalLevelInvariants finPtHom (unitaryFullQuotientRepresentation K w m) (finiteUnitaryStandardLevel K 3)

private def exchangeLevelInvariants : levelInvariants K w m →ₗ[ℂ] levelInvariants K w m :=
  ((exchangeQuotient ℂ 1 m).comp (levelInvariants K w m).subtype).codRestrict _ (by
    intro v g hg
    let γ := conjugateRationalUnitary K g
    have hfix := v.property γ (conjugateRationalUnitary_mem_level K g hg)
    have h := exchangeQuotient_rationalUnitary K w m γ v.val
    rw [hfix, conjugateRationalUnitary_involutive K w g] at h
    exact h.symm)

variable (hClass : Subsingleton (DoubleCoset.Quotient (ratFinU K 3 : Set (finU K 3))
  (finiteUnitaryStandardLevel K 3)))

/-- Conjugation on full-level forms, induced by exchange at the standard lattice. -/
def polynomialLevelConjugation : polynomialLevelForms K w m →ₗ[ℂ] polynomialLevelForms K w m :=
  let E := finiteUnitaryStandardLevelEvaluation K 3 (unitaryFullQuotientRepresentation K w m) hClass
  E.symm.toLinearMap.comp ((exchangeLevelInvariants K w m).comp E.toLinearMap)

theorem polynomialLevelConjugation_apply_one (f : polynomialLevelForms K w m) :
    (polynomialLevelConjugation K w m hClass f).val 1 = exchangeQuotient ℂ 1 m (f.val 1) := by
  let E := finiteUnitaryStandardLevelEvaluation K 3 (unitaryFullQuotientRepresentation K w m) hClass
  exact congrArg Subtype.val (E.apply_symm_apply (exchangeLevelInvariants K w m (E f)))

theorem polynomialLevelConjugation_involutive (f : polynomialLevelForms K w m) :
    polynomialLevelConjugation K w m hClass (polynomialLevelConjugation K w m hClass f) = f := by
  apply (finiteUnitaryStandardLevelEvaluation K 3 (unitaryFullQuotientRepresentation K w m) hClass).injective
  apply Subtype.ext
  change (polynomialLevelConjugation K w m hClass (polynomialLevelConjugation K w m hClass f)).val 1 = f.val 1
  rw [polynomialLevelConjugation_apply_one, polynomialLevelConjugation_apply_one, exchangeQuotient_involutive]

theorem polynomialLevelConjugation_neg_iff (f : polynomialLevelForms K w m) :
    polynomialLevelConjugation K w m hClass f = -f ↔ f ∈ negativePolynomialLevelForms K w m := by
  change _ ↔ exchangeQuotient ℂ 1 m (f.val 1) = -f.val 1
  constructor
  · intro h
    rw [← polynomialLevelConjugation_apply_one K w m hClass, h] <;> rfl
  · intro h
    apply (finiteUnitaryStandardLevelEvaluation K 3 (unitaryFullQuotientRepresentation K w m) hClass).injective
    apply Subtype.ext
    change (polynomialLevelConjugation K w m hClass f).val 1 = -f.val 1
    rwa [polynomialLevelConjugation_apply_one]

#print axioms conjugateRationalUnitary_mem_level
#print axioms exchangeQuotient_rationalUnitary
#print axioms polynomialLevelConjugation_apply_one
#print axioms polynomialLevelConjugation_involutive
#print axioms polynomialLevelConjugation_neg_iff

end

end K124.UnitaryPolynomial
