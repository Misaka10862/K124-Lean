import UnitaryAdeleSinglePlaceInsertion
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.ContinuousConjFin
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.DefiniteUnitaryClassSetFinite

/-!
# Standard I₃ single-place insertion into the upstream `finU E 3`

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream: CocoSgt/riemann-hypothesis-lean,
          7cbf7a0c32fca1badf05931879a37c3f8a2b03b4.

Place this file and the previously supplied
`UnitaryAdeleSinglePlaceInsertion.lean` on the upstream Lean source path.
Only the dependency's Gram-free
matrix insertion, evaluation, and integral matrix-unit witnesses are used;
its anti-diagonal unitary group and `ConjugationData` are NOT used.

Public interface:
* `insert v τ hv hτ : UJ τ (1 : Mat (v.adicCompletion E)) →* finU E 3`.
* `finiteComponent_insert`: the actual pFin image is `insertUnit v U.val`.
* `cLoc_insert_at`, `cLoc_insert_away`: actual upstream local components.
* `evaluate v τ hτ` and `evaluate_insert`: a right inverse to local evaluation.
* `integral_component_lift` and `integral_component_inverse_lift`: the SAME
  specified integral matrix unit supplies a component and its inverse.
* `exists_integral_finU`: accepts membership in the existing `intPts`,
  and returns an actual `finU` element with exact evaluation and all lifts.

Here c is the upstream `GlobalTheory.DefU.ClassFin.cc E`, i.e. the actual
CM conjugation. The two arithmetic inputs are
  hv : conjSrc c v = v
  hτ : ∀ x : Af E, pLoc E v (conjFin c x) = τ (pLoc E v x).
`τ` is a ring homomorphism, as required by `Formalism.UG.UJ`. No global
RingEquiv or replacement unitary group is introduced. `hτ` is deliberately
cast-free. For a chosen transported `conjLoc c v`, it is the fixed-place
specialization of `pLoc_conjFin`. The specification `conjLoc_spec` also
records continuity, agreement on E, and preservation of the valuation.
We do not silently identify the dependent completions at `conjSrc c v`
and at v.

The Gram matrix is I₃, not the Witt anti-diagonal matrix. Pairings are
conjugate-linear in the first variable. The equation is cT τ M * M = I₃.
At every other place the inserted matrix is I₃ (off-diagonal entries 0),
not the matrix with all entries 1. No integrality at v is needed until the
last section. No assertion of adelic continuity or of strong approximation
is made. Both coefficient rings and `finU` are the upstream actual types.

Audited upstream source locations (one-based lines, at the commit above):
* Definitions/AutomorphicMembership/ContinuousConjFin.lean, 381–403:
  conjSrc, conjSrc_injective, conjLoc, conjLoc_spec, conjFin, pLoc_conjFin.
* Proofs/IwasawaDecomposition/DefiniteUnitaryClassSetFinite.lean, 98–130,
  162–164: cT_map, finGL_mem_UA, cT_pFin, and the actual finU constructor.
* Definitions/AutomorphicMembership/DifferentiableAtChart.lean, 55–73,
  86–88, 163–168: Af, pFin, pLoc, finGL, pInf_finGL, pFin_finGL.
* PublishedTheorems/GaloisCohomology₂/BaseChangeDefiniteUnitary.lean,
  60–81: conjAd, UA, cLoc, finU (the kernel of the infinite component).
* Formalism/SatakeDualWeyl/Statement.lean, 13–48: cT, UJ, bc, intPts.
Paths beginning Definitions/, Proofs/, or PublishedTheorems/ are relative
to src/Development/AbelianVarietyTheory/ in
https://github.com/CocoSgt/riemann-hypothesis-lean/tree/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4/src

The replay log records the source fingerprint and the axiom audits.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

namespace StandardFiniteAdeleUnitaryInsertion

open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.UG
open UnitaryAdeleSinglePlaceInsertion

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The upstream finite evaluation is definitionally the old matrix-unit evaluation. -/
theorem pLocGL_eq_unitEval (w : HeightOneSpectrum (𝓞 E)) (B : GL3 (Af E)) :
    GeneralLinearGroup.map (pLoc E w) B = unitEval w B := rfl

/-- The actual `cLoc` evaluates the actual `pFin` component, not a replacement model. -/
theorem cLoc_eq_unitEval (g : finU E 3) (w : HeightOneSpectrum (𝓞 E)) :
    cLoc w g.val = unitEval w (GeneralLinearGroup.map (pFin E) g.val.val) := by
  apply Units.ext
  rfl

/-- Away from fixed places `conjLoc` has DIFFERENT source and target fields.
Consequently this formula uses map followed by transpose, not an ill-typed
`cT (conjLoc c w)` endomorphism. -/
theorem map_cT_conjFin (c : E ≃+* E) (w : HeightOneSpectrum (𝓞 E))
    (M : Mat (Af E)) :
    (cT (conjFin c) M).map (pLoc E w) =
      ((M.map (pLoc E (conjSrc c w))).map (conjLoc c w)).transpose := by
  apply Matrix.ext
  intro i j
  exact pLoc_conjFin c (M j i) w

/-- The actual local conjugation preserves the actual integer subrings;
this is the valuation clause of the upstream `conjLoc_spec`. -/
theorem conjLoc_mem_integers (c : E ≃+* E) (w : HeightOneSpectrum (𝓞 E))
    {x : (conjSrc c w).adicCompletion E}
    (hx : x ∈ (conjSrc c w).adicCompletionIntegers E) :
    conjLoc c w x ∈ w.adicCompletionIntegers E :=
  ((conjLoc_spec c w).2.2 x).trans_le hx

/-- This is a coefficientwise proof for I₃ using only the actual `conjFin`.
The selected local matrix unit can be nonintegral. -/
theorem insertUnit_standard_unitary (c : E ≃+* E)
    (v : HeightOneSpectrum (𝓞 E))
    (τ : v.adicCompletion E →+* v.adicCompletion E)
    (hv : conjSrc c v = v)
    (hτ : ∀ x : Af E, pLoc E v (conjFin c x) = τ (pLoc E v x))
    (U : UJ τ (1 : Mat (v.adicCompletion E))) :
    cT (conjFin c) (insertUnit v U.val).val * (insertUnit v U.val).val = 1 := by
  let B : GL3 (Af E) := insertUnit v U.val
  change cT (conjFin c) B.val * B.val = 1
  apply adeleMatrix_ext
  intro w
  change (cT (conjFin c) B.val * B.val).map (pLoc E w) =
    (1 : Mat (Af E)).map (pLoc E w)
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  by_cases hw : w = v
  · subst w
    have hB : B.val.map (pLoc E v) = U.val.val :=
      congrArg Units.val (unitEval_insert_at v U.val)
    rw [← GlobalTheory.DefU.ClassFin.cT_map (pLoc E v) (conjFin c) τ hτ B.val]
    have hU : cT τ U.val.val * (1 : Mat (v.adicCompletion E)) * U.val.val = 1 :=
      U.property
    simpa only [hB, mul_one] using hU
  · have hs : conjSrc c w ≠ v := by
      intro h
      exact hw (conjSrc_injective c (h.trans hv.symm))
    have hBw : B.val.map (pLoc E w) = 1 :=
      congrArg Units.val (unitEval_insert_away v U.val w hw)
    have hBs : B.val.map (pLoc E (conjSrc c w)) = 1 :=
      congrArg Units.val (unitEval_insert_away v U.val (conjSrc c w) hs)
    rw [map_cT_conjFin, hBs, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.transpose_one, hBw, one_mul]

variable (v : HeightOneSpectrum (𝓞 E))
variable (τ : v.adicCompletion E →+* v.adicCompletion E)
variable (hv : conjSrc (GlobalTheory.DefU.ClassFin.cc E) v = v)
variable (hτ : ∀ x : Af E,
  pLoc E v (conjFin (GlobalTheory.DefU.ClassFin.cc E) x) = τ (pLoc E v x))

/-- The output is the upstream `finU`, with TWO subgroup memberships:
first in UA using finGL_mem_UA, then in ker(cInf) using pInf_finGL. -/
def insert : UJ τ (1 : Mat (v.adicCompletion E)) →* finU E 3 where
  toFun U :=
    ⟨⟨finGL E 3 (insertUnit v U.val),
      GlobalTheory.DefU.ClassFin.finGL_mem_UA _
        (insertUnit_standard_unitary (GlobalTheory.DefU.ClassFin.cc E) v τ hv hτ U)⟩,
      pInf_finGL _⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact ((finGL E 3).comp
      ((insertUnitHom v).comp (UJ τ (1 : Mat (v.adicCompletion E))).subtype)).map_one
  map_mul' U V := by
    apply Subtype.ext
    apply Subtype.ext
    exact ((finGL E 3).comp
      ((insertUnitHom v).comp (UJ τ (1 : Mat (v.adicCompletion E))).subtype)).map_mul U V

@[simp]
theorem finiteComponent_insert (U : UJ τ (1 : Mat (v.adicCompletion E))) :
    GeneralLinearGroup.map (pFin E) (insert v τ hv hτ U).val.val =
      insertUnit v U.val :=
  pFin_finGL _

/-- In addition to its subtype certificate, the infinite component is explicitly I₃. -/
@[simp]
theorem infiniteComponent_insert (U : UJ τ (1 : Mat (v.adicCompletion E))) :
    GeneralLinearGroup.map (pInf E) (insert v τ hv hτ U).val.val = 1 :=
  pInf_finGL _

theorem cLoc_insert (U : UJ τ (1 : Mat (v.adicCompletion E)))
    (w : HeightOneSpectrum (𝓞 E)) :
    cLoc w (insert v τ hv hτ U).val = unitEval w (insertUnit v U.val) := by
  rw [cLoc_eq_unitEval, finiteComponent_insert]

@[simp]
theorem cLoc_insert_at (U : UJ τ (1 : Mat (v.adicCompletion E))) :
    cLoc v (insert v τ hv hτ U).val = U.val := by
  rw [cLoc_insert, unitEval_insert_at]

theorem cLoc_insert_away (U : UJ τ (1 : Mat (v.adicCompletion E)))
    (w : HeightOneSpectrum (𝓞 E)) (hw : w ≠ v) :
    cLoc w (insert v τ hv hτ U).val = 1 := by
  rw [cLoc_insert, unitEval_insert_away v U.val w hw]

/-- Evaluation lands in the ACTUAL local `UJ τ I₃`, not merely GL₃. -/
def evaluate : finU E 3 →* UJ τ (1 : Mat (v.adicCompletion E)) where
  toFun g := ⟨cLoc v g.val, by
    change cT τ (cLoc v g.val).val * 1 * (cLoc v g.val).val = 1
    rw [mul_one]
    exact GlobalTheory.DefU.ClassFin.unitary_map (pLoc E v)
      (conjFin (GlobalTheory.DefU.ClassFin.cc E)) τ hτ
      (GeneralLinearGroup.map (pFin E) g.val.val).val
      (GlobalTheory.DefU.ClassFin.cT_pFin g.val)⟩
  map_one' := by
    apply Subtype.ext
    exact (cLoc (E := E) (n := 3) v).map_one
  map_mul' g h := by
    apply Subtype.ext
    exact (cLoc v).map_mul g.val h.val

@[simp]
theorem evaluate_insert (U : UJ τ (1 : Mat (v.adicCompletion E))) :
    evaluate v τ hτ (insert v τ hv hτ U) = U := by
  apply Subtype.ext
  exact cLoc_insert_at v τ hv hτ U

include hv in
theorem evaluate_surjective : Function.Surjective (evaluate v τ hτ) := by
  intro U
  exact ⟨insert v τ hv hτ U, evaluate_insert v τ hv hτ U⟩

/-- Use the EXISTING upstream integral layer. Its range witness is precisely
one matrix unit over the local integer ring, not merely entrywise integrality. -/
theorem mem_intPts_iff (U : UJ τ (1 : Mat (v.adicCompletion E))) :
    U.val ∈ intPts (integerInclusion (K := E) v)
      (UJ τ (1 : Mat (v.adicCompletion E))) ↔
      ∃ B : GL3 (Integers (K := E) v), integralUnitMap v B = U.val := by
  constructor
  · intro h
    rcases h.2 with ⟨B, hB⟩
    exact ⟨B, hB⟩
  · rintro ⟨B, hB⟩
    exact ⟨U.property, ⟨B, hB⟩⟩

/-- The previous module's actual unit B at v and identity unit elsewhere,
now mapped to the actual upstream cLoc component of an actual finU element. -/
theorem integral_component_lift (U : UJ τ (1 : Mat (v.adicCompletion E)))
    (B : GL3 (Integers (K := E) v)) (hB : integralUnitMap v B = U.val)
    (w : HeightOneSpectrum (𝓞 E)) :
    integralUnitMap w (localIntegralLift v B w) =
      cLoc w (insert v τ hv hτ U).val := by
  rw [cLoc_insert, ← hB]
  exact localIntegralLift_image v B w

/-- The inverse of that SAME integral unit lifts the inverse component. -/
theorem integral_component_inverse_lift (U : UJ τ (1 : Mat (v.adicCompletion E)))
    (B : GL3 (Integers (K := E) v)) (hB : integralUnitMap v B = U.val)
    (w : HeightOneSpectrum (𝓞 E)) :
    integralUnitMap w ((localIntegralLift v B w)⁻¹) =
      cLoc w ((insert v τ hv hτ U)⁻¹).val := by
  change integralUnitMap w ((localIntegralLift v B w)⁻¹) =
    cLoc w ((insert v τ hv hτ U).val⁻¹)
  rw [map_inv, map_inv, integral_component_lift v τ hv hτ U B hB w]

include hv in
/-- A ready-to-use integral single-probe lift into the genuine upstream group. -/
theorem exists_integral_finU (U : UJ τ (1 : Mat (v.adicCompletion E)))
    (hU : U.val ∈ intPts (integerInclusion (K := E) v)
      (UJ τ (1 : Mat (v.adicCompletion E)))) :
    ∃ g : finU E 3,
      evaluate v τ hτ g = U ∧
      (∀ w : HeightOneSpectrum (𝓞 E), w ≠ v → cLoc w g.val = 1) ∧
      (∀ w : HeightOneSpectrum (𝓞 E),
        ∃ B : GL3 (Integers (K := E) w),
          integralUnitMap w B = cLoc w g.val ∧
          integralUnitMap w (B⁻¹) = cLoc w (g⁻¹).val) := by
  obtain ⟨B, hB⟩ := (mem_intPts_iff v τ U).1 hU
  refine ⟨insert v τ hv hτ U, evaluate_insert v τ hv hτ U, ?_, ?_⟩
  · intro w hw
    exact cLoc_insert_away v τ hv hτ U w hw
  · intro w
    exact ⟨localIntegralLift v B w,
      integral_component_lift v τ hv hτ U B hB w,
      integral_component_inverse_lift v τ hv hτ U B hB w⟩

end StandardFiniteAdeleUnitaryInsertion

#print axioms StandardFiniteAdeleUnitaryInsertion.finiteComponent_insert
#print axioms StandardFiniteAdeleUnitaryInsertion.cLoc_insert_away
#print axioms StandardFiniteAdeleUnitaryInsertion.evaluate_insert
#print axioms StandardFiniteAdeleUnitaryInsertion.exists_integral_finU
