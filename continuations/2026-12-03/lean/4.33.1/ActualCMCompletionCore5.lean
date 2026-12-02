import GroundTheory.GlobalFields.CompletionAtPlace.Galois
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.ContinuousConjFin
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.UnderEqIffConjPl

/-! Exact public completion-conjugation declarations moved from the original
`RankThreeRamifiedCompletionIwasawa`. The old `cPl` is an abbreviation for
`conjSrc`; expanding it here changes no Lean type and avoids unrelated cusp
imports. The accompanying patch removes the original declarations, imports
this module, and retains the original private continuity alias. -/

noncomputable section
namespace K124
open NumberField IsDedekindDomain HeightOneSpectrum
  GlobalTheory.CuspRep GroundTheory.Global
open scoped Pointwise

private def rationalCMConj (E : Type) [Field E] [NumberField E] [IsCMField E] : E ≃ₐ[ℚ] E :=
  (IsCMField.complexConj E).restrictScalars ℚ

private theorem rationalCMConjFixesIdeal {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : conjSrc (IsCMField.complexConj E).toRingEquiv w = w) :
    rationalCMConj E • w.asIdeal = w.asIdeal := by
  let e := RingOfIntegers.mapRingEquiv (IsCMField.complexConj E).toRingEquiv
  have hs := (GlobalTheory.Mem.Chr.conjPl_iff_comap _ _ _).1
    (conjPl_conjSrc (IsCMField.complexConj E).toRingEquiv w)
  change (conjSrc (IsCMField.complexConj E).toRingEquiv w).asIdeal = w.asIdeal.comap e.toRingHom at hs
  rw [h] at hs
  have he : e.symm = e := by
    ext r
    change (IsCMField.complexConj E).symm (r : E) = IsCMField.complexConj E (r : E)
    apply (IsCMField.complexConj E).injective
    rw [AlgEquiv.apply_symm_apply, IsCMField.complexConj_apply_apply]
  rw [Ideal.pointwise_smul_def]
  change w.asIdeal.map e = w.asIdeal
  calc
    w.asIdeal.map e = w.asIdeal.map e.symm :=
      congrArg (fun f : (𝓞 E) ≃+* (𝓞 E) => w.asIdeal.map f) he.symm
    _ = w.asIdeal.comap e := Ideal.map_symm e
    _ = w.asIdeal := hs.symm

/-- Completion of the actual CM conjugation at its fixed finite place. -/
def cmConjAtFixedCompletion {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : conjSrc (IsCMField.complexConj E).toRingEquiv w = w) :
    w.adicCompletion E →+* w.adicCompletion E :=
  adicCompletionRingHomOf w (rationalCMConj E) (rationalCMConjFixesIdeal w h)

/-- Completion conjugation agrees with the global CM conjugation. -/
theorem cmConjAtFixedCompletion_above {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : conjSrc (IsCMField.complexConj E).toRingEquiv w = w) (x : E) :
    cmConjAtFixedCompletion w h (algebraMap E (w.adicCompletion E) x) =
      algebraMap E (w.adicCompletion E) (IsCMField.complexConj E x) :=
  adicCompletionRingHomOf_algebraMap _ _ x

theorem cmConjAtFixedCompletion_continuous {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : conjSrc (IsCMField.complexConj E).toRingEquiv w = w) : Continuous (cmConjAtFixedCompletion w h) :=
  continuous_adicCompletionRingHomOf _ _

theorem cmConjAtFixedCompletion_involutive {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : conjSrc (IsCMField.complexConj E).toRingEquiv w = w) (x : w.adicCompletion E) :
    cmConjAtFixedCompletion w h (cmConjAtFixedCompletion w h x) = x := by
  have e : (cmConjAtFixedCompletion w h).comp (cmConjAtFixedCompletion w h) = RingHom.id _ :=
    ringHom_ext_adicCompletion w ((cmConjAtFixedCompletion_continuous w h).comp (cmConjAtFixedCompletion_continuous w h))
      continuous_id fun t => by
        simp only [RingHom.comp_apply, RingHom.id_apply, cmConjAtFixedCompletion_above, IsCMField.complexConj_apply_apply]
  exact DFunLike.congr_fun e x

theorem valued_cmConjAtFixedCompletion {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : conjSrc (IsCMField.complexConj E).toRingEquiv w = w) (x : w.adicCompletion E) :
    Valued.v (cmConjAtFixedCompletion w h x) = Valued.v x := valued_adicCompletionRingHomOf _ _ x

#print axioms cmConjAtFixedCompletion
#print axioms cmConjAtFixedCompletion_above
#print axioms cmConjAtFixedCompletion_continuous
#print axioms cmConjAtFixedCompletion_involutive
#print axioms valued_cmConjAtFixedCompletion
end K124
