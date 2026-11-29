import RankThreeRamifiedFullLatticeIwasawa
import RankThreeProbeConjugation62
import GroundTheory.GlobalFields.CompletionAtPlace.Galois
import GroundTheory.GlobalFields.SemilocalAlgebras.ContinuousCompletionMap
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

namespace K124

open NumberField IsDedekindDomain HeightOneSpectrum Matrix Formalism.UG
  GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Global.SemiLocal
  UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc
open scoped Matrix Pointwise ComplexConjugate

noncomputable section

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private def ratPlace (p : Nat.Primes) : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p

private theorem ratPlaceIdeal (p : Nat.Primes) : (ratPlace p).asIdeal = Ideal.span {(p.val : 𝓞 ℚ)} := by
  change (Ideal.span {(p.val : ℤ)}).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom = _
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

private theorem liesOverRatPlace {E : Type} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) (p : Nat.Primes)
    [w.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)})] : w.asIdeal.LiesOver (ratPlace p).asIdeal := by
  refine ⟨?_⟩
  letI : w.asIdeal.IsPrime := w.isPrime
  have hPrime : (w.asIdeal.under (𝓞 ℚ)).IsPrime := Ideal.IsPrime.comap _
  apply (ratPlace p).isMaximal.eq_of_le hPrime.ne_top
  rw [ratPlaceIdeal]
  apply Ideal.span_le.2
  rw [Set.singleton_subset_iff]
  have hp : (p.val : ℤ) ∈ w.asIdeal.under ℤ := by
    rw [← Ideal.over_def w.asIdeal (Ideal.span {(p.val : ℤ)})]
    exact Ideal.mem_span_singleton_self _
  change (algebraMap ℤ (𝓞 E)) (p.val : ℤ) ∈ w.asIdeal at hp
  change (algebraMap (𝓞 ℚ) (𝓞 E)) (p.val : 𝓞 ℚ) ∈ w.asIdeal
  simpa only [map_intCast, Int.cast_natCast, map_natCast] using hp

private def rationalCMConj (E : Type) [Field E] [NumberField E] [IsCMField E] : E ≃ₐ[ℚ] E :=
  (IsCMField.complexConj E).restrictScalars ℚ

private theorem rationalCMConjFixesIdeal {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : UpperTheory.V.Af.Bc.cPl w = w) :
    rationalCMConj E • w.asIdeal = w.asIdeal := by
  let e := RingOfIntegers.mapRingEquiv (IsCMField.complexConj E).toRingEquiv
  have hs := (GlobalTheory.Mem.Chr.conjPl_iff_comap _ _ _).1
    (conjPl_conjSrc (IsCMField.complexConj E).toRingEquiv w)
  change (UpperTheory.V.Af.Bc.cPl w).asIdeal = w.asIdeal.comap e.toRingHom at hs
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
    (w : HeightOneSpectrum (𝓞 E)) (h : UpperTheory.V.Af.Bc.cPl w = w) :
    w.adicCompletion E →+* w.adicCompletion E :=
  adicCompletionRingHomOf w (rationalCMConj E) (rationalCMConjFixesIdeal w h)

/-- Completion conjugation agrees with the global CM conjugation. -/
theorem cmConjAtFixedCompletion_above {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : UpperTheory.V.Af.Bc.cPl w = w) (x : E) :
    cmConjAtFixedCompletion w h (algebraMap E (w.adicCompletion E) x) =
      algebraMap E (w.adicCompletion E) (IsCMField.complexConj E x) :=
  adicCompletionRingHomOf_algebraMap _ _ x

private theorem cmConjAtFixedCompletion_cont {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : UpperTheory.V.Af.Bc.cPl w = w) : Continuous (cmConjAtFixedCompletion w h) :=
  continuous_adicCompletionRingHomOf _ _

theorem cmConjAtFixedCompletion_involutive {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : UpperTheory.V.Af.Bc.cPl w = w) (x : w.adicCompletion E) :
    cmConjAtFixedCompletion w h (cmConjAtFixedCompletion w h x) = x := by
  have e : (cmConjAtFixedCompletion w h).comp (cmConjAtFixedCompletion w h) = RingHom.id _ :=
    ringHom_ext_adicCompletion w ((cmConjAtFixedCompletion_cont w h).comp (cmConjAtFixedCompletion_cont w h))
      continuous_id fun t => by
        simp only [RingHom.comp_apply, RingHom.id_apply, cmConjAtFixedCompletion_above, IsCMField.complexConj_apply_apply]
  exact DFunLike.congr_fun e x

theorem valued_cmConjAtFixedCompletion {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : UpperTheory.V.Af.Bc.cPl w = w) (x : w.adicCompletion E) :
    Valued.v (cmConjAtFixedCompletion w h x) = Valued.v x := valued_adicCompletionRingHomOf _ _ x

private theorem cmConjAtFixedCompletion_fixesBase {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : UpperTheory.V.Af.Bc.cPl w = w) (v : HeightOneSpectrum (𝓞 ℚ))
    [w.asIdeal.LiesOver v.asIdeal] (x : v.adicCompletion ℚ) :
    cmConjAtFixedCompletion w h (completionMap v w x) = completionMap v w x := by
  have hEq := (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 ℚ) (K := ℚ) v).equalizer
    ((cmConjAtFixedCompletion_cont w h).comp (continuous_completionMap v w)) (continuous_completionMap v w) (funext fun r => by
      simp only [Function.comp_apply, completionMap_algebraMap]
      have hRat (f : ℚ →+* w.adicCompletion E) :
          (cmConjAtFixedCompletion w h).comp f = f := Subsingleton.elim _ _
      exact DFunLike.congr_fun (hRat _) r)
  exact congrFun hEq x

/-- The rational `p`-adic integers in the completed integer lattice. -/
def padicBaseIntegersAtPlace {E : Type} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) (p : Nat.Primes)
    [w.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)})] : ℤ_[p] →+* intL (w.adicCompletion E) := by
  let v := ratPlace p
  letI : w.asIdeal.LiesOver v.asIdeal := liesOverRatPlace w p
  let e := PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p
  exact (((completionMap v w).comp (v.adicCompletionIntegers ℚ).subtype).comp e.toRingEquiv.toRingHom).codRestrict
    (intL (w.adicCompletion E)) fun a => by
      have hx : Valued.v ((e a).val : v.adicCompletion ℚ) ≤ 1 := (e a).property
      have hv := valued_completionMap v w ((e a).val : v.adicCompletion ℚ)
      exact hv.trans_le (pow_le_one₀ zero_le' hx)

/-- CM conjugation fixes the rational `p`-adic integers pointwise. -/
theorem cmConjAtFixedCompletion_fixesPadicIntegers {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : UpperTheory.V.Af.Bc.cPl w = w) (p : Nat.Primes)
    [w.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)})] (x : ℤ_[p]) :
    cmConjAtFixedCompletion w h (padicBaseIntegersAtPlace w p x : w.adicCompletion E) =
      (padicBaseIntegersAtPlace w p x : w.adicCompletion E) := by
  letI : w.asIdeal.LiesOver (ratPlace p).asIdeal := liesOverRatPlace w p
  exact cmConjAtFixedCompletion_fixesBase w h (ratPlace p)
    ((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p) x).val

private theorem gaussianI_negatedByConjugation : IsCMField.complexConj GaussianField gaussianI = -gaussianI := by
  let f : GaussianField →+* ℂ := Classical.choice inferInstance
  have h : (f gaussianI) ^ 2 = Complex.I ^ 2 := by rw [← map_pow, gaussianI_sq, map_neg, map_one, Complex.I_sq]
  apply f.injective
  rw [IsCMField.complexEmbedding_complexConj, map_neg]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> simp [h, Complex.conj_I]

/-- The Gaussian standard lattice at the actual ramified completion
admits an antidiagonal integral basis. -/
theorem gaussianDyadicCompletionIntegralBasis3 (w : HeightOneSpectrum (𝓞 GaussianField))
    [w.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] :
    let σ := cmConjAtFixedCompletion w (gaussianRamifiedConjugationFixed62 w)
    let hσv := valued_cmConjAtFixedCompletion w (gaussianRamifiedConjugationFixed62 w)
    ∃ T : GL (Fin 3) (intL (w.adicCompletion GaussianField)),
      cT (integralConjugation σ hσv) T.val * T.val = -antiHermitianGram3 _ := by
  let h := gaussianRamifiedConjugationFixed62 w
  let σ := cmConjAtFixedCompletion w h
  let hσv := valued_cmConjAtFixedCompletion w h
  let σI := integralConjugation σ hσv
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let i := algebraMap GaussianField (w.adicCompletion GaussianField) gaussianI
  have hi : i ^ 2 = -1 := by
    dsimp only [i]
    rw [← map_pow, gaussianI_sq, map_neg, map_one]
  have hVi : Valued.v i ^ 2 = 1 := by rw [← map_pow, hi, Valuation.map_neg, map_one]
  let i₀ : intL (w.adicCompletion GaussianField) := ⟨i, (pow_le_one_iff (by decide : (2 : ℕ) ≠ 0)).1 hVi.le⟩
  have hi₀ : i₀ ^ 2 = -1 := Subtype.ext hi
  have hσi : σI i₀ = -i₀ := by
    apply Subtype.ext
    change σ i = -i
    dsimp only [i]
    rw [cmConjAtFixedCompletion_above, gaussianI_negatedByConjugation, map_neg]
  exact gaussianIntegralBasisOfPadicMap3 σI (fun x => Subtype.ext (cmConjAtFixedCompletion_involutive w h x))
    (padicBaseIntegersAtPlace w p) (fun x => Subtype.ext (cmConjAtFixedCompletion_fixesPadicIntegers w h p x))
    i₀ hi₀ hσi

theorem eisensteinRamifiedCompletionIntegralBasis3 (w : HeightOneSpectrum (𝓞 (UpperTheory.V.Kstar 3)))
    [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] :
    let σ := cmConjAtFixedCompletion w (eisensteinRamifiedConjugationFixed62 w)
    let hσv := valued_cmConjAtFixedCompletion w (eisensteinRamifiedConjugationFixed62 w)
    ∃ T : GL (Fin 3) (intL (w.adicCompletion (UpperTheory.V.Kstar 3))),
      cT (integralConjugation σ hσv) T.val * T.val = -antiHermitianGram3 _ := by
  let h := eisensteinRamifiedConjugationFixed62 w
  let σ := cmConjAtFixedCompletion w h
  let hσv := valued_cmConjAtFixedCompletion w h
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let p : Nat.Primes := ⟨3, Nat.prime_three⟩
  exact eisensteinIntegralBasisOfPadicMap3 (integralConjugation σ hσv)
    (fun x => Subtype.ext (cmConjAtFixedCompletion_involutive w h x))
    (padicBaseIntegersAtPlace w p) (fun x => Subtype.ext (cmConjAtFixedCompletion_fixesPadicIntegers w h p x))

theorem gaussianDyadicFullLatticeIwasawa3 (w : HeightOneSpectrum (𝓞 GaussianField))
    [w.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] :
    StandardUnitaryFullLatticeIwasawa3 (cmConjAtFixedCompletion w (gaussianRamifiedConjugationFixed62 w)) := by
  let hw := gaussianRamifiedConjugationFixed62 w
  obtain ⟨T, hT⟩ := gaussianDyadicCompletionIntegralBasis3 w
  exact ⟨T, standardUnitaryIwasawaOfIntegralAntidiagonalBasis3
    (cmConjAtFixedCompletion w hw) (cmConjAtFixedCompletion_involutive w hw)
    (valued_cmConjAtFixedCompletion w hw) T hT⟩

theorem eisensteinRamifiedFullLatticeIwasawa3 (w : HeightOneSpectrum (𝓞 (Kstar 3)))
    [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})] :
    StandardUnitaryFullLatticeIwasawa3 (cmConjAtFixedCompletion w (eisensteinRamifiedConjugationFixed62 w)) := by
  let hw := eisensteinRamifiedConjugationFixed62 w
  obtain ⟨T, hT⟩ := eisensteinRamifiedCompletionIntegralBasis3 w
  exact ⟨T, standardUnitaryIwasawaOfIntegralAntidiagonalBasis3
    (cmConjAtFixedCompletion w hw) (cmConjAtFixedCompletion_involutive w hw)
    (valued_cmConjAtFixedCompletion w hw) T hT⟩

#print axioms cmConjAtFixedCompletion_involutive
#print axioms valued_cmConjAtFixedCompletion
#print axioms cmConjAtFixedCompletion_above
#print axioms padicBaseIntegersAtPlace
#print axioms cmConjAtFixedCompletion_fixesPadicIntegers
#print axioms gaussianDyadicCompletionIntegralBasis3
#print axioms eisensteinRamifiedCompletionIntegralBasis3
#print axioms gaussianDyadicFullLatticeIwasawa3
#print axioms eisensteinRamifiedFullLatticeIwasawa3

end

end K124
