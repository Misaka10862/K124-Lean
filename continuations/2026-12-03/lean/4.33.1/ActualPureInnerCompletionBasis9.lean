import ActualRamifiedConjugation5
import RankThreeRamifiedFullLatticeIwasawa
import GroundTheory.GlobalFields.SemilocalAlgebras.ContinuousCompletionMap
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
Exact proof extraction from the original `RankThreeRamifiedCompletionIwasawa`.
The original public names and mathematical types are retained.  Only the
abbreviation `UpperTheory.V.Af.Bc.cPl` is expanded to its defining `conjSrc`.
No lattice arithmetic or Iwasawa theorem is reproved: the final theorem uses
`eisensteinIntegralBasisOfPadicMap3` on the original completed integer ring.
The accompanying Stage 9 override removes these declarations from the old
module and imports this file, preventing duplicate declarations.
-/

noncomputable section
namespace K124
open NumberField IsDedekindDomain HeightOneSpectrum Matrix Formalism.UG
  GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Global.SemiLocal
  UpperTheory.V
open scoped Matrix Pointwise ComplexConjugate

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

private theorem cmConjAtFixedCompletion_cont {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : GlobalTheory.CuspRep.conjSrc (IsCMField.complexConj E).toRingEquiv w = w) : Continuous (cmConjAtFixedCompletion w h) :=
  cmConjAtFixedCompletion_continuous w h

private theorem cmConjAtFixedCompletion_fixesBase {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (h : GlobalTheory.CuspRep.conjSrc (IsCMField.complexConj E).toRingEquiv w = w) (v : HeightOneSpectrum (𝓞 ℚ))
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
    (w : HeightOneSpectrum (𝓞 E)) (h : GlobalTheory.CuspRep.conjSrc (IsCMField.complexConj E).toRingEquiv w = w) (p : Nat.Primes)
    [w.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)})] (x : ℤ_[p]) :
    cmConjAtFixedCompletion w h (padicBaseIntegersAtPlace w p x : w.adicCompletion E) =
      (padicBaseIntegersAtPlace w p x : w.adicCompletion E) := by
  letI : w.asIdeal.LiesOver (ratPlace p).asIdeal := liesOverRatPlace w p
  exact cmConjAtFixedCompletion_fixesBase w h (ratPlace p)
    ((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p) x).val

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

#print axioms padicBaseIntegersAtPlace
#print axioms cmConjAtFixedCompletion_fixesPadicIntegers
#print axioms eisensteinRamifiedCompletionIntegralBasis3
end K124
