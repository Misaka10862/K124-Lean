import TypeIILevelsOfRationalCompatibility
import SphericalOfSeparatedUnramifiedFactors
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.TemperedLocalComponents.CompatAtLQ
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.TemperedLocalComponents.RealExistenceFromPublished
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.FlagPol
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.SsCalcP
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.UnlGap

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.GalOfCusp
  GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
  UpperTheory.V UpperTheory.V.Af Polynomial
open scoped Matrix

attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

open private not_mem_of_not_dvd from
  Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.LevelKO

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

/-- Instantiate the rational Type II comparison from the verified Galois
attachment theorems. The separated weights determine the monodromy at
the coefficient prime from the Weil characteristic polynomials. -/
theorem typeIIRationalCompatibilityOfClassical62
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (P : Hypotheses₂)
    (hTwo : ℓ ≠ 2) (ι : Qbar ℓ ≃+* ℂ) : TypeIIRationalLocalComparison62 Ω ι := by
  intro M W hIrr hLevel hDet π hReg hAtt
  have hLLC : GlobalTheory.Published.LocalLanglandsGL :=
    GlobalTheory.LocLanglandsBridge.localLanglandsGL_of_depthZero_zelevinsky_bernstein
      P.litN.loc.llc P.litN.loc.conv P.litN.loc.dzc P.litN.loc.dzi P.litN.loc.brauer P.litN.loc.chev
      P.litN.aut.art P.litN.loc.exh P.litN.loc.multi P.litN.loc.cos P.litN.loc.zel P.litN.loc.geo P.litN.loc.bz
  let θ := Matrix.GeneralLinearGroup.det.comp W
  obtain ⟨J, hJ⟩ := rankTwoAlternatingUnit (Qbar ℓ)
  have hDual : DualTw W θ := ⟨J, fun s => hJ (W s).val⟩
  letI : Fact ((2 : ℕ) = 2) := ⟨rfl⟩
  refine ⟨?_, ?_⟩
  · intro w σ hσ hw A hA
    obtain ⟨χ, hχ, -⟩ := selfDualQ P 2 (by decide) 0 ℓ Ω ι W π θ hDet hDual hAtt
    obtain ⟨_, _, _, _, _, hUnique⟩ := realExistence_from_published P ℚ Ω ℓ ι 2 (by decide) π χ hReg
      ⟨fun v v' => by rw [Subsingleton.elim v v'], hχ⟩
    obtain ⟨rc, hRec, _⟩ := hLLC.1 ℚ Ω A w hA
    exact ⟨rc, hRec, (hUnique W hLevel.cont hAtt).away w hw A hA rc hRec σ hσ⟩
  · intro hℓM w σ hσ hw
    have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (fun h => hℓM (by rw [h]; exact dvd_zero ℓ))
    obtain ⟨A, hA, κ, hFlag⟩ := (Lev.LevelF.of_level hLevel).above w hw
    obtain ⟨O, _, _, _, Bw, hj⟩ := exists_bridge (l := ℓ) hA hw
    obtain ⟨rc, hRec, _⟩ := hLLC.1 ℚ Ω A w hA
    have hAnti : StrictAnti ![(62 : ℤ), -62] := by
      refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
      fin_cases i
      norm_num
    obtain ⟨hPst, hLoc⟩ := compatAtLQ P 2 le_rfl 0 ℓ hTwo Ω ι W π hLevel.cont hIrr
      M ![(62 : ℤ), -62] hM hAnti hLevel ⟨θ, hDet, hDual⟩ hReg hAtt w A hA O Bw hj
    obtain ⟨μ, hPoly, hI, hShift⟩ := Lev.flagPol ℚ Ω ℓ ι 2 M hM ![(62 : ℤ), -62]
      W hLevel.cont w A hA O Bw hj κ hFlag hPst
    have hUnit (i : Fin 2) (s : Ine (F := ℚ) A) : μ i (ineIncl hA s) = 1 :=
      hI i s (UpperTheory.inertia_fixes_roots_of_unity_prime_to_residue_char ℚ Ω w A hA M
        (not_mem_of_not_dvd hw hℓM) s s.property)
    have hGap : ∀ i j : Fin 2, ![(62 : ℤ), -62] i ≠ ![(62 : ℤ), -62] j + 1 := by decide
    have hGap' := Lev.unlGap ℚ Ω ℓ 2 M hM ![(62 : ℤ), -62] W w hw A hA κ hFlag hGap
    have hSeparated (i j : Fin 2) : ∃ s : Weil hA, (μ i s : ℂ) ≠ ((normV w : ℕ) : ℂ) ^ deg s * μ j s := by
      by_contra h
      push_neg at h
      exact (hShift i j h).elim (hGap' i j) (hGap' j i)
    have hAb := (Lev.ssCalc ℚ Ω A w hA).1 2 _ μ hPoly
    have hComp (s : Weil hA) : (rc (algNorm σ)).charPol s = ∏ i, (X - C (μ i s : ℂ)) :=
      (hLoc σ hσ rc hRec (Or.inl hAb) s).symm.trans (hPoly s)
    exact ⟨A, hA, rc, hRec, wdUnramifiedOfSeparatedFactors w A hA _ μ hComp hUnit hSeparated⟩

#print axioms typeIIRationalCompatibilityOfClassical62

end K124
