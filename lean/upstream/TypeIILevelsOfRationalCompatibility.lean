import ActualQuadraticNewformTwist
import AttachedNewformLevelOfLocalK1
import GaussianTypeIINormalizedLevel8
import EisensteinTypeIIVerifiedFourier62
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.TWDAway
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.TWDAbove
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.LevelIso

namespace K124

open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
  GlobalTheory.CuspRep GlobalTheory.GalOfCusp GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.Pst
  UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Nf
open scoped Matrix

attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

open private semisimpleOfIrreducible from TypeIIActualFrobenius
open private vQ isPlaceOver_vQ from Development.AutomorphicArithmetic.AutomorphicVarieties.CharacterLevelBounds.PlacesQ
open private levelSixRootsFixedAwayFromThree from TypeIIRationalDeterminants
open private levelEightRootsFixedAtOddPrime primeNotDvdEightOfNeTwo from GaussianTypeIINormalizedLevel8
open private not_mem_of_not_dvd from
  Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.LevelKO

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def TypeIIRationalAwayComparison
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : Qbar ℓ ≃+* ℂ) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (π : TR.CuspSub ℚ 2) : Prop :=
  ∀ (w : HeightOneSpectrum (𝓞 ℚ)) (σ : SmIrr (GL (Fin 2) (w.adicCompletion ℚ))),
    π.IsLocComp w σ → (ℓ : 𝓞 ℚ) ∉ w.asIdeal → ∀ (A : ValuationSubring Ω) (hA : IsPlaceOver A w),
    ∃ rc : IrrGL (w.adicCompletion ℚ) → WD hA, IsRec hA rc ∧ IsWDOf ι W (rc (algNorm σ))

/-- The local data for the actual normalized rational Type II attachment.
At the coefficient prime the output is the unramified Weil--Deligne
parameter, after the two separated flag weights have been applied. -/
def TypeIIRationalLocalComparison62 (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ) : Prop :=
  ∀ (M : ℕ) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)),
    IsIrr W → Level ℓ M ![(62 : ℤ), -62] W → IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W) →
    ∀ (π : TR.CuspSub ℚ 2), π.IsRegAlg → AttR ι W π →
    TypeIIRationalAwayComparison ι W π ∧
    (¬ ℓ ∣ M → ∀ (w : HeightOneSpectrum (𝓞 ℚ)) (σ : SmIrr (GL (Fin 2) (w.adicCompletion ℚ))),
      π.IsLocComp w σ → (ℓ : 𝓞 ℚ) ∈ w.asIdeal →
      ∃ (A : ValuationSubring Ω) (hA : IsPlaceOver A w) (rc : IrrGL (w.adicCompletion ℚ) → WD hA),
        IsRec hA rc ∧ (rc (algNorm σ)).unr)

/-- At the coefficient prime the unramified conclusion follows from
the full compatibility and the actual opposite-weight level flag. -/
theorem typeIIRationalComparisonOfFullLocalGlobal62
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : Qbar ℓ ≃+* ℂ) (hTwo : ℓ ≠ 2)
    (hAway : ∀ (M : ℕ) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)),
      IsIrr W → Level ℓ M ![(62 : ℤ), -62] W → IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W) →
      ∀ (π : TR.CuspSub ℚ 2), π.IsRegAlg → AttR ι W π → TypeIIRationalAwayComparison ι W π)
    (hAt : UpperTheory.V.Af.CompatAtLQ) (hLLC : GlobalTheory.Published.LocalLanglandsGL) :
    TypeIIRationalLocalComparison62 Ω ι := by
  intro M W hIrr hL hD π hReg hAtt
  refine ⟨hAway M W hIrr hL hD π hReg hAtt, fun hℓM w σ hσ hw => ?_⟩
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (fun h => hℓM (by rw [h]; exact dvd_zero ℓ))
  obtain ⟨A, hA, χ, κ, hχ, hF, hκ, hOr⟩ := hL.above w hw
  obtain ⟨O, _, _, _, Bw, hj⟩ := exists_bridge (l := ℓ) hA hw
  obtain ⟨rc, hRec, _⟩ := hLLC.1 ℚ Ω A w hA
  obtain ⟨J, hJ⟩ := rankTwoAlternatingUnit (Qbar ℓ)
  have hDual : ∃ θ, IsCycWt ℓ 0 θ ∧ DualTw W θ :=
    ⟨Matrix.GeneralLinearGroup.det.comp W, hD, J, fun s => hJ (W s).val⟩
  have hWeight : StrictAnti (![62, -62] : Fin 2 → ℤ) := by
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    fin_cases i
    norm_num
  obtain ⟨hPst, hCmp⟩ := hAt 2 (by decide) 0 ℓ hTwo Ω ι W π hL.cont hIrr
    M ![62, -62] hM hWeight hL hDual hReg hAtt w A hA O Bw hj
  let P := (UpperTheory.V.HV.DescentVanishingReductions.published_hypotheses_from_patching_alt
    UpperTheory.V.SmallClassNumbers.litN UpperTheory.V.Z.Tf.SR.descWeak).toClassicalTheorems
  have hFlag : FlagAt M ![(62 : ℤ), -62] W A κ := ⟨χ, hχ, hF, hκ⟩
  have hLocal := UpperTheory.V.Af.weil_deligne_above_of_printed_results P ℚ Ω ℓ hTwo
    ι 2 M hM ![62, -62] W hL.cont w A hA O Bw hj κ hFlag hPst hOr
  rw [hCmp σ hσ rc hRec] at hLocal
  obtain ⟨ξ, b, hξ, he, hN, hI⟩ := hLocal
  refine ⟨A, hA, rc, hRec, ?_⟩
  rw [← he, WD.unr_mk]
  refine ⟨hN, fun t => ?_⟩
  rw [hI t]
  have hFix := UpperTheory.inertia_fixes_roots_of_unity_prime_to_residue_char ℚ Ω w A hA M
    (not_mem_of_not_dvd hw hℓM) t t.property
  simp [fun i => hξ i t hFix, Module.End.one_eq_id]

private theorem fixedK1OfUnramifiedParameter
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    {w : HeightOneSpectrum (𝓞 ℚ)} {A : ValuationSubring Ω} {h : IsPlaceOver A w}
    (rc : IrrGL (w.adicCompletion ℚ) → WD h) (hRec : IsRec h rc)
    (σ : SmIrr (GL (Fin 2) (w.adicCompletion ℚ))) (hUnr : (rc (algNorm σ)).unr) (c : ℕ) :
    HasFixed σ.ρ (UpperTheory.V.Sd.K1 w c) := by
  obtain ⟨_, _, _, _, H⟩ := hRec
  obtain ⟨v, hv₀, hv⟩ := UpperTheory.hasFixed_of_algNorm_fixed_ne_bot ℚ w 2 σ _ le_rfl ((H.sph _).2 hUnr)
  exact ⟨v, hv₀, fun u hu => hv u (classicalK1_le_maximalCompact w c hu)⟩

private theorem fixedK1AwayFromRootRamification
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : Qbar ℓ ≃+* ℂ) (M : ℕ) (hM : 1 ≤ M) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ))
    (hLev : Level ℓ M ![(62 : ℤ), -62] W)
    (w : HeightOneSpectrum (𝓞 ℚ)) (σ : SmIrr (GL (Fin 2) (w.adicCompletion ℚ)))
    (hAway : (ℓ : 𝓞 ℚ) ∉ w.asIdeal)
    (hRoot : ∀ (A : ValuationSubring Ω), IsPlaceOver A w →
      ∀ s ∈ Ine (F := ℚ) A, ∀ z : Ω, z ^ M = 1 → s z = z)
    (hComp : ∀ (A : ValuationSubring Ω) (hA : IsPlaceOver A w),
      ∃ rc : IrrGL (w.adicCompletion ℚ) → WD hA, IsRec hA rc ∧ IsWDOf ι W (rc (algNorm σ)))
    (c : ℕ) : HasFixed σ.ρ (UpperTheory.V.Sd.K1 w c) := by
  let P := (UpperTheory.V.HV.DescentVanishingReductions.published_hypotheses_from_patching_alt
    UpperTheory.V.SmallClassNumbers.litN UpperTheory.V.Z.Tf.SR.descWeak).toClassicalTheorems
  obtain ⟨A, hA, χ, hχ, hDiag⟩ := hLev.away w hAway
  obtain ⟨rc, hRec, hCmp⟩ := hComp A hA
  obtain ⟨η, b, hη, he, hN, hI⟩ := UpperTheory.V.Af.weil_deligne_away_of_printed_results
    P ℚ Ω ℓ ι 2 M hM W hLev.cont w hAway A hA χ hχ hDiag _ hCmp
  have hu : (rc (algNorm σ)).unr := by
    rw [← he, WD.unr_mk]
    refine ⟨hN, fun s => ?_⟩
    rw [hI s]
    simp [fun i => hη i s (hRoot A hA s s.property), Module.End.one_eq_id]
  exact fixedK1OfUnramifiedParameter rc hRec σ hu c

private theorem rationalNormMemAsIdeal (w : HeightOneSpectrum (𝓞 ℚ)) :
    (normV w : 𝓞 ℚ) ∈ w.asIdeal := by
  rw [(places w).2.1]
  exact Ideal.mem_span_singleton_self _

private theorem rationalPlaceNormOfPrimeInIdeal (w : HeightOneSpectrum (𝓞 ℚ))
    {p : ℕ} (hp : p.Prime) (hw : (p : 𝓞 ℚ) ∈ w.asIdeal) : normV w = p := by
  rw [(places w).2.1, Ideal.mem_span_singleton] at hw
  have h := map_dvd Rat.ringOfIntegersEquiv hw
  rw [map_natCast, map_natCast] at h
  exact ((Nat.dvd_prime hp).mp (Int.natCast_dvd_natCast.mp h)).resolve_left (places w).1.ne_one

private theorem rationalPlaceEqOfSameNorm (w w' : HeightOneSpectrum (𝓞 ℚ)) (h : normV w = normV w') : w = w' := by
  apply HeightOneSpectrum.ext
  rw [(places w).2.1, (places w').2.1, h]

/-- Assemble the Eisenstein Type II conductor argument from the actual
local comparison, including the coefficient prime. -/
theorem eisensteinTypeIILevelBoundOfRationalComparison62
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : Qbar ℓ ≃+* ℂ) (hℓ : ¬ ℓ ∣ 6) (hComp : TypeIIRationalLocalComparison62 Ω ι) :
    EisensteinTypeIILevelBound62 Ω ι := by
  intro W f hIrr hAtt hL hD
  apply newformLevelDvdOfUntwistedLocalFixed ι 62 (by decide) f W (semisimpleOfIrreducible W hIrr) hAtt 3 (by decide)
  intro π hReg hπ w σ hσ
  have h := hComp 6 W hIrr hL hD π hReg hπ
  by_cases hAt : (ℓ : 𝓞 ℚ) ∈ w.asIdeal
  · obtain ⟨A, hA, rc, hRec, hUnr⟩ := h.2 hℓ w σ hσ hAt
    exact fixedK1OfUnramifiedParameter rc hRec σ hUnr _
  by_cases hw : normV w = 3
  · exact eisensteinTypeIILocalK1AtThreeOfComparison hℓ UpperTheory.V.SmallClassNumbers.litN.aut.art
      ι f W hIrr hL hD hAtt w hw hAt σ (h.1 w σ hσ hAt)
  exact fixedK1AwayFromRootRamification ι 6 (by decide) W hL w σ hAt
    (levelSixRootsFixedAwayFromThree (normV w) (places w).1 hw w (rationalNormMemAsIdeal w))
    (h.1 w σ hσ hAt) _

private theorem quadraticAtEightUnramifiedOverThree
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (η : G ℚ Ω →* (Qbar ℓ)ˣ) (hη : KillsMu 8 η) (A : ValuationSubring Ω) (hA : A.valuation (3 : Ω) < 1)
    (s : G ℚ Ω) (hs : s ∈ Ine (F := ℚ) A) : η s = 1 := by
  letI : Fact (3 : ℕ).Prime := ⟨Nat.prime_three⟩
  have hA' : A.valuation ((3 : ℕ) : Ω) < 1 := by simpa using hA
  have hW := isPlaceOver_vQ A hA'
  have hw : (3 : 𝓞 ℚ) ∈ (vQ 3).asIdeal := Ideal.mem_span_singleton_self _
  exact hη s (levelEightRootsFixedAtOddPrime 3 Nat.prime_three (by decide) (vQ 3) hw A hW s hs)

/-- The normalized Gaussian Type II witness admits the actual level-eight
comparison needed at the inert probe once the rational compatibility holds. -/
theorem gaussianTypeIIReducedNewformOfRationalComparison62
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime] (hOdd : 2 < ℓ)
    (ι : Qbar ℓ ≃+* ℂ) (hComp : TypeIIRationalLocalComparison62 Ω ι)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (f : Newform 125)
    (hIrr : IsIrr W) (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))))
    (hL : Level ℓ 8 ![(62 : ℤ), -62] W) (hD : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W)) :
    ∃ (η : G ℚ Ω →* (Qbar ℓ)ˣ) (g : Newform 125),
      Continuous η ∧ (∀ s, η s ^ 2 = 1) ∧
      (∀ A : ValuationSubring Ω, A.valuation (3 : Ω) < 1 → ∀ s ∈ Ine (F := ℚ) A, η s = 1) ∧
      g.Att ι (tw (tw W η) (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))) ∧ g.M ∣ 8 := by
  obtain ⟨η, hη, hCont, hSq, hI', hL', hEqD, hKillD, w₂, A₂, hw₂, hA₂, hDiag, t, ht, hNeg⟩ :=
    gaussianTypeIIMixedInertiaOfQuadraticTwist hOdd ι f W hIrr hL hD hAtt
  obtain ⟨g, hg⟩ : ∃ g : Newform 125, g.Att ι (tw (tw W η) (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))) :=
    newformExistsForQuadraticTwist ι 62 (by decide) f W hIrr hAtt η 8 (by decide) hη hSq
  refine ⟨η, g, hCont, hSq, quadraticAtEightUnramifiedOverThree η hη, hg, ?_⟩
  have hD' : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp (tw W η)) := hEqD.symm ▸ hD
  have hℓ : ¬ ℓ ∣ 8 := primeNotDvdEightOfNeTwo Fact.out (by omega)
  apply newformLevelDvdOfUntwistedLocalFixed ι 62 (by decide) g (tw W η)
    (semisimpleOfIrreducible _ hI') hg 8 (by decide)
  intro π hReg hπ w σ hσ
  have h := hComp 8 (tw W η) hI' hL' hD' π hReg hπ
  by_cases hAt : (ℓ : 𝓞 ℚ) ∈ w.asIdeal
  · obtain ⟨A, hA, rc, hRec, hUnr⟩ := h.2 hℓ w σ hσ hAt
    exact fixedK1OfUnramifiedParameter rc hRec σ hUnr _
  by_cases hw : normV w = 2
  · have hSame := rationalPlaceEqOfSameNorm w w₂ (hw.trans (rationalPlaceNormOfPrimeInIdeal w₂ Nat.prime_two hw₂).symm)
    subst w
    obtain ⟨rc, hRec, hCmp⟩ := h.1 w₂ σ hσ hAt A₂ hA₂
    have hNon : (Matrix.GeneralLinearGroup.det.comp W) t ≠ 1 := by
      intro he
      have e := congrArg Units.val he
      change (W t).val.det = 1 at e
      rw [hNeg] at e
      norm_num at e
    exact rationalTypeIIMixedInertiaHasFixedAtModulus hAt hA₂ UpperTheory.V.SmallClassNumbers.litN.aut.art
      ι (tw W η) rc hRec σ 8 (by decide) _ hKillD hDiag ⟨t, ht⟩ hNon hCmp
  exact fixedK1AwayFromRootRamification ι 8 (by decide) (tw W η) hL' w σ hAt
    (levelEightRootsFixedAtOddPrime (normV w) (places w).1 hw w (rationalNormMemAsIdeal w))
    (h.1 w σ hσ hAt) _

theorem eisensteinTypeIIAtTwoOfRationalComparison62
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra K Ω] [IsScalarTower ℚ K Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : Qbar ℓ ≃+* ℂ) (hℓ : ¬ ℓ ∣ 6) (hComp : TypeIIRationalLocalComparison62 Ω ι)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (hAdm : UpperTheory.V.Z.Win.Dn.Adm2A ι 62 6 ρ)
    (A : ValuationSubring Ω) (hA : A.valuation (2 : Ω) < 1) (σ : G K Ω) (hσ : IsFrob A (2 ^ 2) σ) :
    EisensteinSpectralTraceAtTwo (Qbar ℓ) (ρ σ).val.trace := by
  have hTwo : 2 ≠ ℓ := fun h => hℓ (h ▸ (by decide : 2 ∣ 6))
  exact eisensteinTypeIISpectrumAtTwoOfLevelBound62 hTwo ι ρ hAdm A hA σ hσ
    (eisensteinTypeIILevelBoundOfRationalComparison62 ι hℓ hComp)

theorem eisensteinTypeIIAtFiveOfRationalComparison62
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra K Ω] [IsScalarTower ℚ K Ω] {ℓ : ℕ} [Fact ℓ.Prime] (hFive : 5 ≠ ℓ)
    (ι : Qbar ℓ ≃+* ℂ) (hℓ : ¬ ℓ ∣ 6) (hComp : TypeIIRationalLocalComparison62 Ω ι)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (hAdm : UpperTheory.V.Z.Win.Dn.Adm2A ι 62 6 ρ)
    (A : ValuationSubring Ω) (hA : A.valuation (5 : Ω) < 1) (σ : G K Ω) (hσ : IsFrob A (5 ^ 2) σ) :
    EisensteinSpectralTraceAtFive (Qbar ℓ) (ρ σ).val.trace :=
  eisensteinTypeIISpectrumAtFiveOfLevelBound62 hFive ι ρ hAdm A hA σ hσ
    (eisensteinTypeIILevelBoundOfRationalComparison62 ι hℓ hComp)

#print axioms eisensteinTypeIILevelBoundOfRationalComparison62
#print axioms gaussianTypeIIReducedNewformOfRationalComparison62
#print axioms typeIIRationalComparisonOfFullLocalGlobal62
#print axioms eisensteinTypeIIAtTwoOfRationalComparison62
#print axioms eisensteinTypeIIAtFiveOfRationalComparison62

end K124
