import MixedPrincipalSeriesK1
import TypeIIMixedLocalCharacters
import TypeIIRationalDeterminants
import Formalism.LocalToGlobal.ProjectiveLattices.LocFld
import Development.AbelianVarietyTheory.Proofs.SatakeParameters.PrincipalSeriesAppendEquivParabolicProduct
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.PrinSeriesIrreducible
import Development.AutomorphicArithmetic.AutomorphicVarieties.BuildingsResidueChars.HasFixedOfAlgNormFixedNeBot

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.CuspRep
  GlobalTheory.GalOfCusp GlobalTheory.WeilDeligne UpperTheory.V.Af UpperTheory.V.Af.Nf ValuativeRel Matrix
open scoped Matrix

attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

open private memSpanIffAdicValuation from MixedPrincipalSeriesK1
open private UpperTheory.V.Z.Sym.W.prinSeries_irreducible from
  Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.PrinSeriesIrreducible
open private UpperTheory.V.hasFixed_of_equiv from
  Development.AutomorphicArithmetic.AutomorphicVarieties.BuildingsResidueChars.HasFixedOfAlgNormFixedNeBot

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

private theorem principalSeriesOneEquivDet
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (hAbs : absPow k 1 ≠ 1) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    Nonempty ((detRep (Fin 1) χ).Equiv (prinSeries (fun _ : Fin 1 => χ))) := by
  have hIrr := UpperTheory.V.Z.Sym.W.prinSeries_irreducible (fun _ : Fin 1 => χ) (fun _ => hχ)
    (fun _ _ he => hAbs (mul_left_cancel (he.symm.trans (mul_one χ).symm)))
  have hInd : (ofChar (torusChar (fun _ : Fin 1 => χ))).comp (leviTorus k (Fin 1)).symm.toMonoidHom =
      ofChar (detLevi (points (Fin 1)) χ) := by
    refine MonoidHom.ext fun g => LinearMap.ext fun y => ?_
    show ofChar (torusChar (fun _ : Fin 1 => χ)) ((leviTorus k (Fin 1)).symm g) y = ofChar _ g y
    rw [ofChar_apply, ofChar_apply, detLevi_apply, torusChar_apply]
    have hn (i : Fin 1) : modExp (fun _ : Fin 1 => Unit) i = 0 := by
      rw [modExp_fin _ (fun _ => by simp)]
      fin_cases i
      norm_num
    have hDet (i : Fin 1) : (leviTorus k (Fin 1)).symm g i = GeneralLinearGroup.det (g i) := rfl
    simp [hn, hDet]
  have hSub := isSubquotient_detRep_parInd (points (Fin 1)) hχ
  rw [← hInd] at hSub
  obtain ⟨e⟩ := hSub.nonempty_equiv (isIrreducible_ofChar _) hIrr
  exact ⟨e.symm⟩

private theorem twoWeilCharactersAsDirectSum
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {w : HeightOneSpectrum (𝓞 F)} {A : ValuationSubring Ω} (h : IsPlaceOver A w)
    (μ : Fin 2 → Weil h →* ℂˣ) (hμ : ∀ i, GlobalTheory.WeilDeligne.IsSmooth (μ i)) :
    WD.mk (WDRep.ofChars h μ hμ) =
      (WD.lpOfChar h (μ 0) (hμ 0)).lpSum (WD.lpOfChar h (μ 1) (hμ 1)) := by
  rw [WD.lpOfChar, WD.lpOfChar, WD.lpSum_mk, WD.mk_eq_mk]
  let e₁ := (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  let e := (LinearEquiv.finTwoArrow ℂ ℂ).trans (e₁.prodCongr e₁)
  refine ⟨e, fun g x => ?_, fun x => ?_⟩
  · rw [WDRep.ofChars_ρ, WDRep.sum_ρ, WDRep.ofChars_ρ, WDRep.ofChars_ρ]
    apply Prod.ext <;> funext i
    · change (diagEnd (fun j => (μ j g : ℂ)) x) 0 = diagEnd (fun _ : Fin 1 => (μ 0 g : ℂ)) (fun _ => x 0) i
      simp only [diagEnd_apply]
    · change (diagEnd (fun j => (μ j g : ℂ)) x) 1 = diagEnd (fun _ : Fin 1 => (μ 1 g : ℂ)) (fun _ => x 1) i
      simp only [diagEnd_apply]
  · simp [WDRep.sum_N]

private theorem normCharacterNontrivial
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {w : HeightOneSpectrum (𝓞 F)} {A : ValuationSubring Ω} {h : IsPlaceOver A w}
    {a : Weil h →* (w.adicCompletion F)ˣ} (ha : IsLocalArtin h a) :
    absPow (w.adicCompletion F) 1 ≠ 1 := by
  intro he
  have hAC : (absPow (w.adicCompletion F) (1 : ℂ)).comp a =
      GlobalTheory.WeilDeligne.unrChar h (qPow w 1) := by
    simpa only [Complex.ofReal_one] using ha.absPow_comp (1 : ℝ)
  rw [he] at hAC
  have e := congrArg (fun f : Weil h →* ℂˣ => (f (frob h) : ℂ)) hAC.symm
  simp only [GlobalTheory.WeilDeligne.unrChar_apply, deg_frob, zpow_one, MonoidHom.comp_apply,
    MonoidHom.one_apply, Units.val_one, coe_qPow_one] at e
  exact (GlobalTheory.WeilDeligne.one_lt_normV w).ne' (by exact_mod_cast e)

set_option backward.isDefEq.respectTransparency false in
/-- After local Langlands identifies the Weil--Deligne parameter as the
two mixed characters, the actual local representation has a (K_1)
fixed vector at the corresponding conductor bound. -/
theorem mixedLocalLanglandsHasFixedK1
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {w : HeightOneSpectrum (𝓞 F)} {A : ValuationSubring Ω} (h : IsPlaceOver A w)
    (hArt : GlobalTheory.Published.GlobalArtinReciprocity)
    (rc : IrrGL (w.adicCompletion F) → WD h) (hRec : IsRec h rc)
    (σ : SmIrr (GL (Fin 2) (w.adicCompletion F))) (M c : ℕ) (hM : 1 ≤ M)
    (hIdeal : IsLocalRing.maximalIdeal (w.adicCompletionIntegers F) ^ c ≤
      Ideal.span {(M : w.adicCompletionIntegers F)})
    (η : G F Ω →* ℂˣ) (hη : KillsMu M η) (s₀ : Ine (F := F) A) (hs₀ : η (s₀ : G F Ω) ≠ 1)
    (μ : Fin 2 → Weil h →* ℂˣ) (hμ : ∀ i, GlobalTheory.WeilDeligne.IsSmooth (μ i))
    (hWD : rc (algNorm σ) = WD.mk (WDRep.ofChars h μ hμ))
    (h₀ : ∀ s : Ine (F := F) A, μ 0 (ineIncl h s) = 1)
    (h₁ : ∀ s : Ine (F := F) A, μ 1 (ineIncl h s) = η (s : G F Ω)) :
    HasFixed σ.ρ (UpperTheory.V.Sd.K1 w c) := by
  let k := w.adicCompletion F
  obtain ⟨a, ha, ε, _, H⟩ := hRec
  obtain ⟨χ₀, χ₁, hχ₀, hχ₁, he₀, he₁, hUnr, hRam⟩ :=
    mixedWeilCharactersOfLocalArtin h hArt a ha M hM η hη μ hμ h₀ h₁
  let u := a (ineIncl h s₀)
  have hv : valuation k (u : k) = 1 := by
    apply (ord_eq_zero_iff).mp
    have hDeg : deg (ineIncl h s₀) = 0 := deg_eq_zero_iff.mpr s₀.property
    have ho := ha.ord_eq (ineIncl h s₀)
    rw [hDeg] at ho
    simpa [u] using ho
  have hχ₁u : χ₁ u ≠ 1 := by
    intro e
    apply hs₀
    rw [← h₁ s₀, he₁]
    exact e
  let χ : Fin 2 → kˣ →* ℂˣ := ![χ₀, χ₁]
  have hχ (i : Fin 2) : IsSmoothChar (χ i) := by
    fin_cases i
    · exact hχ₀
    · exact hχ₁
  have hAbs := normCharacterNontrivial ha
  have hGap (i j : Fin 2) : χ j ≠ χ i * absPow k 1 := by
    intro e
    by_cases hij : i = j
    · subst j
      apply hAbs
      refine MonoidHom.ext fun t => ?_
      have ee := DFunLike.congr_fun e t
      change χ i t = χ i t * absPow k 1 t at ee
      exact mul_left_cancel (ee.symm.trans (mul_one _).symm)
    · have ee := DFunLike.congr_fun e u
      change χ j u = χ i u * absPow k 1 u at ee
      rw [isUnram_absPow k 1 u hv, mul_one] at ee
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hχ₁u (ee.trans (hUnr u hv))
      · exact hχ₁u (ee.symm.trans (hUnr u hv))
      · exact hij rfl
  have hIrr := UpperTheory.V.Z.Sym.W.prinSeries_irreducible χ hχ hGap
  let ρ := (ofChar (torusChar χ)).comp (leviTorus k (Fin 2)).symm.toMonoidHom
  let π : IrrRep (GL (Fin 2) k) := by
    refine ⟨IndSp (points (Fin 2)) ρ, parInd (points (Fin 2)) ρ, ?_, ?_⟩
    · exact isSmooth_parInd _ _
    · exact hIrr
  let τ₀ := IrrRep.det (Fin 1) χ₀ hχ₀
  let τ₁ := IrrRep.det (Fin 1) χ₁ hχ₁
  let ψ₀ : Fin 1 → kˣ →* ℂˣ := fun _ => χ₀
  let ψ₁ : Fin 1 → kˣ →* ℂˣ := fun _ => χ₁
  have hχEq : Fin.append ψ₀ ψ₁ = χ := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨E₀⟩ := principalSeriesOneEquivDet hAbs χ₀ hχ₀
  obtain ⟨E₁⟩ := principalSeriesOneEquivDet hAbs χ₁ hχ₁
  obtain ⟨P₀⟩ := GlobalTheory.SmGL.PrinProd.stage_one ψ₀ ψ₁
  obtain ⟨P₁⟩ := GlobalTheory.SmGL.PrinProd.stage_two ψ₀ ψ₁
  have hProductEquiv : Nonempty (π.ρ.Equiv (prod₂ τ₀.ρ τ₁.ρ)) := by
    change Nonempty ((prinSeries χ).Equiv _)
    rw [← hχEq]
    exact ⟨((GlobalTheory.LocGL.prod₂Equiv E₀ E₁).trans (P₀.trans P₁)).symm⟩
  have hParam : rc (cls π) = rc (algNorm σ) := by
    rw [H.prod 1 1 τ₀ τ₁ π hProductEquiv, hWD, twoWeilCharactersAsDirectSum]
    have hCh₀ := H.one χ₀ hχ₀
    have hCh₁ := H.one χ₁ hχ₁
    change rc (cls τ₀) = _ at hCh₀
    change rc (cls τ₁) = _ at hCh₁
    have hLP {ν ν' : Weil h →* ℂˣ}
        (hν : GlobalTheory.WeilDeligne.IsSmooth ν) (hν' : GlobalTheory.WeilDeligne.IsSmooth ν')
        (e : ν = ν') : WD.lpOfChar h ν hν = WD.lpOfChar h ν' hν' := by
      subst ν'
      rfl
    rw [hCh₀, hCh₁, hLP (hμ 0) (ha.smooth hχ₀) he₀, hLP (hμ 1) (ha.smooth hχ₁) he₁]
  have hClass := H.bij.1 hParam
  have hM₀ : (M : w.adicCompletionIntegers F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hPrincipal : ∀ t : kˣ, valuation k (t : k) = 1 →
      (∃ r : w.adicCompletionIntegers F,
        r ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers F) ^ c ∧
          (r : k) = (t : k) - 1) → χ₁ t = 1 := by
    rintro t ht ⟨r, hr, hrt⟩
    apply hRam t ht
    rw [← hrt]
    exact (memSpanIffAdicValuation w _ _ hM₀).1 (hIdeal hr)
  obtain ⟨v, hv, hFix⟩ := mixedPrincipalSeriesHasFixedK1 w c χ₀ χ₁ hUnr hPrincipal
  have hK : HasFixed π.ρ (UpperTheory.V.Sd.K1 w c) := by
    refine ⟨v, ?_, fun g hg => ?_⟩
    · intro e
      have hz : v.val.val 1 = 0 := by rw [e]; rfl
      exact one_ne_zero (hv.symm.trans hz)
    · apply Subtype.ext
      apply Subtype.ext
      exact funext (hFix g hg)
  apply UpperTheory.hasFixed_of_algNorm_fixed_ne_bot F w 2 σ _ (classicalK1_le_maximalCompact w c)
  change (⟨2, π.cl⟩ : IrrGL k) = ⟨2, (algNorm σ).2⟩ at hClass
  have hCl : π.cl = (algNorm σ).2 := eq_of_heq (Sigma.mk.inj hClass).2
  change GlobalTheory.PRep.fixed (IrrCl.rep (algNorm σ).2).ρ (UpperTheory.V.Sd.K1 w c) ≠ ⊥
  rw [← hCl]
  obtain ⟨E⟩ := IrrRep.nonempty_equiv_rep π
  obtain ⟨x, hx, hFix⟩ := UpperTheory.V.hasFixed_of_equiv E hK
  exact (Submodule.ne_bot_iff _).2 ⟨x, GlobalTheory.Parabolic.mem_fixed.2 hFix, hx⟩

private theorem rationalAdicValuationNatCast
    (w : HeightOneSpectrum (𝓞 ℚ)) (M : ℕ) (hM : 1 ≤ M) :
    Valued.v (M : w.adicCompletion ℚ) = WithZero.exp (-(lev M w : ℤ)) := by
  have hM₀ : (M : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← map_natCast (algebraMap (𝓞 ℚ) (w.adicCompletion ℚ)) M,
    IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ (w.adicCompletion ℚ)]
  have hMap : @algebraMap ℚ (w.adicCompletion ℚ) _ _
      (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ w) =
      algebraMap ℚ (w.adicCompletion ℚ) := Subsingleton.elim _ _
  have hVal := Formalism.L2.Pj.LocFldPf.v_algebraMap (L := ℚ) w
    (algebraMap (𝓞 ℚ) ℚ (M : 𝓞 ℚ))
  rw [hMap] at hVal
  refine hVal.trans ?_
  refine (HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) w (M : 𝓞 ℚ)).trans ?_
  simpa only [lev, UpperTheory.V.Sd.ordI] using w.intValuation_if_neg hM₀

/-- The exponent used by `Newform` is the order of the actual ideal in
the completed valuation ring. -/
theorem rationalAdicLevelPower_le_spanNat
    (w : HeightOneSpectrum (𝓞 ℚ)) (M : ℕ) (hM : 1 ≤ M) :
    IsLocalRing.maximalIdeal (w.adicCompletionIntegers ℚ) ^ lev M w ≤
      Ideal.span {(M : w.adicCompletionIntegers ℚ)} := by
  obtain ⟨π, hπ⟩ := Formalism.L2.Pj.LocFldPf.exists_unif (L := ℚ) w
  intro r hr
  apply Ideal.mem_span_singleton.2
  apply ((HeightOneSpectrum.adicCompletionIntegers.integers ℚ w).le_iff_dvd (x := r)
    (y := (M : w.adicCompletionIntegers ℚ))).1
  change Valued.v (r : w.adicCompletion ℚ) ≤ Valued.v (M : w.adicCompletion ℚ)
  rw [rationalAdicValuationNatCast w M hM]
  have he := (Formalism.L2.Pj.LocFldPf.mem_max_pow_iff w hπ r (lev M w)).1 hr
  have hExp : (lev M w) • (-1 : ℤ) = -(lev M w : ℤ) := by
    simp
  simpa only [hπ, ← WithZero.exp_nsmul, hExp] using he

/-- Apply the fixed-vector theorem directly to a Type II representation
whose actual local--global comparison is available at the mixed place. -/
theorem rationalTypeIIMixedInertiaHasFixedAtModulus
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    {w : HeightOneSpectrum (𝓞 ℚ)} (hAway : (ℓ : 𝓞 ℚ) ∉ w.asIdeal)
    {A : ValuationSubring Ω} (h : IsPlaceOver A w)
    (hArt : GlobalTheory.Published.GlobalArtinReciprocity)
    (ι : Qbar ℓ ≃+* ℂ) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ))
    (rc : IrrGL (w.adicCompletion ℚ) → WD h) (hRec : IsRec h rc)
    (σ : SmIrr (GL (Fin 2) (w.adicCompletion ℚ))) (M : ℕ) (hM : 1 ≤ M)
    (η : G ℚ Ω →* (Qbar ℓ)ˣ) (hη : KillsMu M η)
    (hDiag : IsDiagOn W (Ine (F := ℚ) A) ![1, η])
    (s₀ : Ine (F := ℚ) A) (hs₀ : η (s₀ : G ℚ Ω) ≠ 1)
    (hCmp : IsWDOf ι W (rc (algNorm σ))) :
    HasFixed σ.ρ (UpperTheory.V.Sd.K1 w (lev M w)) := by
  obtain ⟨μ, hμ, hWD, h₀, h₁⟩ :=
    rankTwoAwayWeilDeligneOfMixedCyclotomicInertia hM ι W hAway h η hη hDiag s₀ hs₀ _ hCmp
  let δ := (Units.map ι.toRingHom.toMonoidHom).comp η
  have hδ : KillsMu M δ := fun s hs => by
    change Units.map ι.toRingHom.toMonoidHom (η s) = 1
    rw [hη s hs, map_one]
  have hδ₀ : δ (s₀ : G ℚ Ω) ≠ 1 := fun he => hs₀
    (Units.ext (ι.injective (by simpa [δ] using congrArg Units.val he)))
  exact mixedLocalLanglandsHasFixedK1 h hArt rc hRec σ M (lev M w) hM
    (rationalAdicLevelPower_le_spanNat w M hM) δ hδ s₀ hδ₀ μ hμ hWD h₀ h₁

private theorem rationalLevMul (w : HeightOneSpectrum (𝓞 ℚ)) {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) : lev (M * N) w = lev M w + lev N w := by
  have h := rationalAdicValuationNatCast w (M * N) (Nat.mul_pos hM hN)
  rw [Nat.cast_mul, map_mul, rationalAdicValuationNatCast w M hM,
    rationalAdicValuationNatCast w N hN, ← WithZero.exp_add] at h
  have he := WithZero.exp_inj.mp h
  omega

private theorem rationalLevGcd (w : HeightOneSpectrum (𝓞 ℚ)) {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) : lev (M.gcd N) w = min (lev M w) (lev N w) := by
  let K := w.adicCompletion ℚ
  let O := w.adicCompletionIntegers ℚ
  have hInt (z : ℤ) : Valued.v (z : K) ≤ 1 := (z : O).property
  have hNat (z : ℕ) : Valued.v (z : K) ≤ 1 := (z : O).property
  have hDvd {a b : ℕ} (h : a ∣ b) : Valued.v (b : K) ≤ Valued.v (a : K) := by
    obtain ⟨d, rfl⟩ := h
    rw [Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right' (hNat d)
  have hBez := congrArg (fun z : ℤ => (z : K)) (Nat.gcd_eq_gcd_ab M N)
  push_cast at hBez
  have hVal : Valued.v (M.gcd N : K) = max (Valued.v (M : K)) (Valued.v (N : K)) := by
    apply le_antisymm _ (max_le (hDvd (Nat.gcd_dvd_left M N)) (hDvd (Nat.gcd_dvd_right M N)))
    rw [hBez]
    refine (Valuation.map_add Valued.v _ _).trans (max_le_max ?_ ?_)
    · rw [Int.cast_mul, Int.cast_natCast, map_mul]
      exact mul_le_of_le_one_right' (hInt (Nat.gcdA M N))
    · rw [Int.cast_mul, Int.cast_natCast, map_mul]
      exact mul_le_of_le_one_right' (hInt (Nat.gcdB M N))
  have hg : 1 ≤ M.gcd N := Nat.gcd_pos_of_pos_left N hM
  rw [rationalAdicValuationNatCast w _ hg, rationalAdicValuationNatCast w _ hM,
    rationalAdicValuationNatCast w _ hN] at hVal
  by_cases h : lev M w ≤ lev N w
  · have hb := WithZero.exp_le_exp.2 (show (-(lev N w : ℤ)) ≤ -(lev M w : ℤ) by omega)
    rw [max_eq_left hb] at hVal
    have he := WithZero.exp_inj.mp hVal
    rw [min_eq_left h]
    omega
  · have hab : lev N w ≤ lev M w := by omega
    have hb := WithZero.exp_le_exp.2 (show (-(lev M w : ℤ)) ≤ -(lev N w : ℤ) by omega)
    rw [max_eq_right hb] at hVal
    have he := WithZero.exp_inj.mp hVal
    rw [min_eq_right hab]
    omega

/-- For the actual Eisenstein witness, compatibility at the ramified
place gives the local fixed vector of level three. -/
theorem eisensteinTypeIILocalK1AtThreeOfComparison
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ 6)
    (hArt : GlobalTheory.Published.GlobalArtinReciprocity)
    (ι : Qbar ℓ ≃+* ℂ) (f : Newform 125) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ))
    (hIrr : IsIrr W) (hLev : Level ℓ 6 ![(62 : ℤ), -62] W)
    (hD : IsCycWt ℓ 0 (GeneralLinearGroup.det.comp W))
    (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))))
    (w : HeightOneSpectrum (𝓞 ℚ)) (hw : normV w = 3) (hAway : (ℓ : 𝓞 ℚ) ∉ w.asIdeal)
    (σ : SmIrr (GL (Fin 2) (w.adicCompletion ℚ)))
    (hCompare : ∀ (A : ValuationSubring Ω) (hA : IsPlaceOver A w),
      ∃ rc : IrrGL (w.adicCompletion ℚ) → WD hA, IsRec hA rc ∧ IsWDOf ι W (rc (algNorm σ))) :
    HasFixed σ.ρ (UpperTheory.V.Sd.K1 w (lev 3 w)) := by
  have h3 : (3 : 𝓞 ℚ) ∈ w.asIdeal := by
    rw [(places w).2.1, hw]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨A, hA, hDiag, s, hs, hNeg⟩ := eisensteinTypeIIMixedInertia hℓ ι f W hIrr hLev hD hAtt w h3 hAway
  obtain ⟨rc, hRec, hCmp⟩ := hCompare A hA
  have hη := eisensteinTypeIIDeterminantKillsSix hℓ W hLev hD
  have hN : (GeneralLinearGroup.det.comp W) s ≠ 1 := by
    intro he
    have e := congrArg Units.val he
    change (W s).val.det = 1 at e
    rw [hNeg] at e
    norm_num at e
  have hVec := rationalTypeIIMixedInertiaHasFixedAtModulus hAway hA hArt ι W rc hRec σ 6 (by decide)
    _ hη hDiag ⟨s, hs⟩ hN hCmp
  have hTwo : lev 2 w = 0 := (places w).2.2.2 2 (by decide) (by rw [hw]; decide)
  have hSix : lev 6 w = lev 3 w := by
    change lev (2 * 3) w = lev 3 w
    rw [rationalLevMul w (by decide : 1 ≤ (2 : ℕ)) (by decide : 1 ≤ (3 : ℕ)), hTwo, zero_add]
  simpa only [hSix] using hVec

#print axioms mixedLocalLanglandsHasFixedK1
#print axioms rationalAdicLevelPower_le_spanNat
#print axioms rationalTypeIIMixedInertiaHasFixedAtModulus
#print axioms eisensteinTypeIILocalK1AtThreeOfComparison

end

end K124
