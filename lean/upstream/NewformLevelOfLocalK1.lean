import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.UnramifiedAlgebraicWeights
import TypeIIMixedLocalK1

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.CuspRep GlobalTheory.LocGL GlobalTheory.GalOfCusp Neutral.B1 Formalism.L2.Host UpperTheory.V UpperTheory.V.Af
  UpperTheory.V.Af.Nf CongruenceSubgroup

open private level_zero_eq_maximal_compact locGL_comm' normV_surj' LowS mem_LowS lowS_fin from
  Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.UnramifiedAlgebraicWeights
open private rationalLevMul rationalLevGcd from TypeIIMixedLocalK1
open scoped Classical

noncomputable section

local notation "Places" => HeightOneSpectrum (𝓞 ℚ)

set_option backward.isDefEq.respectTransparency false in
/-- Replace the local fixed-vector requirements at a finite collection
of places while preserving the holomorphic vector and the other finite
levels of the same cuspidal representation. -/
private theorem lowVectorWithNewLocalLevels
    (P : UpperTheory.V.Af.Hypotheses') (π : TR.CuspSub ℚ 2) (k M N : ℕ)
    (ψ : TR.Sm ℚ 2) (hψ : ψ ∈ π.V) (hψ₀ : ψ ≠ 0) (hLow : ψ ∈ LowS k)
    (hOld : ∀ q : Places, ψ ∈ Hi.fixd (UpperTheory.V.Sd.locSm ℚ q) (UpperTheory.V.Sd.K1 q (lev M q)))
    (S : Finset Places) (hLocal : ∀ (q : Places), q ∈ S →
      ∀ (σ : SmIrr (GL (Fin 2) (q.adicCompletion ℚ))),
      π.IsLocComp q σ → HasFixed σ.ρ (UpperTheory.V.Sd.K1 q (lev N q))) :
    ∃ x : π.V, x ≠ 0 ∧ x.val ∈ LowS k ∧
      ∀ q : Places, x.val ∈ Hi.fixd (UpperTheory.V.Sd.locSm ℚ q)
        (UpperTheory.V.Sd.K1 q (if q ∈ S then lev N q else lev M q)) := by
  classical
  revert hLocal
  induction S using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨⟨ψ, hψ⟩, fun h => hψ₀ (congrArg Subtype.val h), hLow, fun q => by simpa using hOld q⟩
  | insert w S hws ih =>
      intro hLocal
      obtain ⟨x, hx₀, hxLow, hxFix⟩ := ih (fun q hq => hLocal q (Finset.mem_insert_of_mem hq))
      let d (q : Places) := if q ∈ S then lev N q else lev M q
      let L : Submodule ℂ (TR.Sm ℚ 2) := LowS k ⊓
        ⨅ q : Places, ⨅ (_ : q ≠ w), Hi.fixd (UpperTheory.V.Sd.locSm ℚ q) (UpperTheory.V.Sd.K1 q (d q))
      let U : Submodule ℂ π.V := L.comap π.V.subtype
      have hU : ∀ h, ∀ y ∈ U, π.locRep w h y ∈ U := by
        intro h y hy
        simp only [U, L, Submodule.mem_comap, Submodule.mem_inf, Submodule.mem_iInf,
          Submodule.subtype_apply] at hy ⊢
        refine ⟨lowS_fin hy.1 _, fun q hq u hu => ?_⟩
        have hq' : TR.finRep ℚ 2 (locGL ℚ 2 q u) y.val = y.val := hy.2 q hq u hu
        change TR.finRep ℚ 2 (locGL ℚ 2 q u) (TR.finRep ℚ 2 (locGL ℚ 2 w h) y.val) =
          TR.finRep ℚ 2 (locGL ℚ 2 w h) y.val
        rw [← Module.End.mul_apply, ← map_mul, locGL_comm' hq, map_mul, Module.End.mul_apply, hq']
      have hxU : x ∈ U := by
        simp only [U, L, Submodule.mem_comap, Submodule.mem_inf, Submodule.mem_iInf, Submodule.subtype_apply]
        exact ⟨hxLow, fun q _ => hxFix q⟩
      have hU₀ : U ≠ ⊥ := by
        intro e
        have hxBot : x ∈ (⊥ : Submodule ℂ π.V) := e ▸ hxU
        exact hx₀ (by simpa using hxBot)
      obtain ⟨σ, hσ⟩ := (UpperTheory.V.Af.local_comp_real_of_printed_results P ℚ 2 π w).1
      have hIso := (UpperTheory.V.Af.local_comp_real_of_printed_results P ℚ 2 π w).2 σ hσ
      have hσf : HasFixed σ.ρ (UpperTheory.V.Sd.K1 w (lev N w)) :=
        hLocal w (Finset.mem_insert_self _ _) σ hσ
      obtain ⟨y, hyU, hy₀, hyw⟩ := UpperTheory.V.Af.GlobalFixedVectors.sub_fixed
        (V := ↥π.V) σ.ρ σ.irred (π.locRep w) hIso.2 U hU hU₀ _ hσf
      simp only [U, L, Submodule.mem_comap, Submodule.mem_inf, Submodule.mem_iInf,
        Submodule.subtype_apply] at hyU
      refine ⟨y, hy₀, hyU.1, fun q => ?_⟩
      by_cases hq : q = w
      · subst q
        simp only [Finset.mem_insert_self, if_true]
        exact fun u hu => congrArg Subtype.val (hyw u hu)
      · simpa only [Finset.mem_insert, hq, false_or, d] using hyU.2 q hq

private theorem newformLevelEqOfLocalK1OnShrunkPrimes
    (P : UpperTheory.V.Af.Hypotheses') (hS : Published.CuspSemisimpleReal)
    {k : ℕ} (hk : 2 ≤ k) (f : Newform k) (N : ℕ) (hN : 1 ≤ N) (hNM : N ∣ f.M)
    (hLocal : ∀ (π : TR.CuspSub ℚ 2),
      (∀ q : Places, ¬ normV q ∣ f.M → ∃ α β : ℂˣ,
        π.HasSat q {α, β} ∧
        (((normV q : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) * ((α : ℂ) + β) = f.a (normV q) ∧
        ((α * β : ℂˣ) : ℂ) = f.χ (normV q : ZMod f.M)) →
      ∀ (q : Places), lev N q < lev f.M q →
      ∀ (σ : SmIrr (GL (Fin 2) (q.adicCompletion ℚ))),
        π.IsLocComp q σ → HasFixed σ.ρ (UpperTheory.V.Sd.K1 q (lev N q))) : f.M = N := by
  classical
  by_contra hne
  have hM : 1 ≤ f.M := f.pos
  obtain ⟨π, ψ, hψ, hψ₀, hOld, hLow, hSat⟩ := UpperTheory.V.Z.Kato.NewVec.newVec hS P.admR k hk f
  have hM₀ : Ideal.span {(f.M : 𝓞 ℚ)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast f.pos.ne'
  let T := (Ideal.finite_factors hM₀).toFinset
  let S := T.filter fun q : Places => lev N q < lev f.M q
  obtain ⟨x, hx₀, hxLow, hxFix⟩ :=
    lowVectorWithNewLocalLevels P π k f.M N ψ hψ hψ₀ (mem_LowS.2 hLow) hOld S
      (fun q hq => hLocal π hSat q (Finset.mem_filter.1 hq).2)
  have hMon (q : Places) : lev N q ≤ lev f.M q := by
    obtain ⟨d, hd⟩ := hNM
    have hd₀ : 1 ≤ d := by
      by_contra h
      have hd' : d = 0 := by omega
      rw [hd', Nat.mul_zero] at hd
      omega
    rw [hd, rationalLevMul q hN hd₀]
    omega
  have hFixLocal (q : Places) : x.val ∈ Hi.fixd (UpperTheory.V.Sd.locSm ℚ q) (UpperTheory.V.Sd.K1 q (lev N q)) := by
    by_cases hq : q ∈ S
    · simpa only [hq, if_true] using hxFix q
    · have hEq : lev N q = lev f.M q := by
        apply le_antisymm (hMon q)
        by_contra! hlt
        apply hq
        change q ∈ T.filter (fun r : Places => lev N r < lev f.M r)
        refine Finset.mem_filter.2 ⟨?_, hlt⟩
        have hDiv : normV q ∣ f.M := by
          by_contra hAway
          rw [(places q).2.2.2 f.M hM hAway] at hlt
          omega
        change q ∈ (Ideal.finite_factors hM₀).toFinset
        rw [Set.Finite.mem_toFinset]
        change q.asIdeal ∣ Ideal.span {(f.M : 𝓞 ℚ)}
        rw [(places q).2.1, Ideal.dvd_span_singleton, Ideal.mem_span_singleton]
        exact map_dvd (Nat.castRingHom (𝓞 ℚ)) hDiv
      simpa only [hq, if_false, hEq] using hxFix q
  have hN₀ : Ideal.span {(N : 𝓞 ℚ)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast (by omega : N ≠ 0)
  have hDiv (q : Places) : (N : q.adicCompletionIntegers ℚ) ∈
      IsLocalRing.maximalIdeal (q.adicCompletionIntegers ℚ) ^ lev N q := by
    apply GlobalTheory.NewLevelInv.nat_mem_loc
    apply Ideal.dvd_span_singleton.1
    rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
      Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.2 hN₀) q.associates_irreducible]
    exact le_rfl
  have hCusp := π.cusp x.val x.property
  have hFix : ∀ u ∈ K1G N, TR.finRep ℚ 2 u x.val = x.val := fun u hu =>
    GlobalTheory.NewLevelInv.fixed_of_loc _ x.val hCusp.1.level u
      (GlobalTheory.NewLevelInv.mem_KLev_one_of_mem_K1G N hu) (fun q =>
        hFixLocal q _ (GlobalTheory.NewLevelInv.local_mem_principal_congruence q _ (hDiv q) hu))
  obtain ⟨hWt, hHolo, hOne⟩ := mem_LowS.1 hxLow
  have hx₀' : (x.val : TR.Sm ℚ 2) ≠ 0 := fun e => hx₀ (Subtype.ext e)
  obtain ⟨ω, hω, -⟩ := UpperTheory.V.Sd.Wc.centChar_alt P ℚ π
  have hCent : ∀ (z : Ideles ℚ) (g : GA ℚ 2),
      x.val.1 (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) = ((ω.1 z : ℂˣ) : ℂ) * x.val.1 g :=
    fun z g => hω z x.val x.property g
  obtain ⟨χ, hχ⟩ := UpperTheory.V.Br.charOf N hN ω x.val hx₀' hOne hFix hCent
  obtain ⟨g, hg, hLift⟩ := UpperTheory.V.Br.deadel k N hN χ ω hχ x.val hCusp ⟨hWt, hHolo, hOne⟩ hFix hCent
  letI : NeZero N := ⟨by omega⟩
  have hg₀ : g ≠ 0 := by
    rintro rfl
    refine hx₀' (Subtype.ext (funext fun t => ?_))
    obtain ⟨γ, h, u, hu, rfl⟩ := decomp N hN t
    rw [hLift γ h u hu]
    simp [nsl]
  have hHol : UpperTheory.V.Sd.IsHol k (lev N) ω x.val :=
    ⟨hCusp.1, fun q u hu => hFix _ (kLocal _ hN q u hu), hCent, hWt, hHolo⟩
  apply hg₀ (f.new N hNM (Ne.symm hne) g χ hg ?_)
  refine Filter.eventually_cofinite.2 ((Set.finite_le_nat f.M).subset fun p hp => ?_)
  simp only [Set.mem_setOf_eq, _root_.not_imp] at hp
  obtain ⟨hPrime, hFailure⟩ := hp
  by_contra hBig
  have hpM : ¬ p ∣ f.M := fun h => hBig (Nat.le_of_dvd hM h)
  obtain ⟨q, rfl⟩ := normV_surj' hPrime
  obtain ⟨α, β, hSatAt, hCoeff, -⟩ := hSat q hpM
  have hpN : ¬ normV q ∣ N := fun h => hpM (h.trans hNM)
  have hVec : GlobalTheory.LFun.IsSatVecGL q (UpperTheory.V.Sd.locSm ℚ q) x.val {α, β} :=
    (hSatAt.2 x (GlobalTheory.LGrp.mem_fixed.2 fun u hu => Subtype.ext (hFix _ (kLocal _ hN q u (by
      rwa [(places q).2.2.2 _ hN hpN, level_zero_eq_maximal_compact])))) hx₀).map π.V.subtype (fun _ _ => rfl) hx₀'
  obtain ⟨hEig, -⟩ := UpperTheory.V.Br.eigOf k N (by omega) hN χ ω hχ g x.val hLift hHol q α β hpN hVec
  rw [hCoeff] at hEig
  exact hFailure hEig

/-- If every local component of the classical adelization has a fixed
vector of the prescribed level, the level of the newform divides it. -/
theorem newformLevelDvdOfLocalK1
    (P : UpperTheory.V.Af.Hypotheses') (hS : Published.CuspSemisimpleReal)
    {k : ℕ} (hk : 2 ≤ k) (f : Newform k) (N : ℕ) (hN : 1 ≤ N)
    (hLocal : ∀ (π : TR.CuspSub ℚ 2),
      (∀ q : Places, ¬ normV q ∣ f.M → ∃ α β : ℂˣ,
        π.HasSat q {α, β} ∧
        (((normV q : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) * ((α : ℂ) + β) = f.a (normV q) ∧
        ((α * β : ℂˣ) : ℂ) = f.χ (normV q : ZMod f.M)) →
      ∀ (q : Places) (σ : SmIrr (GL (Fin 2) (q.adicCompletion ℚ))),
        π.IsLocComp q σ → HasFixed σ.ρ (UpperTheory.V.Sd.K1 q (lev N q))) : f.M ∣ N := by
  let D := f.M.gcd N
  have hD : 1 ≤ D := Nat.gcd_pos_of_pos_left N f.pos
  have hEq : f.M = D := by
    refine newformLevelEqOfLocalK1OnShrunkPrimes P hS hk f D hD (Nat.gcd_dvd_left _ _) ?_
    intro π hSat q hlt σ hσ
    have hG : lev D q = min (lev f.M q) (lev N q) := rationalLevGcd q f.pos hN
    have hLess : lev N q ≤ lev f.M q := by
      by_contra! he
      rw [hG, min_eq_left he.le] at hlt
      exact (lt_irrefl _ hlt).elim
    rw [hG, min_eq_right hLess]
    exact hLocal π hSat q σ hσ
  rw [hEq]
  exact Nat.gcd_dvd_right _ _

#print axioms newformLevelDvdOfLocalK1

end

end K124
