import NewformLevelOfLocalK1
import NewformAttachmentAtProbe
import Development.AutomorphicArithmetic.AutomorphicVarieties.SmallClassNumbers.CorGKOf
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.KatoQuadraticCharacters.NewformTwistNorms.MultisetEqOfProdEq

namespace K124

open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.GalOfCusp GlobalTheory.HeckeGal
  UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Nf Polynomial Matrix

open private GlobalTheory.NewLevel.algSat_prod GlobalTheory.NewLevel.multiset_eq_of_prod_eq
  GlobalTheory.NewLevel.ev_not_dvd_norm from
  Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.KatoQuadraticCharacters.NewformTwistNorms.MultisetEqOfProdEq
open private regularFromNewformInfChar from NewformAttachmentAtProbe

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private theorem normTwistIsoOfMatchingNewform
    (hS : Published.StrongMultOneReal) {k : ℕ} (hk : 2 ≤ k) (f : Newform k) (j : ℤ)
    (π π₀ : TR.CuspSub ℚ 2)
    (hπ : ∀ (w : HeightOneSpectrum (𝓞 ℚ)), ¬ normV w ∣ f.M → ∃ B, π.HasSat w B ∧
      ((algSat 2 (normV w) B).map fun b => X - C ((normV w : ℂ) ^ j * b)).prod = f.heckePoly (normV w))
    (hπ₀ : ∀ (q : HeightOneSpectrum (𝓞 ℚ)), ¬ normV q ∣ f.M → ∃ α β : ℂˣ,
      π₀.HasSat q {α, β} ∧ (((normV q : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) * ((α : ℂ) + β) = f.a (normV q) ∧
        ((α * β : ℂˣ) : ℂ) = f.χ (normV q : ZMod f.M)) :
    π.Iso (π₀.twist (GlobalTheory.HeckeGal.Model.absPow ℚ (1 - (k : ℝ) / 2 + j))) := by
  have hk1 : 1 ≤ k := by omega
  set s : ℝ := 1 - (k : ℝ) / 2 + j with hs
  let χ := GlobalTheory.HeckeGal.Model.absPow ℚ s
  have hE := GlobalTheory.HeckeGal.Model.absPow_isAbsPow ℚ s
  refine hS ℚ 2 one_le_two π _ ?_
  filter_upwards [GlobalTheory.NewLevel.ev_not_dvd_norm f.pos.ne'] with q hd
  obtain ⟨B, hB, hpoly⟩ := hπ q hd
  obtain ⟨α, β, hv, hsum, hprod⟩ := hπ₀ q hd
  have htw := hv.twist (χ := χ) (hE.1 q)
  refine ⟨B, hB, ?_⟩
  have hq : Ideal.absNorm q.asIdeal = normV q := (places q).2.2.1
  have hq0 : (0 : ℝ) < normV q := by exact_mod_cast (places q).1.pos
  have hval : ((χ.val q : ℂˣ) : ℂ) = (((normV q : ℝ) ^ (-s) : ℝ) : ℂ) := by
    rw [hE.2.1 q, hq, Complex.ofReal_cpow hq0.le]
    simp
  set r : ℂ := (((normV q : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) with hr
  have hScale (a : ℂˣ) : ((normV q : ℂ) ^ j * (((normV q : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ)) *
      ((a * χ.val q : ℂˣ) : ℂ) = r * a := by
    have h : ((normV q : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) =
        (normV q : ℝ) ^ j * ((normV q : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / 2) * (normV q : ℝ) ^ (-s)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
      congr 1
      rw [hs]
      push_cast
      ring
    rw [hr, h, Units.val_mul, hval]
    push_cast
    ring
  have hSquare : r * r = (normV q : ℂ) ^ (k - 1) := by
    rw [hr, ← Complex.ofReal_mul, ← Real.rpow_add hq0, add_halves, ← Nat.cast_pred hk1, Real.rpow_natCast]
    push_cast
    rfl
  have hc : ((normV q : ℂ) ^ j * (((normV q : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (by exact_mod_cast hq0.ne'))
      (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hq0 _).ne')
  rw [GlobalTheory.NewLevel.algSat_prod] at hpoly
  have hBeq : B = Multiset.map (fun x => x * χ.val q) {α, β} := by
    refine GlobalTheory.NewLevel.multiset_eq_of_prod_eq hc ?_
    rw [hpoly, Newform.heckePoly]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, hScale]
    rw [← hsum, ← hprod, ← hSquare]
    simp only [Units.val_mul, Polynomial.C_mul, Polynomial.C_add]
    ring
  rw [hBeq]
  exact htw

private theorem unramifiedNormTwistTrivialOnK1
    (w : HeightOneSpectrum (𝓞 ℚ)) (c : ℕ) (s : ℝ)
    (u : GL (Fin 2) (w.adicCompletion ℚ)) (hu : u ∈ UpperTheory.V.Sd.K1 w c) :
    GlobalTheory.CuspRep.CuspSub.locDet 2 (GlobalTheory.HeckeGal.Model.absPow ℚ s) w u = 1 := by
  let χ := GlobalTheory.HeckeGal.Model.absPow ℚ s
  have hχ := (GlobalTheory.HeckeGal.Model.absPow_isAbsPow ℚ s).1 w
  change χ.loc w (GeneralLinearGroup.det u) = 1
  apply hχ
  obtain ⟨g, -, rfl⟩ := hu
  change Valued.v ((GeneralLinearGroup.det (GeneralLinearGroup.map _ g) : (w.adicCompletion ℚ)ˣ) : w.adicCompletion ℚ) = 1
  rw [GlobalTheory.CuspRep.det_map]
  exact (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).1 (Units.isUnit (GeneralLinearGroup.det g))

/-- Compare the actual algebraically normalized attachment with the
classical adelization before applying the local fixed-vector criterion. -/
theorem newformLevelDvdOfUntwistedLocalFixed
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : Qbar ℓ ≃+* ℂ) (e : ℕ) (he : 1 ≤ e)
    (f : Newform (2 * e + 1)) (W : Formalism.ConjugateSelfDual.G ℚ Ω →* GL (Fin 2) (Qbar ℓ))
    (hSS : IsSSRep W)
    (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(e : ℤ))))) (N : ℕ) (hN : 1 ≤ N)
    (hLocal : ∀ (π : TR.CuspSub ℚ 2), π.IsRegAlg → AttR ι W π →
      ∀ (w : HeightOneSpectrum (𝓞 ℚ)) (σ : SmIrr (GL (Fin 2) (w.adicCompletion ℚ))),
        π.IsLocComp w σ → HasFixed σ.ρ (UpperTheory.V.Sd.K1 w (lev N w))) : f.M ∣ N := by
  let H : HypothesesH' := UpperTheory.V.HV.DescentVanishingReductions.published_hypotheses_from_patching_alt
    UpperTheory.V.SmallClassNumbers.litN UpperTheory.V.Z.Tf.SR.descWeak
  let P := H.toClassicalTheorems
  obtain ⟨π, hπ, hInf, hSat⟩ := newformUntwistedAttachment P.newform ι e he f W hSS hAtt
    ((UpperTheory.V.Af.Rn.evPl.2 f.M f.pos).and (eventually_not_mem ℚ ℓ))
  have hReg := regularFromNewformInfChar π e he hInf
  let s : ℝ := 1 - ((2 * e + 1 : ℕ) : ℝ) / 2 + (e : ℤ)
  let χ := GlobalTheory.HeckeGal.Model.absPow ℚ s
  apply newformLevelDvdOfLocalK1 P H.ssR (by omega) f N hN
  intro π₀ hπ₀ w σ hσ
  have hSat' : ∀ q, ¬ normV q ∣ f.M → ∃ B, π.HasSat q B ∧
      ((algSat 2 (normV q) B).map fun b => X - C ((normV q : ℂ) ^ (e : ℤ) * b)).prod = f.heckePoly (normV q) := by
    simpa only [zpow_natCast] using hSat
  have hIso : π.Iso (π₀.twist χ) := normTwistIsoOfMatchingNewform P.smoR (by omega) f e π π₀ hSat' hπ₀
  have hσTw := hσ.twist χ
  have hσπ := hσTw.congr hIso.symm ⟨.refl _⟩
  obtain ⟨v, hv, hFix⟩ := hLocal π hReg hπ w _ hσπ
  refine ⟨v, hv, fun u hu => ?_⟩
  have h := hFix u hu
  change ((GlobalTheory.CuspRep.CuspSub.locDet 2 χ w u : ℂˣ) : ℂ) • σ.ρ u v = v at h
  rw [unramifiedNormTwistTrivialOnK1 w (lev N w) s u hu, Units.val_one, one_smul] at h
  exact h

#print axioms newformLevelDvdOfUntwistedLocalFixed

end K124
