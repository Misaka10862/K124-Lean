import FrobeniusCyclotomicUntwistCore
import RankTwoAlternating
import Development.AutomorphicArithmetic.AutomorphicVarieties.PublishedTheorems.GelfandKazhdanReal
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.IsoOfFrob

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Neutral.B1 Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
  GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published Polynomial

/-- Using NewformRep with the exponent e matches the untwisted rank-two representation
to the corresponding cuspidal representation on the same cofinite set of primes. -/
theorem newformUntwistedAttachment
    (newform : NewformRep)
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ) (e : ℕ) (he : 1 ≤ e)
    (f : Newform (2 * e + 1)) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ))
    (hSS : IsSSRep W)
    (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(e : ℤ)))))
    (hPlaces : ∀ᶠ w : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite,
      ¬ normV w ∣ f.M ∧ (ℓ : 𝓞 ℚ) ∉ w.asIdeal) :
    ∃ π : TR.CuspSub ℚ 2, AttR ι W π ∧
      (∀ v, π.HasInfChar v {1 / 2 + (e : ℂ), 3 / 2 - (↑(2 * e + 1) : ℂ) + (e : ℂ)}) ∧
      ∀ w : HeightOneSpectrum (𝓞 ℚ), ¬ normV w ∣ f.M → ∃ B, π.HasSat w B ∧
        ((algSat 2 (normV w) B).map fun b => X - C ((normV w : ℂ) ^ e * b)).prod =
          f.heckePoly (normV w) := by
  obtain ⟨π, hInf, hSat⟩ := newform (2 * e + 1) (by omega) f (e : ℤ)
  have hgood w (hw : ¬ normV w ∣ f.M) :
      ∃ B, π.HasSat w B ∧
        ((algSat 2 (normV w) B).map fun b => X - C ((normV w : ℂ) ^ e * b)).prod =
          f.heckePoly (normV w) := by
    simpa only [zpow_natCast] using hSat w hw
  refine ⟨π, ⟨hSS, ?_⟩, ?_, hgood⟩
  · filter_upwards [hAtt.2, hPlaces] with w hW ⟨hw, hl⟩
    obtain ⟨B, hB, hpoly⟩ := hgood w hw
    refine ⟨B, hB, frobEigOfNegativeCyclotomicTwist ι e W w hl (algSat 2 (normV w) B) ?_⟩
    intro A hA
    refine ⟨(hW A hA).1, fun σ hσ => ?_⟩
    rw [(hW A hA).2 σ hσ, ← hpoly, Multiset.map_map]
    rfl
  · simpa only [Int.cast_natCast] using hInf

private theorem regularFromNewformInfChar (π : TR.CuspSub ℚ 2) (e : ℕ) (he : 1 ≤ e)
    (hinf : ∀ v, π.HasInfChar v {1 / 2 + (e : ℂ), 3 / 2 - (↑(2 * e + 1) : ℂ) + (e : ℂ)}) :
    π.IsRegAlg := by
  unfold TR.CuspSub.IsRegAlg
  intro v
  have hez : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hRewrite : (3 / 2 : ℂ) - ↑(2 * e + 1 : ℕ) + (e : ℂ) = -(e : ℂ) + 1 / 2 := by
    push_cast
    ring
  have hInf' := hinf v
  rw [hRewrite] at hInf'
  have hne : (1 / 2 : ℂ) + e ≠ -(e : ℂ) + 1 / 2 := by
    intro hz
    apply hez
    linear_combination (1 / 2 : ℂ) * hz
  refine ⟨{1 / 2 + (e : ℂ), -(e : ℂ) + 1 / 2}, hInf', ?_, ?_⟩
  · change ((1 / 2 + (e : ℂ)) ::ₘ {-(e : ℂ) + 1 / 2}).Nodup
    rw [Multiset.nodup_cons, Multiset.mem_singleton]
    exact ⟨hne, Multiset.nodup_singleton _⟩
  · intro z hz
    change z ∈ ((1 / 2 + (e : ℂ)) ::ₘ {-(e : ℂ) + 1 / 2}) at hz
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · refine ⟨(e : ℤ), ?_⟩
      push_cast
      ring
    · refine ⟨-(e : ℤ), ?_⟩
      push_cast
      ring

/-- The all-good-prime comparison follows from LevelQ applied to the cofinite
attachment, using regularity of its infinity weights and the alternating
pairing in rank two. -/
theorem newformUntwistedFrobAtGoodPlace
    (newform : NewformRep) (localGlobal : LevelQ)
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (ι : Qbar ℓ ≃+* ℂ)
    (e M : ℕ) (he : 1 ≤ e) (hM : 1 ≤ M)
    (f : Newform (2 * e + 1)) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ))
    (hSS : IsSSRep W) (hIrr : IsIrr W)
    (hLevel : Level ℓ M ![(e : ℤ), -(e : ℤ)] W)
    (hDet : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(e : ℤ)))))
    (hPlaces : ∀ᶠ w : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite,
      ¬ normV w ∣ f.M ∧ (ℓ : 𝓞 ℚ) ∉ w.asIdeal)
    (w : HeightOneSpectrum (𝓞 ℚ)) (hGood : ¬ normV w ∣ f.M)
    (hAway : (ℓ : 𝓞 ℚ) ∉ w.asIdeal) :
    ∃ B : Multiset ℂ, FrobEig ι W w B ∧
      (B.map fun b => X - C ((normV w : ℂ) ^ e * b)).prod = f.heckePoly (normV w) := by
  obtain ⟨π, hW, hInf, hSat⟩ :=
    newformUntwistedAttachment newform ι e he f W hSS hAtt hPlaces
  have hm : StrictAnti (![↑e, -(e : ℤ)] : Fin 2 → ℤ) := by
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    fin_cases i
    simp
    omega
  obtain ⟨J, hJ⟩ := rankTwoAlternatingUnit (Qbar ℓ)
  have hDual : ∃ θ, IsCycWt ℓ 0 θ ∧ DualTw W θ :=
    ⟨Matrix.GeneralLinearGroup.det.comp W, hDet, J, fun s => hJ (W s).val⟩
  have hcompare := localGlobal 2 (by decide) ![↑e, -(e : ℤ)] 0 hm M hM ℓ hℓ2 Ω ι
    W π hIrr hLevel hDual (regularFromNewformInfChar π e he hInf) hW
  obtain ⟨B, hB, eq⟩ := hSat w hGood
  exact ⟨algSat 2 (normV w) B, hcompare.2 w hAway B hB, eq⟩

#print axioms newformUntwistedAttachment
#print axioms newformUntwistedFrobAtGoodPlace

end K124
