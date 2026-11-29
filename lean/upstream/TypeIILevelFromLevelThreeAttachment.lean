import NewformDeterminantNontrivial

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V.Af Filter
open private semisimpleOfIrreducible from TypeIIActualFrobenius

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

private theorem attachedFormsAgreeAtLargePrime
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ) (f g : Newform 125)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hCont : Continuous W) (hIrr : IsIrr W)
    (hDet : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (hf : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))))
    (hg : g.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))))
    (q : ℕ) (hp : q.Prime) (hℓ : ℓ < q) (hfM : f.M < q) (hgM : g.M < q) :
    f.a q = g.a q ∧ f.χ (q : ZMod f.M) = g.χ (q : ZMod g.M) := by
  let : Fact q.Prime := ⟨hp⟩
  obtain ⟨A, hA⟩ := (UpperTheory.V.Chr.placesQ Ω).1 q hp
  obtain ⟨v, τ, hn, hAway, hAv, hτ⟩ := rationalFrobeniusAtValuation Ω hℓ.ne' A hA
  have hNorm : normV v ≠ 0 := by rw [hn]; exact hp.ne_zero
  have hτ' : IsFrob A (normV v) τ := by rwa [hn]
  have hfGood : ¬ normV v ∣ f.M := by
    rw [hn]
    exact fun h => (not_le_of_gt hfM) (Nat.le_of_dvd f.pos h)
  have hgGood : ¬ normV v ∣ g.M := by
    rw [hn]
    exact fun h => (not_le_of_gt hgM) (Nat.le_of_dvd g.pos h)
  have ⟨_, hTf, hDf⟩ := newformHeckeAtProbeTrace (e := 62) ι (by decide) f W hCont
    (semisimpleOfIrreducible W hIrr) hDet hf v hfGood hAway hNorm A hAv τ hτ'
  have ⟨_, hTg, hDg⟩ := newformHeckeAtProbeTrace (e := 62) ι (by decide) g W hCont
    (semisimpleOfIrreducible W hIrr) hDet hg v hgGood hAway hNorm A hAv τ hτ'
  rw [hn] at hTf hTg hDf hDg
  exact ⟨ι.symm.injective (hTf.symm.trans hTg), ι.symm.injective (hDf.symm.trans hDg)⟩

private theorem levelThreeDvdOfSameDeterminant
    (f g : Newform 125) (hg : g.M = 3) (B : ℕ)
    (hAgree : ∀ q > B, q.Prime → f.χ (q : ZMod f.M) = g.χ (q : ZMod g.M)) : 3 ∣ f.M := by
  by_contra h
  have hc : f.M.Coprime g.M := by
    rw [hg]
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h).symm
  let : NeZero (f.M * g.M) := ⟨Nat.mul_ne_zero f.pos.ne' g.pos.ne'⟩
  let e := ZMod.chineseRemainder hc
  let u : (ZMod f.M × ZMod g.M)ˣ :=
    ⟨(1, -1), (1, -1), by ext <;> simp, by ext <;> simp⟩
  let a := Units.mapEquiv e.symm.toMulEquiv u
  obtain ⟨q, hqB, hq, hqResidue⟩ := Nat.forall_exists_prime_gt_and_eq_mod a.isUnit B
  have hp := congrArg e hqResidue
  rw [map_natCast] at hp
  change ((q : ZMod f.M), (q : ZMod g.M)) = e (e.symm (1, -1)) at hp
  rw [e.apply_symm_apply] at hp
  have he := hAgree q hqB hq
  rw [(Prod.mk.inj hp).1, (Prod.mk.inj hp).2, map_one,
    show g.χ (-1) = -1 from oddNewformNebentypus g (by decide)] at he
  exact (by norm_num : (1 : ℂ) ≠ -1) he

/-- An actual level-three attachment of the same representation forces
the original attached newform to have level three. -/
theorem typeIILevelThreeOfAlternateAttachment
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ) (f g : Newform 125) (h3 : g.M = 3)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hCont : Continuous W) (hIrr : IsIrr W)
    (hDet : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (hf : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))))
    (hg : g.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(62 : ℤ))))) : f.M = 3 := by
  let B := max ℓ (max f.M g.M)
  have hAgree (q : ℕ) (hgt : B < q) (hq : q.Prime) :=
    attachedFormsAgreeAtLargePrime ι f g W hCont hIrr hDet hf hg q hq
      ((le_max_left _ _).trans_lt hgt)
      ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hgt))
      ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hgt))
  have hDvd : 3 ∣ f.M := levelThreeDvdOfSameDeterminant f g h3 B fun q hq hp => (hAgree q hq hp).2
  by_contra hne
  have hOld : ∀ᶠ p : ℕ in cofinite, p.Prime → IsEigAt 125 g.χ g.f p (f.a p) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop B] with p hp hPrime
    have hgt : g.M < p := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hp)
    have hn : ¬ p ∣ g.M := fun h => (not_le_of_gt hgt) (Nat.le_of_dvd g.pos h)
    rw [(hAgree p hp hPrime).1]
    exact g.eig p hPrime hn
  have hz : g.f = 0 := f.new g.M (h3.symm ▸ hDvd) (by rw [h3]; exact Ne.symm hne) g.f g.χ g.char hOld
  have hOne := g.one
  rw [hz] at hOne
  simp [coef, UpperHalfPlane.qExpansion_zero] at hOne

#print axioms typeIILevelThreeOfAlternateAttachment

end K124
