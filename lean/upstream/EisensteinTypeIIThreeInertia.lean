import EisensteinTypeIIDeterminantLocal
import FiniteCyclotomicCharacterInertia
import NewformDeterminantNontrivial
import EisensteinTypeIITameInertia

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V.Af
open private vQ from Development.AutomorphicArithmetic.AutomorphicVarieties.CharacterLevelBounds.PlacesQ
open private not_mem_of_not_dvd from
  Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.LevelKO

/-- A nontrivial finite determinant of a level-six representation must
be nontrivial on inertia at three. -/
theorem levelSixDeterminantNontrivialOnThree
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ 6) (e : ℤ)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hLevel : Level ℓ 6 ![e, -e] W)
    (hDet : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (hNontrivial : ∃ s, (W s).val.det ≠ 1)
    (A : ValuationSubring Ω) (hA : A.valuation (3 : Ω) < 1) :
    ∃ s ∈ Ine (F := ℚ) A, (W s).val.det ≠ 1 := by
  by_contra hNot
  have hAtThree (s : G ℚ Ω) (hs : s ∈ Ine (F := ℚ) A) : (W s).val.det = 1 := by
    by_contra hne
    exact hNot ⟨s, hs, hne⟩
  let det : G ℚ Ω →* (Qbar ℓ)ˣ := Matrix.GeneralLinearGroup.det.comp W
  have hI (p : ℕ) (hp : p.Prime) : ∃ B : ValuationSubring Ω, B.valuation (p : Ω) < 1 ∧
      ∀ s ∈ Ine (F := ℚ) B, det s = 1 := by
    rcases eq_or_ne p 3 with rfl | hp3
    · exact ⟨A, by simpa only [Nat.cast_ofNat] using hA, fun s hs => Units.ext (hAtThree s hs)⟩
    · let : Fact p.Prime := ⟨hp⟩
      let w := vQ p
      have hw : (p : 𝓞 ℚ) ∈ w.asIdeal := by
        change (p : 𝓞 ℚ) ∈ Ideal.span {(p : 𝓞 ℚ)}
        exact Ideal.mem_span_singleton_self _
      have hpd : ¬ p ∣ 3 := by
        intro hd
        exact (Nat.dvd_prime Nat.prime_three).mp hd |>.elim hp.ne_one hp3
      have hAway := not_mem_of_not_dvd hw hpd
      obtain ⟨B, hv, hB⟩ := levelSixDeterminantUnramifiedOutsideThree hℓ e W hLevel w hAway
      refine ⟨B, ?_, fun s hs => Units.ext (hB s hs)⟩
      simpa using (hv (p : 𝓞 ℚ)).2 hw
  obtain ⟨M, χ, hM, hKill, hχ⟩ := hDet
  have hDetEq : det = χ := by
    apply MonoidHom.ext
    intro s
    have h := DFunLike.congr_fun hχ s
    change det s = (cycBar ℚ Ω ℓ s) ^ (0 : ℤ) * χ s at h
    simpa only [zpow_zero, one_mul] using h
  have hKill' : KillsMu M det := by rw [hDetEq]; exact hKill
  have hTriv := cyclotomicCharacterTrivialOfAllFiniteInertia det (by omega : M ≠ 0) hKill' hI
  obtain ⟨s, hs⟩ := hNontrivial
  exact hs (congrArg Units.val (hTriv s))

theorem weight125TypeIIDeterminantNontrivialOnThree
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ 6)
    (ι : Qbar ℓ ≃+* ℂ) (f : Newform 125)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hIrr : IsIrr W) (hLevel : Level ℓ 6 ![(62 : ℤ), -62] W)
    (hDet : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))))
    (A : ValuationSubring Ω) (hA : A.valuation (3 : Ω) < 1) :
    ∃ s ∈ Ine (F := ℚ) A, (W s).val.det ≠ 1 := by
  obtain ⟨s, hs⟩ := weight125NewformDeterminantMinusOne ι f W hLevel.cont hIrr hDet hAtt
  have hs' : (W s).val.det ≠ 1 := by rw [hs]; norm_num
  exact levelSixDeterminantNontrivialOnThree hℓ 62 W hLevel hDet ⟨s, hs'⟩ A hA

/-- At a rational place above three, exactly one of the two characters
in the actual Type II inertia diagonalization is nontrivial. -/
theorem weight125TypeIIInertiaAtThreeCharacters
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ 6)
    (ι : Qbar ℓ ≃+* ℂ) (f : Newform 125)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hIrr : IsIrr W) (hLevel : Level ℓ 6 ![(62 : ℤ), -62] W)
    (hDet : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(62 : ℤ)))))
    (w : HeightOneSpectrum (𝓞 ℚ)) (hw : (3 : 𝓞 ℚ) ∈ w.asIdeal) (hAway : (ℓ : 𝓞 ℚ) ∉ w.asIdeal) :
    ∃ (A : ValuationSubring Ω) (χ : Fin 2 → G ℚ Ω →* (Qbar ℓ)ˣ),
      IsPlaceOver A w ∧ (∀ i, KillsMu 6 (χ i)) ∧ IsDiagOn W (Ine (F := ℚ) A) χ ∧
      ∃ s ∈ Ine (F := ℚ) A, ((∀ t, χ 0 t = 1) ∧ (χ 1 s : Qbar ℓ) = -1) ∨
        ((∀ t, χ 1 t = 1) ∧ (χ 0 s : Qbar ℓ) = -1) := by
  obtain ⟨A, hA, χ, hχ, hDiag⟩ := hLevel.away w hAway
  have hVal (p : ℕ) (hp : (p : 𝓞 ℚ) ∈ w.asIdeal) : A.valuation (p : Ω) < 1 := by
    simpa using (hA (p : 𝓞 ℚ)).2 hp
  have hA3 : A.valuation (3 : Ω) < 1 := hVal 3 hw
  obtain ⟨s, hs, hDs⟩ := weight125TypeIIDeterminantNontrivialOnThree hℓ ι f W hIrr hLevel hDet hAtt A hA3
  have hEq : (W s).val.det = (χ 0 s : Qbar ℓ) * (χ 1 s : Qbar ℓ) := by
    obtain ⟨g, hg⟩ := hDiag
    rw [← Matrix.det_units_conj g (W s).val]
    change (g * W s * g⁻¹).val.det = _
    rw [hg s hs, Matrix.det_diagonal, Fin.prod_univ_two]
  have hAction : ¬ ∀ z : Ω, z ^ 6 = 1 → s z = z := by
    intro h
    apply hDs
    rw [hEq, hχ 0 s h, hχ 1 s h, Units.val_one, mul_one]
  have hTriv (i : Fin 2) (hi : (χ i s : Qbar ℓ) = 1) : ∀ t, χ i t = 1 :=
    levelSixCharacterTrivialOfValueOne (χ i) (hχ i) s hAction (Units.ext hi)
  refine ⟨A, χ, hA, hχ, hDiag, s, hs, ?_⟩
  rcases levelSixCharacterValue (χ 0) (hχ 0) s with h0 | h0 <;>
    rcases levelSixCharacterValue (χ 1) (hχ 1) s with h1 | h1
  · exact False.elim (hDs (by rw [hEq, h0, h1, mul_one]))
  · exact Or.inl ⟨hTriv 0 h0, h1⟩
  · exact Or.inr ⟨hTriv 1 h1, h0⟩
  · exact False.elim (hDs (by rw [hEq, h0, h1]; ring))

#print axioms levelSixDeterminantNontrivialOnThree
#print axioms weight125TypeIIDeterminantNontrivialOnThree
#print axioms weight125TypeIIInertiaAtThreeCharacters

end K124
