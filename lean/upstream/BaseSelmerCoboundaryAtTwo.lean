import ResidualAtTwo62
import Development.AbelianVarietyTheory.PublishedTheorems.GaloisCohomology₂.ExistsCoprimePowOfMemIneKer

namespace K124

noncomputable section

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.GaloisCohomology
  ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
  UpperTheory.V.SmallClassNumbers

open private rationalTwoPlace rationalTwoPlace_norm rationalTwoPlace_below from ResidualAtTwo62

set_option maxRecDepth 12000
set_option maxHeartbeats 750000

private def weight62IntegralScalar (Ω : Type) [Field Ω] [CharZero Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (g : G ℚ Ω) : ℤ_[ℓ] :=
  ((cycZ ℚ Ω ℓ g ^ (-(62 : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])

private theorem integralScalarContinuous (Ω : Type) [Field Ω] [CharZero Ω]
    [IsAlgClosure ℚ Ω] (ℓ : ℕ) [Fact ℓ.Prime] : Continuous (weight62IntegralScalar Ω ℓ) := by
  exact Units.continuous_val.comp ((continuous_zpow _).comp (continuous_cycZ ℚ Ω ℓ))

private theorem continuousBaseSelmerWeight62Action (Ω : Type) [Field Ω] [CharZero Ω]
    [IsAlgClosure ℚ Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    (c : Coef ℓ) (hc : c.O = ⊥) (m : QO ℓ c.O) :
    Continuous fun g : G ℚ Ω => chi Ω ℓ c 62 g • m := by
  obtain ⟨e⟩ := padicQuotientEquivBaseSelmerCoefficients c hc
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e.symm m)
  have hm : e (Submodule.Quotient.mk x) = m := by rw [hx, e.apply_symm_apply]
  let y (g : G ℚ Ω) : ℚ_[ℓ] := algebraMap ℤ_[ℓ] ℚ_[ℓ] (weight62IntegralScalar Ω ℓ g) * x
  have hy : Continuous y := (continuous_subtype_val.comp (integralScalarContinuous Ω ℓ)).mul continuous_const
  have hyAct (g : G ℚ Ω) : chi Ω ℓ c 62 g • m = e (Submodule.Quotient.mk (y g)) := by
    rw [← hm]
    change (algebraMap ℤ_[ℓ] c.O (weight62IntegralScalar Ω ℓ g)) •
      e (Submodule.Quotient.mk x) = e (Submodule.Quotient.mk (y g))
    rw [IsScalarTower.algebraMap_smul, ← map_smul, ← Submodule.Quotient.mk_smul, Algebra.smul_def]
  apply continuous_iff_continuousAt.mpr
  intro g₀
  refine (Filter.tendsto_congr' (f₁ := fun _ : G ℚ Ω => chi Ω ℓ c 62 g₀ • m) ?_).mp continuousAt_const
  have hOpen : IsOpen {g : G ℚ Ω | ‖y g - y g₀‖ < 1} :=
    isOpen_lt ((hy.sub continuous_const).norm) continuous_const
  have hMem : g₀ ∈ {g : G ℚ Ω | ‖y g - y g₀‖ < 1} := by simp
  refine Filter.mem_of_superset (hOpen.mem_nhds hMem) fun g hg => ?_
  change chi Ω ℓ c 62 g₀ • m = chi Ω ℓ c 62 g • m
  rw [hyAct g₀, hyAct g]
  apply congrArg e
  let S := (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).range
  have hr : y g - y g₀ ∈ S :=
    ⟨⟨y g - y g₀, le_of_lt hg⟩, rfl⟩
  have hZero : S.mkQ (y g - y g₀) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hr
  change S.mkQ (y g₀) = S.mkQ (y g)
  exact (sub_eq_zero.mp ((map_sub S.mkQ _ _).symm.trans hZero)).symm

/-- An inertia-trivial cocycle with base Selmer coefficients is locally a
coboundary at two for every odd coefficient prime. -/
theorem baseSelmerCoboundaryAtTwo62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hOdd : ℓ ≠ 2) (c : Coef ℓ) (hc : c.O = ⊥)
    (z : G ℚ Ω → QO ℓ c.O) (hzCont : Continuous z)
    (hz : ∀ g h, z (g * h) = z g + chi Ω ℓ c 62 g • z h)
    (A : ValuationSubring Ω) (hA : A.valuation (2 : Ω) < 1)
    (hI : ∀ g ∈ Ine (F := ℚ) A, z g = 0) :
    ∃ m, ∀ g ∈ Dec (F := ℚ) A, z g = chi Ω ℓ c 62 g • m - m := by
  have hPlace := rationalTwoPlace_below hA
  have hAway : (ℓ : 𝓞 ℚ) ∉ rationalTwoPlace.asIdeal := by
    change (ℓ : 𝓞 ℚ) ∉ Ideal.span {((2 : ℕ) : 𝓞 ℚ)}
    rw [Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv, map_natCast, map_natCast]
    intro h
    have hd : 2 ∣ ℓ := by exact_mod_cast h
    rcases (Nat.dvd_prime (Fact.out : ℓ.Prime)).mp hd with h | h <;> omega
  have hAway' : ¬ A.valuation (ℓ : Ω) < 1 := fun h =>
    hAway ((hPlace (ℓ : 𝓞 ℚ)).mp (by simpa only [map_natCast] using h))
  obtain ⟨τ, hτ⟩ := exists_isFrob hPlace
  have hCyc := cycZ_of_isFrob hAway hPlace hτ
  rw [rationalTwoPlace_norm] at hCyc
  let u := weight62IntegralScalar Ω ℓ
  have hNontrivial : u τ ≠ 1 := by
    intro he
    have hPow : (cycZ ℚ Ω ℓ τ) ^ (-(62 : ℤ)) = 1 := Units.ext he
    rw [zpow_neg, show (62 : ℤ) = (62 : ℕ) from rfl, zpow_natCast, inv_eq_one] at hPow
    have hn := congrArg (fun a : ℤ_[ℓ]ˣ => a.val) hPow
    rw [Units.val_pow_eq_pow_val, hCyc, Units.val_one] at hn
    exact (by decide : (2 : ℕ) ^ 62 ≠ 1) (by exact_mod_cast hn)
  obtain ⟨m, hm⟩ := scalarActionDifferenceSurjective c hc (u τ) hNontrivial (z τ)
  let D := Dec (F := ℚ) A
  let I := (Ine (F := ℚ) A).subgroupOf D
  let t : D := ⟨τ, hτ.1⟩
  let w (g : D) := z g.val - (chi Ω ℓ c 62 g.val • m - m)
  have hχ (g h : G ℚ Ω) : chi Ω ℓ c 62 (g * h) = chi Ω ℓ c 62 g * chi Ω ℓ c 62 h := by
    change algebraMap ℤ_[ℓ] c.O (u (g * h)) =
      algebraMap ℤ_[ℓ] c.O (u g) * algebraMap ℤ_[ℓ] c.O (u h)
    rw [← map_mul]
    congr 1
    simp only [u, weight62IntegralScalar, map_mul, mul_zpow, Units.val_mul]
  have hw (g h : D) : w (g * h) = w g + chi Ω ℓ c 62 g.val • w h := by
    dsimp only [w]
    rw [Subgroup.coe_mul, hz, hχ, mul_smul, smul_sub, smul_sub]
    abel
  have hOne : w 1 = 0 := by
    have h := hw 1 1
    have hUnit : chi Ω ℓ c 62 (1 : D).val = 1 := by
      change algebraMap ℤ_[ℓ] c.O (u 1) = 1
      simp [u, weight62IntegralScalar]
    rw [one_mul, hUnit, one_smul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let H : Subgroup D :=
    { carrier := {g | w g = 0}
      one_mem' := hOne
      mul_mem' := by
        intro g h hg hh
        change w g = 0 at hg
        change w h = 0 at hh
        change w (g * h) = 0
        rw [hw, hg, hh, smul_zero, add_zero]
      inv_mem' := by
        intro g hg
        change w g = 0 at hg
        change w g⁻¹ = 0
        simpa only [inv_mul_cancel, hOne, hg, smul_zero, add_zero] using (hw g⁻¹ g).symm }
  have hH : IsClosed (H : Set D) :=
    isClosed_eq ((hzCont.comp continuous_subtype_val).sub
      (((continuousBaseSelmerWeight62Action Ω ℓ c hc m).comp continuous_subtype_val).sub continuous_const))
      continuous_const
  have hSub : Subgroup.zpowers t ⊔ I ≤ H := by
    apply sup_le
    · exact (Subgroup.zpowers_le).mpr (sub_eq_zero.mpr hm.symm)
    · intro g hg
      have hgI : g.val ∈ Ine (F := ℚ) A := hg
      have hgC : cycZ ℚ Ω ℓ g.val = 1 := MonoidHom.mem_ker.mp ((places ℚ Ω ℓ A).2.2.2 hAway' hgI)
      change z g.val - ((algebraMap ℤ_[ℓ] c.O (u g.val)) • m - m) = 0
      rw [hI g.val hgI]
      simp [u, weight62IntegralScalar, hgC]
  have hClosure := GlobalTheory.TameQuot.closure_frob_sup_Ine ℚ Ω A rationalTwoPlace hPlace t hτ
  have hAll (g : D) : g ∈ closure ((Subgroup.zpowers t ⊔ I : Subgroup D) : Set D) := by
    change g ∈ (Subgroup.zpowers t ⊔ I).topologicalClosure
    rw [hClosure]
    exact Subgroup.mem_top g
  refine ⟨m, fun g hg => ?_⟩
  have hIncl : ((Subgroup.zpowers t ⊔ I : Subgroup D) : Set D) ⊆ (H : Set D) := hSub
  have hZero := closure_minimal hIncl hH (hAll ⟨g, hg⟩)
  change w ⟨g, hg⟩ = 0 at hZero
  exact sub_eq_zero.mp hZero

#print axioms baseSelmerCoboundaryAtTwo62

end

end K124
