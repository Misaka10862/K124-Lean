import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.TWDAway

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp GlobalTheory.WeilDeligne UpperTheory.V.Af
open scoped Matrix

open private UpperTheory.V.Af.isOpen_fixMu from
  Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.TWDAway

noncomputable section

private theorem diagonalOfCommutingWithMixedInertia (M : Matrix (Fin 2) (Fin 2) ℂ) {u : ℂ} (hu : u ≠ 1)
    (h : M * Matrix.diagonal ![1, u] = Matrix.diagonal ![1, u] * M) :
    M = Matrix.diagonal (fun i => M i i) := by
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h01 h10
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, mul_one] at h01 h10
  have h01' : M 0 1 = 0 := (mul_eq_zero.mp (show M 0 1 * (u - 1) = 0 by linear_combination h01)).resolve_right
    (sub_ne_zero.mpr hu)
  have h10' : M 1 0 = 0 := (mul_eq_zero.mp (show (u - 1) * M 1 0 = 0 by linear_combination -h10)).resolve_left
    (sub_ne_zero.mpr hu)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h01', h10']

/-- When the actual inertia is a trivial line and a nontrivial global
character, the entire local Weil action preserves the two lines. -/
theorem rankTwoWeilDeligneSplitsOfMixedInertia
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {w : HeightOneSpectrum (𝓞 F)} {A : ValuationSubring Ω} {h : IsPlaceOver A w}
    (b : WDRep h (Fin 2 → ℂ)) (hN : b.N = 0) (η : G F Ω →* ℂˣ)
    (hI : ∀ s : Ine (F := F) A,
      b.ρ (ineIncl h s) = Matrix.toLin' (Matrix.diagonal ![1, (η (s : G F Ω) : ℂ)]))
    (s₀ : Ine (F := F) A) (hs₀ : η (s₀ : G F Ω) ≠ 1) :
    ∃ (μ : Fin 2 → Weil h →* ℂˣ) (hμ : ∀ i, GlobalTheory.WeilDeligne.IsSmooth (μ i)),
      WD.mk b = WD.mk (WDRep.ofChars h μ hμ) ∧
      (∀ s : Ine (F := F) A, μ 0 (ineIncl h s) = 1) ∧
      ∀ s : Ine (F := F) A, μ 1 (ineIncl h s) = η (s : G F Ω) := by
  let T := b.toGL
  have hMat (s : Ine (F := F) A) : (T (ineIncl h s)).val = Matrix.diagonal ![1, (η (s : G F Ω) : ℂ)] := by
    rw [WDRep.coe_toGL, hI, LinearMap.toMatrix'_toLin']
  have hConj (g : Weil h) : T (g * ineIncl h s₀ * g⁻¹) = T (ineIncl h s₀) := by
    let s : Ine (F := F) A := ⟨g.val * s₀.val * g.val⁻¹, conj_mem_Ine (Weil_le_Dec h g.property) s₀.property⟩
    have he : ineIncl h s = g * ineIncl h s₀ * g⁻¹ := Subtype.ext rfl
    have hη : η s.val = η s₀.val := by
      change η (g.val * s₀.val * g.val⁻¹) = η s₀.val
      rw [map_mul, map_mul, map_inv, mul_comm (η g.val) (η s₀.val), mul_assoc, mul_inv_cancel, mul_one]
    apply Units.ext
    rw [← he, hMat, hMat, hη]
  have hDiag (g : Weil h) : (T g).val = Matrix.diagonal (fun i => (T g).val i i) := by
    have hC := congrArg (fun x => x * T g) (hConj g)
    simp only [map_mul T, map_inv T, mul_assoc, inv_mul_cancel, mul_one] at hC
    have hm := congrArg Units.val hC
    rw [Units.val_mul, Units.val_mul, hMat] at hm
    exact diagonalOfCommutingWithMixedInertia _ (fun h => hs₀ (Units.ext h)) hm
  let c (i : Fin 2) : Weil h →* ℂ := {
    toFun g := (T g).val i i
    map_one' := by
      change (T 1).val i i = 1
      rw [map_one, Units.val_one]
      simp
    map_mul' := fun g t => by
      change (T (g * t)).val i i = (T g).val i i * (T t).val i i
      rw [map_mul, Units.val_mul]
      conv_lhs => rw [hDiag g, Matrix.diagonal_mul] }
  let μ := fun i => (c i).toHomUnits
  have hμ (i : Fin 2) : GlobalTheory.WeilDeligne.IsSmooth (μ i) := by
    apply b.smooth.of_le
    intro g hg
    apply Units.ext
    change (T g).val i i = 1
    rw [WDRep.coe_toGL, hg]
    simp
  refine ⟨μ, hμ, (WD.mk_eq_mk).2 ⟨LinearEquiv.refl _ _, ?_, ?_⟩, ?_, ?_⟩
  · intro g x
    change b.ρ g x = (WDRep.ofChars h μ hμ).ρ g x
    rw [← Matrix.toLin'_toMatrix' (b.ρ g), ← WDRep.coe_toGL, hDiag g, WDRep.ofChars_ρ]
    funext i
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, diagEnd_apply, μ, c]
  · intro x
    change b.N x = (WDRep.ofChars h μ hμ).N x
    rw [hN, WDRep.ofChars_N]
  · intro s
    apply Units.ext
    change (T (ineIncl h s)).val 0 0 = 1
    rw [hMat, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
  · intro s
    apply Units.ext
    change (T (ineIncl h s)).val 1 1 = (η (s : G F Ω) : ℂ)
    rw [hMat, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Apply the actual away-prime Weil--Deligne construction to mixed
inertia. This retains the prescribed inertia characters in its output. -/
theorem rankTwoAwayWeilDeligneOfMixedCyclotomicInertia
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {ℓ M : ℕ} [Fact ℓ.Prime]
    (hM : 1 ≤ M) (ι : Qbar ℓ ≃+* ℂ) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ))
    {w : HeightOneSpectrum (𝓞 ℚ)} (hAway : (ℓ : 𝓞 ℚ) ∉ w.asIdeal)
    {A : ValuationSubring Ω} (h : IsPlaceOver A w)
    (η : G ℚ Ω →* (Qbar ℓ)ˣ) (hη : KillsMu M η)
    (hDiag : IsDiagOn W (Ine (F := ℚ) A) ![1, η])
    (s₀ : Ine (F := ℚ) A) (hs₀ : η (s₀ : G ℚ Ω) ≠ 1)
    (x : WD h) (hx : IsWDOf ι W x) :
    ∃ (μ : Fin 2 → Weil h →* ℂˣ) (hμ : ∀ i, GlobalTheory.WeilDeligne.IsSmooth (μ i)),
      x = WD.mk (WDRep.ofChars h μ hμ) ∧
      (∀ s : Ine (F := ℚ) A, μ 0 (ineIncl h s) = 1) ∧
      ∀ s : Ine (F := ℚ) A, μ 1 (ineIncl h s) = (Units.map ι.toRingHom.toMonoidHom) (η (s : G ℚ Ω)) := by
  obtain ⟨g, hg⟩ := hDiag
  let W' : G ℚ Ω →* GL (Fin 2) (Qbar ℓ) := (MulAut.conj g).toMonoidHom.comp W
  have hCg (s : G ℚ Ω) : W' s = g * W s * g⁻¹ := rfl
  have hx' : IsWDOf ι W' x := hx.of_conj hAway g (fun s => by rw [hCg, inv_mul_cancel_right])
  obtain ⟨t, ht, φ, hφ, N, a, hN, ha, rfl⟩ := hx'
  have hSm : IsSmooth (W'.comp (Weil h).subtype) := by
    refine .of_open ((UpperTheory.V.Af.isOpen_fixMu (F := ℚ) (Ω := Ω) hM).preimage continuous_subtype_val)
      (fun ζ _ => rfl) fun s hs => ?_
    apply Units.ext
    change (W' s).val = 1
    rw [hCg, hg s s.property]
    have he := hη s hs
    ext i j
    fin_cases i <;> fin_cases j <;> simp [he, Matrix.diagonal]
  obtain rfl : N = 0 := hN.unique ht ((isMonodromy_zero_iff (h := h)).mpr hSm)
  let δ := (Units.map ι.toRingHom.toMonoidHom).comp η
  have hI (s : Ine (F := ℚ) A) :
      a.ρ (ineIncl h s) = Matrix.toLin' (Matrix.diagonal ![1, (δ (s : G ℚ Ω) : ℂ)]) := by
    rw [IsFrobSS.ρ_ineIncl (ρ := hN.rep hAway ht hφ ι) ha (hN.isSmooth_rep hAway ht _ ι),
      hN.rep_apply, wdMat_zero, coe_ineIncl, hCg, hg s s.property, toEndC_apply,
      Matrix.diagonal_map (map_zero ι)]
    apply congrArg (fun d : Fin 2 → ℂ => Matrix.toLin' (Matrix.diagonal d))
    funext i
    fin_cases i <;> simp [δ]
  have hNZ : a.N = 0 := by rw [ha.1, map_zero]
  exact rankTwoWeilDeligneSplitsOfMixedInertia a hNZ δ hI s₀
    (fun he => hs₀ (Units.ext (ι.injective (by simpa [δ] using congrArg Units.val he))))

#print axioms rankTwoWeilDeligneSplitsOfMixedInertia
#print axioms rankTwoAwayWeilDeligneOfMixedCyclotomicInertia

end

end K124
