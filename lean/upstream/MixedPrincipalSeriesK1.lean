import Development.AutomorphicSpectrum.Proofs.BlockDecomposition.InducedFixedNonzero
import Development.AutomorphicArithmetic.AutomorphicVarieties.IdeleGenerators.IsCondAt
import Development.AbelianVarietyTheory.Proofs.FoundationProofs.HasSatakeGLOfIsSatVecGL
import GroundTheory.GlobalFields.LocalAtPlace

namespace K124

open NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
  GlobalTheory.CuspRep GlobalTheory.SplitWeil UpperTheory.V.Af ValuativeRel Matrix
open scoped Matrix

attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

noncomputable section

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

local notation "Kᵥ" => w.adicCompletion F
local notation "Oᵥ" => w.adicCompletionIntegers F
local notation "mᵥ" => IsLocalRing.maximalIdeal Oᵥ
local notation "K₁" => UpperTheory.V.Sd.K1 w
local notation "B" => parab Kᵥ (points (Fin 2))

private theorem memAdicIntegersIffValuation (x : Kᵥ) : x ∈ Oᵥ ↔ valuation Kᵥ x ≤ 1 := by
  let : (Valued.v : Valuation Kᵥ (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← Valuation.vle_one_iff (Valued.v : Valuation Kᵥ _),
    Valuation.vle_one_iff (valuation Kᵥ)]

private theorem memSpanIffAdicValuation (x t : Oᵥ) (ht : t ≠ 0) :
    x ∈ Ideal.span {t} ↔ valuation Kᵥ (x : Kᵥ) ≤ valuation Kᵥ (t : Kᵥ) := by
  rw [Ideal.mem_span_singleton]
  have ht₀ : (t : Kᵥ) ≠ 0 := fun he => ht (Subtype.ext he)
  have htV : 0 < valuation Kᵥ (t : Kᵥ) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff (valuation Kᵥ)).2 ht₀)
  constructor
  · rintro ⟨y, rfl⟩
    rw [Subring.coe_mul, map_mul]
    exact mul_le_of_le_one_right' ((memAdicIntegersIffValuation w _).1 y.property)
  · intro hx
    have hy : (x : Kᵥ) / (t : Kᵥ) ∈ Oᵥ := (memAdicIntegersIffValuation w _).2 (by
      rw [map_div₀, div_le_one₀ htV]
      exact hx)
    refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
    change (x : Kᵥ) = (t : Kᵥ) * ((x : Kᵥ) / (t : Kᵥ))
    field_simp [ht₀]

private theorem mirabolicQuotientIffRow (I : Ideal Oᵥ) (g : GL (Fin 2) Oᵥ) :
    GeneralLinearGroup.map (Ideal.Quotient.mk I) g ∈ UpperTheory.V.Sd.mirab _ ↔
      g.val 1 0 ∈ I ∧ g.val 1 1 - 1 ∈ I := by
  change ![0, 1] ᵥ* (g.val.map (Ideal.Quotient.mk I)) = ![0, 1] ↔ _
  constructor
  · intro h
    have h₀ := congrFun h (0 : Fin 2)
    have h₁ := congrFun h (1 : Fin 2)
    refine ⟨Ideal.Quotient.eq_zero_iff_mem.1 ?_, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
    · simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h₀
    · rw [map_sub, map_one, sub_eq_zero]
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h₁
  · rintro ⟨h₀, h₁⟩
    have e₀ := Ideal.Quotient.eq_zero_iff_mem.2 h₀
    have e₁ := Ideal.Quotient.eq_zero_iff_mem.2 h₁
    rw [map_sub, map_one, sub_eq_zero] at e₁
    funext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, e₀, e₁]

private theorem adicMapBottomRightSubOne (k : GL (Fin 2) Oᵥ) :
    ((k.val 1 1 - 1 : Oᵥ) : Kᵥ) =
      (GeneralLinearGroup.map (Oᵥ).subtype k).val 1 1 - 1 := by
  change (Oᵥ).subtype (k.val 1 1 - 1) = (Oᵥ).subtype (k.val 1 1) - 1
  rw [map_sub, map_one]

/-- The adic (K_1) subgroup is open. This uses the exact bottom-row
condition from the definition used for classical newforms. -/
theorem classicalK1_isOpen (c : ℕ) : IsOpen (K₁ c : Set (GL (Fin 2) Kᵥ)) := by
  obtain ⟨t, ht⟩ := (IsPrincipalIdealRing.principal (mᵥ ^ c)).principal
  have ht₀ : t ≠ 0 := by
    intro he
    have hm : mᵥ ≠ (0 : Ideal Oᵥ) := by
      rw [Ideal.zero_eq_bot]
      exact IsDiscreteValuationRing.not_a_field Oᵥ
    apply pow_ne_zero c hm
    rw [ht, he]
    change Ideal.span ({0} : Set Oᵥ) = (0 : Ideal Oᵥ)
    rw [Ideal.zero_eq_bot]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  let u : Kᵥˣ := Units.mk0 (t : Kᵥ) (fun he => ht₀ (Subtype.ext he))
  have hSet : (K₁ c : Set (GL (Fin 2) Kᵥ)) =
      (GlobalTheory.LFun.KGL w 2 : Set (GL (Fin 2) Kᵥ)) ∩
        ((fun g : GL (Fin 2) Kᵥ => g.val 1 0) ⁻¹' GlobalTheory.SplitWeil.cball u ∩
          (fun g : GL (Fin 2) Kᵥ => g.val 1 1 - 1) ⁻¹' GlobalTheory.SplitWeil.cball u) := by
    ext g
    change g ∈ K₁ c ↔ g ∈ GlobalTheory.LFun.KGL w 2 ∧
      valuation Kᵥ (g.val 1 0) ≤ valuation Kᵥ (t : Kᵥ) ∧
      valuation Kᵥ (g.val 1 1 - 1) ≤ valuation Kᵥ (t : Kᵥ)
    constructor
    · rintro ⟨k, hk, rfl⟩
      have h := (mirabolicQuotientIffRow w (mᵥ ^ c) k).1 hk
      rw [ht] at h
      refine ⟨⟨k, rfl⟩, (memSpanIffAdicValuation w _ t ht₀).1 h.1, ?_⟩
      rw [← adicMapBottomRightSubOne w k]
      exact (memSpanIffAdicValuation w _ t ht₀).1 h.2
    · rintro ⟨⟨k, rfl⟩, h₀, h₁⟩
      refine ⟨k, (mirabolicQuotientIffRow w (mᵥ ^ c) k).2 ?_, rfl⟩
      rw [ht]
      refine ⟨(memSpanIffAdicValuation w _ t ht₀).2 h₀, (memSpanIffAdicValuation w _ t ht₀).2 ?_⟩
      rw [adicMapBottomRightSubOne w k]
      exact h₁
  rw [hSet]
  have hOpen := GlobalTheory.SplitWeil.isOpen_cball u
  exact (GlobalTheory.LFun.SatCompare.isOpen_isCompact_KGL w 2).1.inter
    ((hOpen.preimage (Units.continuous_val.matrix_elem 1 0)).inter
      (hOpen.preimage ((Units.continuous_val.matrix_elem 1 1).sub continuous_const)))

theorem classicalK1_le_maximalCompact (c : ℕ) : K₁ c ≤ GlobalTheory.SplitWeil.KO Kᵥ (Fin 2) := by
  rw [GlobalTheory.SmGL.SphCompletion.KO_completion w 2]
  rintro g ⟨k, -, rfl⟩
  exact ⟨k, rfl⟩

private theorem determinantOfBorelBlock (p : B) (i : Fin 2) :
    (GeneralLinearGroup.det (leviProj Kᵥ (points (Fin 2)) p i) : Kᵥ) = (p.val : GL (Fin 2) Kᵥ).val i i := by
  simp only [GeneralLinearGroup.val_det_apply, Matrix.det_unique]
  rfl

private theorem BorelBlockUnitOfK1 {c : ℕ} (p : B) (hp : p.val ∈ K₁ c) (i : Fin 2) :
    valuation Kᵥ (GeneralLinearGroup.det (leviProj Kᵥ (points (Fin 2)) p i) : Kᵥ) = 1 := by
  let D : B →* Kᵥˣ := GeneralLinearGroup.det.comp
    ((Pi.evalMonoidHom (fun _ : Fin 2 => GL Unit Kᵥ) i).comp (leviProj Kᵥ (points (Fin 2))))
  have hIntegral (q : B) (hq : q.val ∈ K₁ c) : valuation Kᵥ (D q : Kᵥ) ≤ 1 := by
    change valuation Kᵥ (GeneralLinearGroup.det (leviProj Kᵥ (points (Fin 2)) q i) : Kᵥ) ≤ 1
    rw [determinantOfBorelBlock]
    obtain ⟨k, -, hk⟩ := hq
    rw [← hk]
    exact (memAdicIntegersIffValuation w _).1 (k.val i i).property
  change valuation Kᵥ (D p : Kᵥ) = 1
  apply le_antisymm (hIntegral p hp)
  have hi := hIntegral p⁻¹ ((K₁ c).inv_mem hp)
  rw [map_inv D, Units.val_inv_eq_inv_val, map_inv₀] at hi
  exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff (valuation Kᵥ)).2 (D p).ne_zero))).1 hi

/-- Construct the (K_1) vector for the actual normalized principal
series with one unramified character and one character of bounded conductor. -/
theorem mixedPrincipalSeriesHasFixedK1
    (c : ℕ) (χ₀ χ₁ : Kᵥˣ →* ℂˣ)
    (h₀ : ∀ u : Kᵥˣ, valuation Kᵥ (u : Kᵥ) = 1 → χ₀ u = 1)
    (h₁ : ∀ u : Kᵥˣ, valuation Kᵥ (u : Kᵥ) = 1 →
      (∃ r : Oᵥ, r ∈ mᵥ ^ c ∧ (r : Kᵥ) = (u : Kᵥ) - 1) → χ₁ u = 1) :
    let χ : Fin 2 → Kᵥˣ →* ℂˣ := ![χ₀, χ₁]
    let ρ := (ofChar (torusChar χ)).comp (leviTorus Kᵥ (Fin 2)).symm.toMonoidHom
    ∃ f : IndSp (points (Fin 2)) ρ, f.val.val 1 = 1 ∧
      ∀ k ∈ K₁ c, ∀ g, f.val.val (g * k) = f.val.val g := by
  let χ : Fin 2 → Kᵥˣ →* ℂˣ := ![χ₀, χ₁]
  let ρ := (ofChar (torusChar χ)).comp (leviTorus Kᵥ (Fin 2)).symm.toMonoidHom
  let σ := (GlobalTheory.SmGL.twist ρ (deltaHalf Kᵥ (fun _ : Fin 2 => Unit))).comp
    (leviProj Kᵥ (points (Fin 2)))
  have hFix (p : B) (hp : p.val ∈ K₁ c) : σ p (1 : ℂ) = 1 := by
    let z := leviProj Kᵥ (points (Fin 2)) p
    let d (i : Fin 2) := GeneralLinearGroup.det (z i)
    have hd (i : Fin 2) : valuation Kᵥ (d i : Kᵥ) = 1 := BorelBlockUnitOfK1 w p hp i
    have hδ : (deltaHalf Kᵥ (fun _ : Fin 2 => Unit) z : ℂ) = 1 := by
      rw [val_deltaHalf, GlobalTheory.SmGL.modulus]
      have hd' (i : Fin 2) : nabs Kᵥ (GeneralLinearGroup.det (z i)) = 1 := nabs_eq_one Kᵥ (hd i)
      simp [hd']
    have hBottom : ∃ r : Oᵥ, r ∈ mᵥ ^ c ∧ (r : Kᵥ) = (d 1 : Kᵥ) - 1 := by
      obtain ⟨k, hk, hEq⟩ := hp
      refine ⟨k.val 1 1 - 1, ((mirabolicQuotientIffRow w (mᵥ ^ c) k).1 hk).2, ?_⟩
      rw [adicMapBottomRightSubOne w k,
        show (d 1 : Kᵥ) = p.val.val 1 1 from determinantOfBorelBlock w p 1, ← hEq]
    have ht : (leviTorus Kᵥ (Fin 2)).symm z = d := rfl
    change (deltaHalf Kᵥ (fun _ : Fin 2 => Unit) z : ℂ) •
      (ofChar (torusChar χ)) ((leviTorus Kᵥ (Fin 2)).symm z) (1 : ℂ) = 1
    rw [hδ, one_smul, ht, ofChar_apply, torusChar_apply, Fin.prod_univ_two]
    simp [χ, h₀ _ (hd 0), h₁ _ (hd 1) hBottom]
  let f := GlobalTheory.CompanionTheory.SmInd.bumpInd (K := K₁ c) hFix
  have hf : f ∈ smoothPart (ind B σ) :=
    mem_smoothPart_of_nhds
      (Filter.mem_of_superset ((classicalK1_isOpen w c).mem_nhds (K₁ c).one_mem)
        fun _ hk => GlobalTheory.CompanionTheory.SmInd.ind_bumpInd hFix hk)
  exact ⟨⟨f, hf⟩, GlobalTheory.CompanionTheory.SmInd.bump_one hFix,
    fun _ hk g => GlobalTheory.CompanionTheory.SmInd.bump_mul_right hFix g hk⟩

#print axioms classicalK1_isOpen
#print axioms classicalK1_le_maximalCompact
#print axioms mixedPrincipalSeriesHasFixedK1

end

end K124
