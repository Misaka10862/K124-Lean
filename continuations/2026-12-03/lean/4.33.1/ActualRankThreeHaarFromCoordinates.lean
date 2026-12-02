import ActualRankThreeSkew
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Haar modulus of the actual two-block unipotent coordinates

This is the measure-theoretic step used for the actual rank-three unitary
unipotent radical.  The translation-and-shear hypothesis is the coordinate
form of its already computed group law; no invariance of an arbitrary
ambient representation is assumed.

The proof specializes the pinned `map_haar_eq_smul_of_coords` argument to
the two blocks, avoiding its unrelated adelic imports.  It explicitly
inverts the pushforward factor to recover `mulEquivHaarChar`, which is the
image-scaling convention in `GlobalTheory.LGrp.modulus`.
-/

noncomputable section

namespace K124.UnitaryNeighbors.RankThreeHaar

open MeasureTheory Measure Topology
open scoped NNReal ENNReal

private theorem haar_smul_cancel
    {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [LocallyCompactSpace Y]
    (ρ : Measure Y) [IsFiniteMeasureOnCompacts ρ] [ρ.IsOpenPosMeasure] [Nonempty Y]
    {a b : ℝ≥0} (h : a • ρ = b • ρ) : a = b := by
  obtain ⟨x⟩ := ‹Nonempty Y›
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  have h0 : ρ K ≠ 0 := (measure_pos_of_mem_nhds ρ hKx).ne'
  have htop : ρ K ≠ ∞ := hK.measure_lt_top.ne
  have hK' : (a : ℝ≥0∞) * ρ K = (b : ℝ≥0∞) * ρ K := by
    have e := congrArg (fun m : Measure Y => m K) h
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e
    exact e
  have hab : (a : ℝ≥0∞) = b := (ENNReal.mul_left_inj h0 htop).mp hK'
  exact_mod_cast hab

theorem addHaar_map_inv_smul
    {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (ν : Measure A) [ν.IsAddHaarMeasure] [ν.Regular] (s : A ≃ₜ+ A) :
    ν.map s = (addEquivAddHaarChar s)⁻¹ • ν := by
  have h0 : addEquivAddHaarChar s ≠ 0 := (addEquivAddHaarChar_pos s).ne'
  calc
    ν.map s = (addEquivAddHaarChar s)⁻¹ •
        (addEquivAddHaarChar s • ν.map s) := by
      rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
    _ = (addEquivAddHaarChar s)⁻¹ • ν := by
      rw [addEquivAddHaarChar_smul_map]

/-- A concrete two-block topological coordinate chart computes the actual
Haar character.  Product Haar is proved invariant by translation and shear,
and the pushforward-versus-image direction is then checked explicitly. -/
theorem haarChar_of_twoBlock_coordinates
    {Q A C : Type}
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [LocallyCompactSpace Q] [SecondCountableTopology Q] [T2Space Q]
    [MeasurableSpace Q] [BorelSpace Q]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A]
    [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C]
    [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C]
    (Φ : (A × C) ≃ₜ Q)
    (hright : ∀ q : Q, ∃ a' : A, ∃ f : A → C, Continuous f ∧
      ∀ a c, Φ (a, c) * q = Φ (a + a', c + f a))
    (α : Q ≃ₜ* Q) (sA : A ≃ₜ+ A) (sC : C ≃ₜ+ C)
    (hα : ∀ a c, α (Φ (a, c)) = Φ (sA a, sC c)) :
    mulEquivHaarChar α = addEquivAddHaarChar sA * addEquivAddHaarChar sC := by
  let νA : Measure A := Measure.addHaar
  let νC : Measure C := Measure.addHaar
  let P : Measure (A × C) := νA.prod νC
  let ν₀ : Measure Q := P.map Φ
  have hΦm : Measurable Φ := Φ.continuous.measurable
  have hαm : Measurable (α : Q → Q) := α.continuous.measurable
  have hsAm : Measurable (sA : A → A) := sA.continuous.measurable
  have hsCm : Measurable (sC : C → C) := sC.continuous.measurable
  haveI : ν₀.IsMulRightInvariant := by
    constructor
    intro q
    obtain ⟨a', f, hf, hq⟩ := hright q
    let T : A × C → A × C := fun p => (p.1 + a', p.2 + f p.1)
    have hTΦ : (· * q) ∘ Φ = Φ ∘ T := by
      funext p
      exact hq p.1 p.2
    have hTmp : MeasurePreserving T P P := by
      exact MeasurePreserving.skew_product
        (μa := νA) (μc := νC) (g := fun (a : A) (c : C) => c + f a)
        (measurePreserving_add_right νA a')
        (by exact (by fun_prop : Continuous fun p : A × C => p.2 + f p.1).measurable)
        (ae_of_all _ fun a => map_add_right_eq_self νC (f a))
    change (P.map Φ).map (· * q) = P.map Φ
    rw [Measure.map_map (measurable_mul_const q) hΦm, hTΦ,
      ← Measure.map_map hΦm hTmp.measurable, hTmp.map_eq]
  haveI : IsFiniteMeasureOnCompacts ν₀ := Measure.IsFiniteMeasureOnCompacts.map P Φ
  haveI : ν₀.IsOpenPosMeasure := Φ.continuous.isOpenPosMeasure_map Φ.surjective
  haveI : ν₀.inv.IsHaarMeasure := by constructor
  have hmap₀ : ν₀.map α =
      ((addEquivAddHaarChar sA)⁻¹ * (addEquivAddHaarChar sC)⁻¹) • ν₀ := by
    have hcomp : α ∘ Φ = Φ ∘ Prod.map sA sC := by
      funext p
      exact hα p.1 p.2
    change (P.map Φ).map α = _
    rw [Measure.map_map hαm hΦm, hcomp,
      ← Measure.map_map hΦm (hsAm.prodMap hsCm)]
    change ((νA.prod νC).map (Prod.map sA sC)).map Φ = _
    rw [← Measure.map_prod_map _ _ hsAm hsCm,
      addHaar_map_inv_smul νA sA, addHaar_map_inv_smul νC sC,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.map_smul]
  let μ : Measure Q := ν₀.inv
  have hmap : μ.map α =
      ((addEquivAddHaarChar sA)⁻¹ * (addEquivAddHaarChar sC)⁻¹) • μ := by
    have hc : α ∘ (fun q => q⁻¹) = (fun q => q⁻¹) ∘ α := by
      funext q
      simp only [Function.comp_apply, map_inv]
    change ν₀.inv.map α = _
    rw [Measure.inv, Measure.map_map hαm measurable_inv, hc,
      ← Measure.map_map measurable_inv hαm, hmap₀, Measure.map_smul]
    rfl
  have hs := mulEquivHaarChar_smul_map μ α
  rw [hmap, smul_smul] at hs
  have hc : mulEquivHaarChar α *
      ((addEquivAddHaarChar sA)⁻¹ * (addEquivAddHaarChar sC)⁻¹) = 1 :=
    haar_smul_cancel μ (by simpa only [one_smul] using hs)
  have hA : addEquivAddHaarChar sA ≠ 0 := (addEquivAddHaarChar_pos sA).ne'
  have hC : addEquivAddHaarChar sC ≠ 0 := (addEquivAddHaarChar_pos sC).ne'
  calc
    mulEquivHaarChar α = (mulEquivHaarChar α *
        ((addEquivAddHaarChar sA)⁻¹ * (addEquivAddHaarChar sC)⁻¹)) *
          (addEquivAddHaarChar sA * addEquivAddHaarChar sC) := by
      field_simp [hA, hC]
    _ = addEquivAddHaarChar sA * addEquivAddHaarChar sC := by
      rw [hc, one_mul]

#print axioms haarChar_of_twoBlock_coordinates

end K124.UnitaryNeighbors.RankThreeHaar
