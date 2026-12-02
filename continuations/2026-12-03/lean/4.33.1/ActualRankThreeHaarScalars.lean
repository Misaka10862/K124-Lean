import ActualRankThreeHaarFromCoordinates
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-!
# Haar character of the anti-invariant conjugation block

The constructions here only use the fixed Mathlib version.  They specialize
the general transport/product proofs found in the original adelic source,
without importing its unrelated adelic representation theory.
-/

noncomputable section

namespace K124.UnitaryNeighbors.RankThreeHaar

open MeasureTheory Measure Topology
open scoped NNReal ENNReal Pointwise

open private haar_smul_cancel from ActualRankThreeHaarFromCoordinates

def scalarMultiplication {L : Type} [Field L] [TopologicalSpace L]
    [IsTopologicalRing L] (a : Lˣ) : L ≃ₜ+ L where
  toFun x := (a : L) * x
  invFun x := ((a⁻¹ : Lˣ) : L) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add _ _ _
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

theorem scalarMultiplication_haarChar
    {L : Type} [Field L] [TopologicalSpace L] [IsTopologicalRing L]
    [LocallyCompactSpace L] [MeasurableSpace L] [BorelSpace L] (a : Lˣ) :
    addEquivAddHaarChar (scalarMultiplication a) = distribHaarChar L a := by
  let μ : Measure L := Measure.addHaar
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (0 : L)
  have h0 : μ K ≠ 0 := (Measure.measure_pos_of_mem_nhds μ hKn).ne'
  have hT : μ K ≠ ⊤ := hK.measure_lt_top.ne
  symm
  apply distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) h0 hT
  have e := addEquivAddHaarChar_smul_preimage μ (X := a • K) (scalarMultiplication a)
  have hpre : (scalarMultiplication a : L → L) ⁻¹' (a • K) = K := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      have : y = x := (Units.mul_right_inj a).mp hxy
      exact this ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [hpre] at e
  rw [← e]
  rfl

def productAddEquiv {A C : Type} [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup C] [TopologicalSpace C] (sA : A ≃ₜ+ A) (sC : C ≃ₜ+ C) :
    (A × C) ≃ₜ+ (A × C) :=
  { AddEquiv.prodCongr sA.toAddEquiv sC.toAddEquiv with
    continuous_toFun := sA.continuous.prodMap sC.continuous
    continuous_invFun := sA.symm.continuous.prodMap sC.symm.continuous }

@[simp] theorem productAddEquiv_apply
    {A C : Type} [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup C] [TopologicalSpace C] (sA : A ≃ₜ+ A) (sC : C ≃ₜ+ C)
    (p : A × C) : productAddEquiv sA sC p = (sA p.1, sC p.2) := rfl

theorem haarChar_product
    {A C : Type}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C]
    [LocallyCompactSpace C] [T2Space C] [SecondCountableTopology C]
    [MeasurableSpace C] [BorelSpace C]
    (sA : A ≃ₜ+ A) (sC : C ≃ₜ+ C) :
    addEquivAddHaarChar (productAddEquiv sA sC) =
      addEquivAddHaarChar sA * addEquivAddHaarChar sC := by
  let νA : Measure A := Measure.addHaar
  let νC : Measure C := Measure.addHaar
  let μ : Measure (A × C) := νA.prod νC
  let φ := productAddEquiv sA sC
  have hAm : Measurable (sA : A → A) := sA.continuous.measurable
  have hCm : Measurable (sC : C → C) := sC.continuous.measurable
  have hmap : μ.map φ = (νA.map sA).prod (νC.map sC) :=
    (Measure.map_prod_map νA νC hAm hCm).symm
  have hscaled : (addEquivAddHaarChar sA * addEquivAddHaarChar sC) • μ.map φ = μ := by
    rw [hmap]
    conv_rhs =>
      rw [show μ = νA.prod νC from rfl,
        ← addEquivAddHaarChar_smul_map νA sA,
        ← addEquivAddHaarChar_smul_map νC sC]
    rw [mul_smul, Measure.prod_smul_left, Measure.prod_smul_right]
  haveI : (μ.map φ).IsAddHaarMeasure := φ.isAddHaarMeasure_map μ
  exact haar_smul_cancel (μ.map φ)
    ((addEquivAddHaarChar_smul_map μ φ).trans hscaled.symm)

theorem haarChar_transport
    {A C : Type}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C]
    [LocallyCompactSpace C] [MeasurableSpace C] [BorelSpace C]
    (e : A ≃ₜ+ C) (φ : A ≃ₜ+ A) :
    addEquivAddHaarChar ((e.symm.trans φ).trans e) = addEquivAddHaarChar φ := by
  let ν : Measure A := Measure.addHaar
  let μ : Measure C := ν.map e
  haveI : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map ν
  haveI : μ.Regular := Measure.Regular.map e.toHomeomorph
  let ψ : C ≃ₜ+ C := (e.symm.trans φ).trans e
  have hem : Measurable (e : A → C) := e.continuous.measurable
  have hφm : Measurable (φ : A → A) := φ.continuous.measurable
  have hψm : Measurable (ψ : C → C) := ψ.continuous.measurable
  have hmap : μ.map ψ = (ν.map φ).map e := by
    change (ν.map e).map ψ = _
    rw [Measure.map_map hψm hem, Measure.map_map hem hφm]
    congr 1
    funext x
    simp [ψ]
  have hscaled : addEquivAddHaarChar φ • μ.map ψ = μ := by
    rw [hmap, ← Measure.map_smul, addEquivAddHaarChar_smul_map]
  haveI : (μ.map ψ).IsAddHaarMeasure := ψ.isAddHaarMeasure_map μ
  exact haar_smul_cancel (μ.map ψ)
    ((addEquivAddHaarChar_smul_map μ ψ).trans hscaled.symm)

section AntiInvariantHaar

variable {L : Type} [Field L] [CharZero L]
variable [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
variable [LocallyCompactSpace L] [SecondCountableTopology L]
variable [MeasurableSpace L] [BorelSpace L]

/-- The norm-scalar block on the actual anti-invariant line has the same
Haar character as multiplication by `a` on the field.  The proof takes
positive square roots after transporting two anti-invariant lines to `L`.
It makes no assertion about an integral dyadic product lattice. -/
theorem normScale_haarChar
    (σ : L →+* L) (hσ : Function.Involutive σ) (hσc : Continuous σ)
    (δ : L) (hδ0 : δ ≠ 0) (hδ : σ δ = -δ)
    (hσχ : ∀ a : Lˣ,
      distribHaarChar L (Units.map σ.toMonoidHom a) = distribHaarChar L a)
    (a : Lˣ) :
    letI : LocallyCompactSpace (skew σ) :=
      (isClosed_skew σ hσc).isClosedEmbedding_subtypeVal.locallyCompactSpace
    letI : MeasurableSpace (skew σ) := borel _
    letI : BorelSpace (skew σ) := ⟨rfl⟩
    addEquivAddHaarChar (normScale σ hσ a) = distribHaarChar L a := by
  letI : LocallyCompactSpace (skew σ) :=
    (isClosed_skew σ hσc).isClosedEmbedding_subtypeVal.locallyCompactSpace
  letI : MeasurableSpace (skew σ) := borel _
  letI : BorelSpace (skew σ) := ⟨rfl⟩
  haveI : SecondCountableTopology (skew σ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  haveI : T2Space (skew σ) := Topology.IsEmbedding.subtypeVal.t2Space
  haveI : BorelSpace (skew σ × skew σ) := Prod.borelSpace
  let Φ := split σ hσ hσc δ hδ0 hδ
  let S := normScale σ hσ a
  let M : L ≃ₜ+ L := (Φ.symm.trans (productAddEquiv S S)).trans Φ
  have hM : M = scalarMultiplication (normUnit σ a) := by
    ext z
    obtain ⟨p, rfl⟩ := Φ.surjective z
    change Φ (productAddEquiv S S (Φ.symm (Φ p))) =
      (normUnit σ a : L) * Φ p
    rw [ContinuousAddEquiv.symm_apply_apply, productAddEquiv_apply]
    simp only [Φ, S, split_apply, coe_normScale, coe_normUnit]
    ring
  have hfield : addEquivAddHaarChar M =
      distribHaarChar L a * distribHaarChar L a := by
    rw [hM, scalarMultiplication_haarChar]
    simp only [normUnit, map_mul, hσχ]
  have hsplit : addEquivAddHaarChar M =
      addEquivAddHaarChar S * addEquivAddHaarChar S := by
    change addEquivAddHaarChar ((Φ.symm.trans (productAddEquiv S S)).trans Φ) = _
    rw [haarChar_transport, haarChar_product]
  exact (mul_self_inj (by positivity) (by positivity)).mp
    (hsplit.symm.trans hfield)

end AntiInvariantHaar

section MiddleBlock

variable {L : Type} [Field L] [TopologicalSpace L] [IsTopologicalRing L]
variable [LocallyCompactSpace L]

theorem normOne_haarChar (σ : L →+* L)
    (hσχ : ∀ a : Lˣ,
      distribHaarChar L (Units.map σ.toMonoidHom a) = distribHaarChar L a)
    (b : Lˣ) (hb : b * Units.map σ.toMonoidHom b = 1) :
    distribHaarChar L b = 1 := by
  have h := congrArg (distribHaarChar L) hb
  rw [map_mul, hσχ, map_one] at h
  exact (mul_self_inj (by positivity) (by positivity)).mp (by simpa using h)

theorem firstBlock_haarChar (σ : L →+* L)
    (hσχ : ∀ a : Lˣ,
      distribHaarChar L (Units.map σ.toMonoidHom a) = distribHaarChar L a)
    (a b : Lˣ) (hb : b * Units.map σ.toMonoidHom b = 1) :
    distribHaarChar L (a / b) = distribHaarChar L a := by
  rw [map_div, normOne_haarChar σ hσχ b hb, div_one]

end MiddleBlock

#print axioms normScale_haarChar
#print axioms firstBlock_haarChar

end K124.UnitaryNeighbors.RankThreeHaar
