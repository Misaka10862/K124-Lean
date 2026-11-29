import UnitaryProbeDoubleCosets
import WittNeighborCosetCount
import AdicCompletionResidueComparison

/-! Matrix and valuation conditions for the local rank-three Witt orbit. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField IsDedekindDomain HeightOneSpectrum Formalism.UG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

local notation "O" => intL L
local notation "V" => (Valued.v : Valuation L (WithZero (Multiplicative ℤ)))
local notation "Ov" => Valuation.valuationSubring V
local notation "mat" => GlobalTheory.SatakeWeyl.mat

private theorem integralDivision_iff_dvd (π x : O) (hπ : (π : L) ≠ 0) :
    (x : L) / (π : L) ∈ O ↔ π ∣ x := by
  have hs : Function.Injective ((intL L).subtype : O →+* L) := Subtype.val_injective
  rw [← WittNeighborCosetCount.image_div_iff_dvd (intL L).subtype hs π x hπ]
  constructor
  · intro h
    exact ⟨⟨_, h⟩, rfl⟩
  · rintro ⟨y, hy⟩
    change (y : L) = (x : L) / (π : L) at hy
    rw [← hy]
    exact y.property

theorem valuationUniformizer_maximalIdeal (π : Ov) (hπ : (π : L) ≠ 0)
    (hVal : V (π : L) = WithZero.exp (-1 : ℤ)) :
    IsLocalRing.maximalIdeal Ov = Ideal.span ({π} : Set Ov) := by
  ext x
  rw [Ideal.mem_span_singleton]
  refine (Valuation.mem_maximalIdeal_iff (v := V) (a := x)).trans ?_
  constructor
  · intro hx
    apply (integralDivision_iff_dvd (L := L) π x hπ).1
    have hLe : V (x : L) ≤ WithZero.exp (-1 : ℤ) := by
      by_cases hx0 : V (x : L) = 0
      · rw [hx0]
        exact zero_le
      · let t := WithZero.log (V (x : L))
        have ht : WithZero.exp t = V (x : L) := WithZero.exp_log hx0
        have ht0 : t < 0 := by
          rwa [← ht, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
        rw [← ht, WithZero.exp_le_exp]
        omega
    have hpv : 0 < V (π : L) := by
      rw [hVal]
      exact WithZero.zero_lt_coe _
    change V ((x : L) / (π : L)) ≤ 1
    rw [map_div₀, div_le_one₀ hpv, hVal]
    exact hLe
  · rintro ⟨y, rfl⟩
    change V ((π : L) * (y : L)) < 1
    rw [map_mul, hVal]
    apply lt_of_le_of_lt (mul_le_of_le_one_right' y.property)
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide

theorem probeUniformizer_maximalIdeal {K : Type} [Field K] [NumberField K]
    (q : ℕ) (hq : q ≠ 0) (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime) :
    let w := principalProbePlace K q hq hp
    IsLocalRing.maximalIdeal (w.adicCompletionIntegers K) =
      Ideal.span ({(q : w.adicCompletionIntegers K)} : Set (w.adicCompletionIntegers K)) := by
  let w := principalProbePlace K q hq hp
  let π : w.adicCompletionIntegers K := q
  have hVal : Valued.v (π : w.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
    change Valued.v ((w.adicCompletionIntegers K).subtype (q : w.adicCompletionIntegers K)) = _
    rw [map_natCast]
    exact probePrime_valuation q hq hp
  have hπ0 : (π : w.adicCompletion K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hVal
    exact (ne_of_gt (WithZero.zero_lt_coe _)) hVal.symm
  exact valuationUniformizer_maximalIdeal π hπ0 hVal

/-- The three divisibility conditions for a conjugated integral matrix,
in the actual completed Witt group. -/
theorem wittStepConjugate_mem_level_iff {σ : L →+* L}
    (hσv : ∀ x, V (σ x) = V x) (π : O) (hπ : (π : L) ≠ 0) (hσπ : σ (π : L) = π)
    (x : GU σ 3) (X : GL (Fin 3) O) (hX : bc (intL L).subtype X = x.val) :
    let a := Witt.wittNeighborStep (π : L) hπ hσπ
    a⁻¹ * x * a ∈ KU σ 3 ↔ WittNeighborCosetCount.ThreeDivisibilities π X.val := by
  let a := Witt.wittNeighborStep (π : L) hπ hσπ
  have ha : mat a = Matrix.diagonal ![(π : L)⁻¹, 1, (π : L)] := by
    change mat (Witt.wittNeighborStep (π : L) hπ hσπ) = _
    rw [Witt.wittNeighborStep_mat]
    change !![(π : L)⁻¹, 0, 0; 0, 1, 0; 0, 0, (π : L)] = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]
  have hai : mat a⁻¹ = Matrix.diagonal ![(π : L), 1, (π : L)⁻¹] := by
    ext i j
    rw [GlobalTheory.SatakeWeyl.mat_inv_apply, ha]
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, Fin.rev, hσπ, map_inv₀]
  have hXmat : mat x = (intL L).subtype.mapMatrix X.val := (congrArg Units.val hX).symm
  have hMatrix : mat (a⁻¹ * x * a) =
      WittNeighborCosetCount.conjugateA (π : L) ((intL L).subtype.mapMatrix X.val) := by
    change mat a⁻¹ * mat x * mat a = _
    rw [hai, hXmat, ha] <;> rfl
  change a⁻¹ * x * a ∈ KU σ 3 ↔ _
  rw [GlobalTheory.SatakeWeyl.mem_KU_iff hσv, hMatrix,
    WittNeighborCosetCount.conjugateA_entries (π : L) hπ]
  have hπ2 : ((π ^ 2 : O) : L) ≠ 0 := by
    simpa only [Subring.coe_pow] using pow_ne_zero 2 hπ
  have hDiv2 := integralDivision_iff_dvd (π ^ 2) (X.val 2 0) hπ2
  constructor
  · intro h
    exact ⟨(integralDivision_iff_dvd π _ hπ).1 (h 1 0),
      hDiv2.1 (h 2 0), (integralDivision_iff_dvd π _ hπ).1 (h 2 1)⟩
  · rintro ⟨h10, h20, h21⟩ i j
    fin_cases i <;> fin_cases j
    · exact (X.val 0 0).property
    · exact mul_mem π.property (X.val 0 1).property
    · exact mul_mem (pow_mem π.property 2) (X.val 0 2).property
    · exact (integralDivision_iff_dvd π _ hπ).2 h10
    · exact (X.val 1 1).property
    · exact mul_mem π.property (X.val 1 2).property
    · exact hDiv2.2 h20
    · exact (integralDivision_iff_dvd π _ hπ).2 h21
    · exact (X.val 2 2).property

#print axioms valuationUniformizer_maximalIdeal
#print axioms probeUniformizer_maximalIdeal
#print axioms wittStepConjugate_mem_level_iff

end

end K124.UnitaryNeighbors
