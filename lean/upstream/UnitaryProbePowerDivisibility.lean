import UnitaryNeighborProbeValuation

/-! Compare divisibility by a power of the probe in integer coordinates and after completion. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField IsDedekindDomain HeightOneSpectrum

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {K : Type} [Field K] [NumberField K] [IsCMField K]
variable (q : ℕ) (hq : q ≠ 0) (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime)

omit [IsCMField K] in
private theorem probePower_fraction_integral (k : ℕ) (x : 𝓞 K) :
    let v := principalProbePlace K q hq hp
    algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K x) /
      (q : v.adicCompletion K)^k ∈ v.adicCompletionIntegers K ↔ (q : 𝓞 K)^k ∣ x := by
  let v := principalProbePlace K q hq hp
  let L := v.adicCompletion K
  have expPower (j : ℕ) : WithZero.exp (-1 : ℤ)^j = WithZero.exp (-(j : ℤ)) := by
    induction j with
    | zero => simp [WithZero.exp_zero]
    | succ j ih =>
      rw [pow_succ, ih, ← WithZero.exp_add]
      congr 1 <;> push_cast <;> ring
  have hqVal : Valued.v (q : L) = WithZero.exp (-1 : ℤ) := probePrime_valuation q hq hp
  have hVal : Valued.v ((q : L)^k) = WithZero.exp (-(k : ℤ)) := by
    rw [map_pow, hqVal, expPower]
  have hPos : 0 < Valued.v ((q : L)^k) := by
    rw [hVal]
    exact WithZero.zero_lt_coe _
  have hv : v.asIdeal = Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K)) := rfl
  have hx : Valued.v (algebraMap K L (algebraMap (𝓞 K) K x)) = v.intValuation x :=
    (valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K x)).trans (valuation_of_algebraMap _ _)
  change Valued.v (algebraMap K L (algebraMap (𝓞 K) K x) / (q : L)^k) ≤ 1 ↔ (q : 𝓞 K)^k ∣ x
  rw [map_div₀, div_le_one₀ hPos, hVal, hx]
  simpa only [hv, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using v.intValuation_le_pow_iff_mem x k

/-- Divisibility in the actual completed integer ring is equivalent to
divisibility of the two coordinates in the stored quadratic ring. -/
theorem probePower_dvd_iff_coordinates {b : ℤ} (e : Coeff b ≃+* 𝓞 K) (k : ℕ) (x : Coeff b) :
    let v := principalProbePlace K q hq hp
    ((q : v.adicCompletionIntegers K)^k ∣ algebraMap (𝓞 K) (v.adicCompletionIntegers K) (e x)) ↔
      ((q : ℤ)^k ∣ x.re) ∧ ((q : ℤ)^k ∣ x.im) := by
  let v := principalProbePlace K q hq hp
  let L := v.adicCompletion K
  let O := v.adicCompletionIntegers K
  let y : O := algebraMap (𝓞 K) O (e x)
  have hy : (y : L) = algebraMap K L (algebraMap (𝓞 K) K (e x)) := by
    change algebraMap (𝓞 K) L (e x) = _
    exact IsScalarTower.algebraMap_apply (𝓞 K) K L (e x)
  have hqL : (q : L)^k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq)
  have hreflect : ((q : O)^k ∣ y) ↔ (y : L) / (q : L)^k ∈ O := by
    constructor
    · rintro ⟨u, hu⟩
      have hu' : (y : L) = (q : L)^k * (u : L) := by
        simpa using congrArg (fun z : O => (z : L)) hu
      have huDiv : (y : L) / (q : L)^k = u :=
        (div_eq_iff hqL).mpr (hu'.trans (mul_comm _ _))
      rw [huDiv]
      exact u.property
    · intro hm
      refine ⟨⟨(y : L) / (q : L)^k, hm⟩, Subtype.ext ?_⟩
      change (y : L) = (q : L)^k * ((y : L) / (q : L)^k)
      rw [mul_comm, div_mul_cancel₀ _ hqL]
  change ((q : O)^k ∣ y) ↔ ((q : ℤ)^k ∣ x.re) ∧ ((q : ℤ)^k ∣ x.im)
  have hFraction :
      algebraMap K L (algebraMap (𝓞 K) K (e x)) / (q : L)^k ∈ O ↔
        (q : 𝓞 K)^k ∣ e x :=
    probePower_fraction_integral q hq hp k (e x)
  rw [hreflect, hy, hFraction, ← map_natCast e q, ← map_pow, map_dvd_iff e]
  have scalar : (q : Coeff b)^k = (((q : ℤ)^k : ℤ) : Coeff b) := by
    push_cast <;> rfl
  have hRe : ((q : Coeff b)^k).re = (q : ℤ)^k := by rw [scalar] <;> rfl
  have hIm : ((q : Coeff b)^k).im = 0 := by rw [scalar] <;> rfl
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨u.re, ?_⟩, ⟨u.im, ?_⟩⟩
    · simp only [QuadraticAlgebra.re_mul, hRe, hIm, mul_zero, zero_mul, neg_zero, add_zero]
    · simp only [QuadraticAlgebra.im_mul, hRe, hIm, mul_zero, zero_mul, add_zero]
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    refine ⟨⟨a, c⟩, QuadraticAlgebra.ext ?_ ?_⟩
    · simpa only [QuadraticAlgebra.re_mul, hRe, hIm, mul_zero, zero_mul, neg_zero, add_zero] using ha
    · simpa only [QuadraticAlgebra.im_mul, hRe, hIm, mul_zero, zero_mul, add_zero] using hc

#print axioms probePower_dvd_iff_coordinates

end

end K124.UnitaryNeighbors
