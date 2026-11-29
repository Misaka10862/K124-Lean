import UnitaryStoredNeighbors2
import UnitaryStoredNeighbors3
import UnitaryStoredNeighbors5
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact divisibility histograms for a reference isotropic line modulo the square of the probe. -/

namespace K124.UnitaryNeighbors

open scoped BigOperators

inductive ProbeHeight where
  | minusOne
  | zero
  | plusOne
  deriving DecidableEq

private def quadraticDivisible {b : ℤ} (d : ℤ) (a : Coeff b) : Prop :=
  d ∣ a.re ∧ d ∣ a.im

private instance {b : ℤ} (d : ℤ) (a : Coeff b) : Decidable (quadraticDivisible d a) :=
  inferInstanceAs (Decidable (d ∣ a.re ∧ d ∣ a.im))

/-- The two divisibility thresholds for `M (1,u,0)` in the stored integer coordinates. -/
def numeratorProbeHeight {b : ℤ} (q : ℕ) (M : Numerator b) (u : Coeff b) : ProbeHeight :=
  let v : Fin 3 → Coeff b := fun i => M i 0 + M i 1 * u
  if ∀ i, quadraticDivisible ((q : ℤ)^2) (v i) then .minusOne
  else if ∀ i, quadraticDivisible (q : ℤ) (v i) then .zero
  else .plusOne

def heightCount {I : Type*} [Fintype I] (r : I → ProbeHeight) (h : ProbeHeight) : ℕ :=
  (Finset.univ.filter (fun i => r i = h)).card

def storedProbeHeightCount {b : ℤ} {n m : ℕ} (q : ℕ) (T : NeighborTable b n m)
    (u : Coeff b) (h : ProbeHeight) : ℕ :=
  heightCount (fun i => numeratorProbeHeight q (T.numerator i) u) h

theorem Probe2.storedHeightCounts :
    quadraticDivisible 4 (1 + (⟨1, 2⟩ : Coeff (-1)) * star ⟨1, 2⟩) ∧
    storedProbeHeightCount 2 table ⟨1, 2⟩ .minusOne = 1 ∧
    storedProbeHeightCount 2 table ⟨1, 2⟩ .zero = 1 ∧
    storedProbeHeightCount 2 table ⟨1, 2⟩ .plusOne = 16 := by native_decide

theorem Probe3.storedHeightCounts :
    quadraticDivisible 9 (1 + (⟨1, 4⟩ : Coeff 0) * star ⟨1, 4⟩) ∧
    storedProbeHeightCount 3 table ⟨1, 4⟩ .minusOne = 1 ∧
    storedProbeHeightCount 3 table ⟨1, 4⟩ .zero = 2 ∧
    storedProbeHeightCount 3 table ⟨1, 4⟩ .plusOne = 81 := by native_decide

theorem Probe5.storedHeightCounts :
    quadraticDivisible 25 (1 + (⟨0, 7⟩ : Coeff (-1)) * star ⟨0, 7⟩) ∧
    storedProbeHeightCount 5 table ⟨0, 7⟩ .minusOne = 1 ∧
    storedProbeHeightCount 5 table ⟨0, 7⟩ .zero = 4 ∧
    storedProbeHeightCount 5 table ⟨0, 7⟩ .plusOne = 625 := by native_decide

/-- Summing the normalized three height contributions gives the inert operator's polynomial. -/
theorem heightSum_eq_inertPolynomial {I F : Type*} [Fintype I] [Field F]
    (q : ℕ) (hq₁ : 1 ≤ q) (hq : (q : F) ≠ 0) (z : F) (r : I → ProbeHeight)
    (hMinus : heightCount r .minusOne = 1) (hZero : heightCount r .zero = q - 1)
    (hPlus : heightCount r .plusOne = q^4) :
    (∑ i, match r i with
      | .minusOne => (q : F)^2 * z
      | .zero => 1
      | .plusOne => ((q : F)^2)⁻¹ * z⁻¹) =
      (q : F)^2 * (z + z⁻¹) + ((q : F) - 1) := by
  have h (i : I) :
      (match r i with
      | .minusOne => (q : F)^2 * z
      | .zero => 1
      | .plusOne => ((q : F)^2)⁻¹ * z⁻¹) =
      (if r i = .minusOne then (q : F)^2 * z else 0) +
      (if r i = .zero then 1 else 0) +
      (if r i = .plusOne then ((q : F)^2)⁻¹ * z⁻¹ else 0) := by
    cases r i <;> simp
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (heightCount r .minusOne : F) * ((q : F)^2 * z) + (heightCount r .zero : F) * 1 +
    (heightCount r .plusOne : F) * (((q : F)^2)⁻¹ * z⁻¹) = _
  simp only [hMinus, hZero, hPlus, Nat.cast_one, one_mul, mul_one, Nat.cast_pow, Nat.cast_sub hq₁]
  have hCancel : (q : F)^4 * ((q : F)^2)⁻¹ = (q : F)^2 := by
    rw [show (q : F)^4 = (q : F)^2 * (q : F)^2 by ring, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hq), mul_one]
  rw [← mul_assoc, hCancel]
  ring

#print axioms Probe2.storedHeightCounts
#print axioms Probe3.storedHeightCounts
#print axioms Probe5.storedHeightCounts
#print axioms heightSum_eq_inertPolynomial

end K124.UnitaryNeighbors
