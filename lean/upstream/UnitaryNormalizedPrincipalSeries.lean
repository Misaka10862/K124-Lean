import RankThreeRamifiedPrincipalSeries
import Formalism.SatakeDualWeyl.StatementF

/-! Connect the normalized spherical function with a smooth induced vector. -/

namespace K124.UnitaryNeighbors

open Formalism.UG GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SatakeWeyl
open GlobalTheory.CompanionTheory.BruhatIw

noncomputable section

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

private theorem unitOrder_mul (a b : Lˣ) :
    ordL ((a * b : Lˣ) : L) = ordL (a : L) + ordL (b : L) := by
  have h := map_mul (Valued.v : Valuation L (WithZero (Multiplicative ℤ))) (a : L) (b : L)
  rw [← Units.val_mul, Formalism.UG.P.fSatake_v_eq (a * b).ne_zero,
    Formalism.UG.P.fSatake_v_eq a.ne_zero, Formalism.UG.P.fSatake_v_eq b.ne_zero] at h
  change WithZero.exp (-ordL ((a * b : Lˣ) : L)) =
    WithZero.exp (-ordL (a : L)) * WithZero.exp (-ordL (b : L)) at h
  rw [← WithZero.exp_add, WithZero.exp_inj] at h
  omega

private theorem unitOrder_eq_zero (a : Lˣ) (ha : Valued.v (a : L) = 1) : ordL (a : L) = 0 := by
  rw [Formalism.UG.P.fSatake_v_eq a.ne_zero] at ha
  change WithZero.exp (-ordL (a : L)) = 1 at ha
  rw [WithZero.exp_eq_one] at ha
  exact neg_eq_zero.mp ha

/-- The first Borel coordinate has the Satake character and modulus factor
specified by `chiDeltaU` in rank three. -/
def normalizedFirstDiagonalCharacter (q : ℕ) (hq : q ≠ 0) (z : ℂˣ) : Lˣ →* ℂˣ where
  toFun u := (z * Units.mk0 (q : ℂ) (by exact_mod_cast hq) ^ (-2 : ℤ)) ^ ordL (u : L)
  map_one' := by
    have h : ordL ((1 : Lˣ) : L) = 0 := unitOrder_eq_zero 1 (by rw [Units.val_one, map_one])
    rw [h, zpow_zero]
  map_mul' a b := by rw [unitOrder_mul, zpow_add]

theorem normalizedFirstDiagonalCharacter_unramified (q : ℕ) (hq : q ≠ 0) (z : ℂˣ)
    (u : Lˣ) (hu : Valued.v (u : L) = 1) : normalizedFirstDiagonalCharacter q hq z u = 1 := by
  simp only [normalizedFirstDiagonalCharacter, MonoidHom.coe_mk, OneHom.coe_mk,
    unitOrder_eq_zero u hu, zpow_zero]

theorem normalizedFirstDiagonalCharacter_borel {σ : L →+* L} (q : ℕ) (hq : q ≠ 0)
    (z : ℂˣ) (b : upperTriangularUnitary σ 3) :
    ((normalizedFirstDiagonalCharacter q hq z (unitaryBorelDiagonal 0 b) : ℂˣ) : ℂ) =
      chiDeltaU q (fun _ : Fin 1 ↦ (z : ℂ)) b.val := by
  let q₀ : ℂˣ := Units.mk0 (q : ℂ) (by exact_mod_cast hq)
  let r := ordL (GlobalTheory.SatakeWeyl.mat b.val 0 0)
  norm_num only [chiDeltaU, Fin.prod_univ_one, Fin.val_zero, Nat.zero_lt_succ, dite_true,
    Nat.cast_ofNat, Nat.cast_zero, mul_zero, sub_zero]
  change (((z * q₀ ^ (-2 : ℤ)) ^ r : ℂˣ) : ℂ) = (z : ℂ) ^ r * (q : ℂ) ^ (-r * 2)
  have hExp : (-2 : ℤ) * r = -r * 2 := by ring
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mul]
  change ((z : ℂ) * (q : ℂ) ^ (-2 : ℤ)) ^ r = _
  rw [mul_zpow, ← zpow_mul, hExp]

/-- A normalized smooth full-lattice fixed induced function is spherical in
the same convention as the stored Hecke sum. -/
theorem normalizedPrincipalSeries_spherical (σ : L →+* L)
    (hσv : ∀ x, Valued.v (σ x) = Valued.v x) (q : ℕ) (hq : q ≠ 0) (z : ℂˣ) :
    let P := upperTriangularUnitary σ 3
    let π := ofChar ((normalizedFirstDiagonalCharacter q hq z).comp
      (unitaryBorelDiagonal (σ := σ) (n := 3) 0))
    ∃ f : indSpace P π, f ∈ smoothPart (ind P π) ∧ (f : GU σ 3 → ℂ) 1 = 1 ∧
      IsSphericalU q (fun _ : Fin 1 ↦ (z : ℂ)) (f : GU σ 3 → ℂ) := by
  obtain ⟨f, hSmooth, hOne, hRight⟩ := rankThreePrincipalSeriesHasFullLatticeFixed σ hσv
    (normalizedFirstDiagonalCharacter q hq z) (normalizedFirstDiagonalCharacter_unramified q hq z)
  refine ⟨f, hSmooth, hOne, ?_⟩
  intro b g k hb hk
  rw [hRight k hk]
  let b' : upperTriangularUnitary σ 3 := ⟨b, hb⟩
  have hLeft := f.property b' g
  rw [ofChar_apply, MonoidHom.comp_apply, normalizedFirstDiagonalCharacter_borel] at hLeft
  exact hLeft

#print axioms normalizedFirstDiagonalCharacter_unramified
#print axioms normalizedFirstDiagonalCharacter_borel
#print axioms normalizedPrincipalSeries_spherical

end

end K124.UnitaryNeighbors
