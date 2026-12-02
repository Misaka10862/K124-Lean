import ActualRankThreeUnitaryModulus
import Formalism.ConjugateSelfDual.Statement
import GroundTheory.GlobalFields.LocalFieldAtPlace

/-! Original Stage3 local characters and parameter formulas, moved with their
public names. No global cusp is selected and no occurrence is assumed. -/
noncomputable section
namespace K124.UnitaryNeighbors
open NumberField IsDedekindDomain Formalism.UG Formalism.ConjugateSelfDual
open GlobalTheory.LGrp
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

/-- Rank three has one independent unitary torus coordinate in the actual
upstream normalized principal-series model. -/
theorem rankThree_unrU_first (z : ℂˣ) (t : Fin 3 → Lˣ) :
    unrU L (n := 3) (fun _ : Fin 1 => z) t = unrL L z (t 0) := by
  rw [unrU_apply, unrL_apply]
  simp

/-- The existing `unrL` is trivial on valuation-zero units. -/
theorem unrL_trivial_on_units (z : ℂˣ) (u : Lˣ)
    (hu : Valued.v (u : L) = 1) : unrL L z u = 1 := by
  simp [unrL_apply, GlobalTheory.LGrp.ordL_eq, hu]

/-- The actual valued involution fixes the unramified torus character.
This does not silently assume that it fixes a chosen uniformizer. -/
theorem unrL_conjugation_fixed (σ : L →+* L)
    (hσv : ∀ x : L, Valued.v (σ x) = Valued.v x)
    (z : ℂˣ) (u : Lˣ) :
    unrL L z (Units.map σ.toMonoidHom u) = unrL L z u := by
  rw [unrL_apply, unrL_apply]
  change z ^ ordL (σ (u : L)) = z ^ ordL (u : L)
  rw [GlobalTheory.LGrp.ordL_eq, GlobalTheory.LGrp.ordL_eq, hσv]

theorem unrL_at_uniformizer (z : ℂˣ) (u : Lˣ)
    (hu : ordL (u : L) = 1) : unrL L z u = z := by
  rw [unrL_apply, hu, zpow_one]

/-- The pinned base-change parameter has the reciprocal triple, with
neither a square on `z` nor a residue-field factor attached to `z`. -/
theorem rankThree_bcParam (z : ℂˣ) :
    bcParam 3 (fun _ : Fin 1 => z) = ({z, 1, z⁻¹} : Multiset ℂˣ) := by
  simp [bcParam]
  exact Multiset.cons_swap _ _ 0

/-- A concrete unramified character scaled by the residue size of the
extension field.  This actual character can be used in the already proved
raw induction model.  Identifying that model with `psU` still requires the
ramified `deltaHalf` equality stated in the audit note. -/
def residueScaledFirstCharacter {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (z : ℂˣ) : (w.adicCompletion K)ˣ →* ℂˣ :=
  unrL (w.adicCompletion K)
    (z * (Units.mk0 (normV w : ℂ) (Nat.cast_ne_zero.mpr
      (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w)).ne'))⁻¹)

theorem residueScaledFirstCharacter_unramified
    {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (z : ℂˣ) (u : (w.adicCompletion K)ˣ)
    (hu : Valued.v (u : w.adicCompletion K) = 1) :
    residueScaledFirstCharacter w z u = 1 :=
  unrL_trivial_on_units _ u hu

/-- The exact first-coordinate value uses `normV w`, rather than the
inert-place convention with a squared rational residue size. -/
theorem residueScaledFirstCharacter_uniformizer
    {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (z : ℂˣ) (u : (w.adicCompletion K)ˣ)
    (hu : ordL (u : w.adicCompletion K) = 1) :
    (residueScaledFirstCharacter w z u : ℂ) = (z : ℂ) / (normV w : ℂ) := by
  rw [residueScaledFirstCharacter, unrL_at_uniformizer _ u hu]
  simp [div_eq_mul_inv]

#print axioms residueScaledFirstCharacter
#print axioms rankThree_bcParam
#print axioms residueScaledFirstCharacter_unramified
#print axioms residueScaledFirstCharacter_uniformizer
end K124.UnitaryNeighbors
