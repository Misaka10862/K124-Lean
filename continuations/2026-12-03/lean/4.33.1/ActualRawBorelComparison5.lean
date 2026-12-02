import RankThreeRamifiedPrincipalSeries
import ActualLocalTorusCharacters5

/-!
# The original raw Borel and the original normalized Borel

This module moves the field-level `ActualBorel` block from Stage 4 to a
small dependency root. Public declaration names and proof bodies are
preserved. It uses the original subgroups, diagonal projection and torus
character; it introduces no alternative group or normalization.
-/

noncomputable section

namespace K124.UnitaryNeighbors

open Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LGrp GlobalTheory.SmGL
open GlobalTheory.SatakeWeyl

section ActualBorel

variable {L : Type} [Field L]
  [Valued L (WithZero (Multiplicative ℤ))]

/-- The raw full-lattice model and the original normalized induction use
the same upper triangular subgroup, presented by two definitions. -/
theorem upperTriangularUnitary_eq_borelU_Q (σ : L →+* L) (n : ℕ) :
    upperTriangularUnitary σ n = (borelU σ n).Q := by
  ext g
  exact (mem_borelU_Q σ n g).symm

/-- The actual subgroup comparison is the identity on unitary matrices. -/
def upperTriangularUnitaryBorelEquiv (σ : L →+* L) (n : ℕ) :
    upperTriangularUnitary σ n ≃ₜ* (borelU σ n).Q where
  toMulEquiv :=
    { toFun := fun b => ⟨b.val, (mem_borelU_Q σ n b.val).2 b.property⟩
      invFun := fun b => ⟨b.val, (mem_borelU_Q σ n b.val).1 b.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

@[simp]
theorem upperTriangularUnitaryBorelEquiv_coe
    (σ : L →+* L) (n : ℕ) (b : upperTriangularUnitary σ n) :
    (upperTriangularUnitaryBorelEquiv σ n b : GU σ n) = b.val := rfl

@[simp]
theorem upperTriangularUnitaryBorelEquiv_symm_coe
    (σ : L →+* L) (n : ℕ) (b : (borelU σ n).Q) :
    ((upperTriangularUnitaryBorelEquiv σ n).symm b : GU σ n) = b.val := rfl

/-- The original Levi projection reads the same actual diagonal unit as
`unitaryBorelDiagonal`, including the chosen inverse. -/
@[simp]
theorem borelU_p_upperTriangular_diagonal
    (σ : L →+* L) (n : ℕ) (b : upperTriangularUnitary σ n) (i : Fin n) :
    ((borelU σ n).p (upperTriangularUnitaryBorelEquiv σ n b)).val i =
      unitaryBorelDiagonal i b := by
  apply Units.ext
  rfl

@[simp]
theorem unitaryBorelDiagonal_borelU
    (σ : L →+* L) (n : ℕ) (b : (borelU σ n).Q) (i : Fin n) :
    unitaryBorelDiagonal i ((upperTriangularUnitaryBorelEquiv σ n).symm b) =
      ((borelU σ n).p b).val i := by
  apply Units.ext
  rfl

/-- This is the original `psU` torus character evaluated at its original
Levi projection; no BC parameter is substituted as a three-term torus
character. -/
theorem rankThree_borelU_unrU_apply
    (σ : L →+* L) (z : ℂˣ) (b : upperTriangularUnitary σ 3) :
    unrU L (n := 3) (fun _ : Fin 1 => z)
        ((borelU σ 3).p (upperTriangularUnitaryBorelEquiv σ 3 b)).val =
      unrL L z (unitaryBorelDiagonal 0 b) := by
  rw [rankThree_unrU_first, borelU_p_upperTriangular_diagonal]

/-- Equality of actual inducing characters after the identity Borel
comparison, suitable for transporting the original induction law. -/
theorem rankThree_borelU_unrU_comp
    (σ : L →+* L) (z : ℂˣ) :
    (((unrU L (n := 3) (fun _ : Fin 1 => z)).comp
        (torusU σ 3).subtype).comp (borelU σ 3).p).comp
        (upperTriangularUnitaryBorelEquiv σ 3).toMulEquiv.toMonoidHom =
      (unrL L z).comp (unitaryBorelDiagonal (σ := σ) (n := 3) 0) := by
  apply MonoidHom.ext
  intro b
  exact rankThree_borelU_unrU_apply σ z b

/-- The original raw induced function obeys the induction law on the
original `borelU.Q`, with the actual original projection `p`. -/
theorem rawFirstPrincipalSeries_originalBorel_law
    (σ : L →+* L) (χ : Lˣ →* ℂˣ)
    (f : indSpace (upperTriangularUnitary σ 3)
      (ofChar (χ.comp (unitaryBorelDiagonal (σ := σ) (n := 3) 0))))
    (b : (borelU σ 3).Q) (g : GU σ 3) :
    (f : GU σ 3 → ℂ) ((b : GU σ 3) * g) =
      (χ (((borelU σ 3).p b).val 0) : ℂ) * (f : GU σ 3 → ℂ) g := by
  have h := f.property ((upperTriangularUnitaryBorelEquiv σ 3).symm b) g
  simpa only [ofChar_apply, MonoidHom.comp_apply,
    upperTriangularUnitaryBorelEquiv_symm_coe,
    unitaryBorelDiagonal_borelU] using h

/-- The middle diagonal of the actual rank-three Borel has norm one.
This follows from the unitary inverse identity, not from a parity
assumption on the residue field. -/
theorem unitaryBorel_middle_inverse
    (σ : L →+* L) (b : upperTriangularUnitary σ 3) :
    (((unitaryBorelDiagonal (σ := σ) (n := 3) 1 b)⁻¹ : Lˣ) : L) =
      σ (unitaryBorelDiagonal (σ := σ) (n := 3) 1 b : L) := by
  change mat (b.val⁻¹) (1 : Fin 3) (1 : Fin 3) =
    σ (mat b.val (1 : Fin 3) (1 : Fin 3))
  rw [mat_inv_apply]
  rfl

theorem unitaryBorel_middle_norm_one
    (σ : L →+* L) (b : upperTriangularUnitary σ 3) :
    (unitaryBorelDiagonal (σ := σ) (n := 3) 1 b : L) *
      σ (unitaryBorelDiagonal (σ := σ) (n := 3) 1 b : L) = 1 := by
  rw [← unitaryBorel_middle_inverse]
  exact (unitaryBorelDiagonal (σ := σ) (n := 3) 1 b).val_inv

/-- Every middle diagonal is a valuation unit, even for a Borel element
which is not in the compact subgroup. -/
theorem unitaryBorel_middle_valuation
    (σ : L →+* L) (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (b : upperTriangularUnitary σ 3) :
    Valued.v (unitaryBorelDiagonal (σ := σ) (n := 3) 1 b : L) = 1 := by
  let d := unitaryBorelDiagonal (σ := σ) (n := 3) 1 b
  have hInv : (Valued.v (d : L))⁻¹ = Valued.v (d : L) := by
    have h := congrArg (Valued.v : Valuation L (WithZero (Multiplicative ℤ)))
      (unitaryBorel_middle_inverse σ b)
    simpa only [Units.val_inv_eq_inv_val, map_inv₀, hσv] using h
  have hSq : Valued.v (d : L) ^ 2 = 1 := by
    calc
      Valued.v (d : L) ^ 2 = Valued.v (d : L) * Valued.v (d : L) := pow_two _
      _ = Valued.v (d : L) * Valued.v (σ (d : L)) := by rw [hσv]
      _ = Valued.v ((d : L) * σ (d : L)) := (map_mul _ _ _).symm
      _ = 1 := by rw [unitaryBorel_middle_norm_one, map_one]
  have hLe : Valued.v (d : L) ≤ 1 :=
    (pow_le_one_iff (by decide : (2 : ℕ) ≠ 0)).1 hSq.le
  have hInvLe : (Valued.v (d : L))⁻¹ ≤ 1 := by
    rw [hInv]
    exact hLe
  exact le_antisymm hLe
    ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff Valued.v).2
      d.ne_zero))).1 hInvLe)

theorem unitaryBorel_middle_unrL
    (σ : L →+* L) (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (z : ℂˣ) (b : upperTriangularUnitary σ 3) :
    unrL L z (unitaryBorelDiagonal (σ := σ) (n := 3) 1 b) = 1 :=
  unrL_trivial_on_units z _ (unitaryBorel_middle_valuation σ hσv b)

/-- The middle unramified factor is the trivial character on the entire
actual Borel, not just on its compact intersection. -/
theorem unitaryBorel_middle_unrL_comp
    (σ : L →+* L) (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (z : ℂˣ) :
    (unrL L z).comp (unitaryBorelDiagonal (σ := σ) (n := 3) 1) = 1 := by
  apply MonoidHom.ext
  intro b
  exact unitaryBorel_middle_unrL σ hσv z b

/-- The same calculation on the original `borelU` Levi projection. -/
theorem borelU_p_middle_unrL
    (σ : L →+* L) (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (z : ℂˣ) (b : (borelU σ 3).Q) :
    unrL L z (((borelU σ 3).p b).val 1) = 1 := by
  rw [← unitaryBorelDiagonal_borelU]
  exact unitaryBorel_middle_unrL σ hσv z _

/-- The same norm-one identity on the original torus type used in the
modulus computation. -/
theorem torusU_middle_norm_one
    (σ : L →+* L) (t : torusU σ 3) :
    (t.val 1 : L) * σ (t.val 1 : L) = 1 := by
  let b := (upperTriangularUnitaryBorelEquiv σ 3).symm ((borelU σ 3).sQ t)
  have hd : unitaryBorelDiagonal (σ := σ) (n := 3) 1 b = t.val 1 := by
    change unitaryBorelDiagonal 1
      ((upperTriangularUnitaryBorelEquiv σ 3).symm ((borelU σ 3).sQ t)) = _
    rw [unitaryBorelDiagonal_borelU]
    exact congrArg (fun q : torusU σ 3 => q.val 1) ((borelU σ 3).p_s t)
  simpa only [hd] using unitaryBorel_middle_norm_one σ b

theorem torusU_middle_valuation
    (σ : L →+* L) (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (t : torusU σ 3) : Valued.v (t.val 1 : L) = 1 := by
  let b := (upperTriangularUnitaryBorelEquiv σ 3).symm ((borelU σ 3).sQ t)
  have hd : unitaryBorelDiagonal (σ := σ) (n := 3) 1 b = t.val 1 := by
    change unitaryBorelDiagonal 1
      ((upperTriangularUnitaryBorelEquiv σ 3).symm ((borelU σ 3).sQ t)) = _
    rw [unitaryBorelDiagonal_borelU]
    exact congrArg (fun q : torusU σ 3 => q.val 1) ((borelU σ 3).p_s t)
  simpa only [hd] using unitaryBorel_middle_valuation σ hσv b

end ActualBorel

#print axioms upperTriangularUnitaryBorelEquiv
#print axioms borelU_p_upperTriangular_diagonal
#print axioms rankThree_borelU_unrU_apply
#print axioms rawFirstPrincipalSeries_originalBorel_law
#print axioms unitaryBorel_middle_norm_one
#print axioms unitaryBorel_middle_valuation
#print axioms borelU_p_middle_unrL

end K124.UnitaryNeighbors
