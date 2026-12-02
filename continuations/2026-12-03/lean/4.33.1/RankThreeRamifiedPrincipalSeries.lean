import Development.AutomorphicSpectrum.Proofs.BlockDecomposition.UnitaryIwasawaBruhatDecomposition
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.AntiJMulApply
import Development.AutomorphicSpectrum.Proofs.BlockDecomposition.InducedFixedNonzero

namespace K124

open Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory.CompanionTheory.BruhatIw

noncomputable section

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

/-- The upper triangular subgroup of the antidiagonal unitary group. -/
def upperTriangularUnitary (σ : L →+* L) (n : ℕ) : Subgroup (GU σ n) where
  carrier := {g | IsBorelU g}
  one_mem' := by
    intro i j h
    change mat (1 : GU σ n) i j = 0
    rw [mat_one_apply, if_neg (ne_of_gt h)]
  mul_mem' := Formalism.UG.P.fSatake_borel_mul
  inv_mem' := by
    intro g hg i j h
    have hz : mat g j.rev i.rev = 0 := hg j.rev i.rev (Fin.rev_lt_rev.2 h)
    change mat g⁻¹ i j = 0
    rw [mat_inv_apply, hz, map_zero]

private theorem upperTriangularDiagonalMul {σ : L →+* L} {n : ℕ}
    (a b : upperTriangularUnitary σ n) (i : Fin n) :
    mat (a * b).val i i = mat a.val i i * mat b.val i i := by
  change mat (a.val * b.val) i i = _
  rw [mat_mul_apply]
  apply Finset.sum_eq_single i
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · have hz : mat a.val i j = 0 := a.property i j h
      rw [hz, zero_mul]
    · have hz : mat b.val j i = 0 := b.property j i h
      rw [hz, mul_zero]
  · simp

/-- Each diagonal coordinate of the upper triangular group is a unit
and gives a multiplicative coordinate of the Borel torus. -/
def unitaryBorelDiagonal {σ : L →+* L} {n : ℕ} (i : Fin n) :
    upperTriangularUnitary σ n →* Lˣ where
  toFun b :=
    ⟨mat b.val i i, mat (b⁻¹ : upperTriangularUnitary σ n).val i i,
      by rw [← upperTriangularDiagonalMul, mul_inv_cancel]; simp [mat_one_apply],
      by rw [← upperTriangularDiagonalMul, inv_mul_cancel]; simp [mat_one_apply]⟩
  map_one' := Units.ext (by simp [mat_one_apply])
  map_mul' a b := Units.ext (upperTriangularDiagonalMul a b i)

private theorem unitaryBorelDiagonalValuationOfIntegral {σ : L →+* L} {n : ℕ}
    (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (i : Fin n) (b : upperTriangularUnitary σ n) (hb : b.val ∈ KU σ n) :
    Valued.v (unitaryBorelDiagonal i b : L) = 1 := by
  let d := unitaryBorelDiagonal (σ := σ) i
  change Valued.v (d b : L) = 1
  have hUnit (c : upperTriangularUnitary σ n) (hc : c.val ∈ KU σ n) :
      Valued.v (d c : L) ≤ 1 :=
    (GlobalTheory.SatakeWeyl.mem_KU_iff hσv c.val).1 hc i i
  apply le_antisymm (hUnit b hb)
  have hInv := hUnit b⁻¹ ((KU σ n).inv_mem hb)
  rw [map_inv d, Units.val_inv_eq_inv_val, map_inv₀] at hInv
  exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff Valued.v).2
    (d b).ne_zero))).1 hInv

theorem isOpenFullUnitaryLatticeGroup {σ : L →+* L} {n : ℕ}
    (hσv : ∀ x, Valued.v (σ x) = Valued.v x) : IsOpen (KU σ n : Set (GU σ n)) := by
  have hEntry (i j : Fin n) : Continuous fun g : GU σ n => mat g i j :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  have hBall : IsOpen {x : L | Valued.v x ≤ 1} := by
    convert Valued.isOpen_integer (Γ₀ := WithZero (Multiplicative ℤ)) L using 1
    ext x
    exact (Valuation.mem_integer_iff (Valued.v : Valuation L (WithZero (Multiplicative ℤ))) x).symm
  have hSet : (KU σ n : Set (GU σ n)) =
      ⋂ i : Fin n, ⋂ j : Fin n, (fun g : GU σ n => mat g i j) ⁻¹' {x : L | Valued.v x ≤ 1} := by
    ext g
    simp only [SetLike.mem_coe, GlobalTheory.SatakeWeyl.mem_KU_iff hσv g,
      Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
    rfl
  rw [hSet]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => hBall.preimage (hEntry i j)

/-- An unramified first diagonal character, including an unramified
normalizing factor, induces a nonzero full-lattice fixed vector.
The middle norm-one character is trivial. -/
theorem rankThreePrincipalSeriesHasFullLatticeFixed
    (σ : L →+* L) (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (χ : Lˣ →* ℂˣ) (hχ : ∀ u : Lˣ, Valued.v (u : L) = 1 → χ u = 1) :
    let P := upperTriangularUnitary σ 3
    let π := ofChar (χ.comp (unitaryBorelDiagonal (σ := σ) (n := 3) 0))
    ∃ f : indSpace P π, f ∈ smoothPart (ind P π) ∧ (f : GU σ 3 → ℂ) 1 = 1 ∧
      ∀ k ∈ KU σ 3, ∀ g : GU σ 3, (f : GU σ 3 → ℂ) (g * k) = (f : GU σ 3 → ℂ) g := by
  let P := upperTriangularUnitary σ 3
  let π := ofChar (χ.comp (unitaryBorelDiagonal (σ := σ) (n := 3) 0))
  have hx (b : P) (hb : (b : GU σ 3) ∈ KU σ 3) : π b (1 : ℂ) = 1 := by
    change (ofChar (χ.comp (unitaryBorelDiagonal (σ := σ) (n := 3) 0))) b (1 : ℂ) = _
    rw [ofChar_apply, MonoidHom.comp_apply, hχ _ (unitaryBorelDiagonalValuationOfIntegral hσv 0 b hb)]
    simp
  let f := GlobalTheory.CompanionTheory.SmInd.bumpInd (K := KU σ 3) hx
  refine ⟨f, ?_, GlobalTheory.CompanionTheory.SmInd.bump_one hx, ?_⟩
  · exact mem_smoothPart_of_nhds
      (Filter.mem_of_superset ((isOpenFullUnitaryLatticeGroup hσv).mem_nhds (KU σ 3).one_mem)
        fun _ hk => GlobalTheory.CompanionTheory.SmInd.ind_bumpInd hx hk)
  · intro k hk g
    exact GlobalTheory.CompanionTheory.SmInd.bump_mul_right hx g hk

#print axioms isOpenFullUnitaryLatticeGroup
#print axioms rankThreePrincipalSeriesHasFullLatticeFixed

end

end K124
