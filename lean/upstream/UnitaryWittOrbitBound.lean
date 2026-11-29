import UnitaryWittProbeConjugation
import WittIntegralCosetCriterion
import HermitianIsotropicLineCharts
import UnitaryHeckeCosetCoverage

/-! An upper bound on the first rank-three Witt neighbor double coset. -/

namespace K124.UnitaryNeighbors

open Matrix Formalism.UG WittPrimitiveIsotropicColumns
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private theorem orbitQuotient_bijective {G : Type*} [Group G]
    (H : Subgroup G) (a : G) :
    let f : Quotient (WittNeighborCosetCount.rightKCosetRel H a) →
        HeckeCosets H a := Quotient.lift
      (fun (k : H) => ⟨(k.val * a : G), k.val * a, DoubleCoset.mem_doubleCoset.mpr
        ⟨k.val, k.property, 1, H.one_mem, by rw [mul_one]⟩, rfl⟩)
      (fun _ _ h => Subtype.ext (Quotient.sound h))
    Function.Bijective f := by
  dsimp only
  constructor
  · intro z w
    refine Quotient.inductionOn₂ z w ?_
    intro u v h
    apply Quotient.sound
    change QuotientGroup.leftRel H (u.val * a) (v.val * a)
    exact Quotient.exact (congrArg (fun x : HeckeCosets H a => x.val) h)
  · rintro ⟨z, g, hg, rfl⟩
    obtain ⟨l, hl, r, hr, heq⟩ := DoubleCoset.mem_doubleCoset.mp hg
    refine ⟨Quotient.mk _ ⟨l, hl⟩, Subtype.ext ?_⟩
    change ((l * a : G) : G ⧸ H) = (g : G ⧸ H)
    exact QuotientGroup.eq.mpr (by rw [heq, ← mul_assoc, inv_mul_cancel, one_mul]; exact hr)

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L}

local notation "O" => Valuation.valuationSubring
  (Valued.v : Valuation L (WithZero (Multiplicative ℤ)))
local notation "mat" => GlobalTheory.SatakeWeyl.mat

private theorem exists_integralWittLift (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (σO : O ≃+* O) (hσO : ∀ x : O, (σO x : L) = σ (x : L)) (k : KU σ 3) :
    ∃ A : WittUnitary σO, bc (intL L).subtype A.1 = k.val.val := by
  let ρ := (intL L).subtype
  let g : GU σ 3 := k.val
  have hg := (GlobalTheory.SatakeWeyl.mem_KU_iff hσv g).mp k.property
  have hi := (GlobalTheory.SatakeWeyl.mem_KU_iff hσv g⁻¹).mp (inv_mem k.property)
  let M : Mat O := Matrix.of fun i j => ⟨mat g i j, hg i j⟩
  let N : Mat O := Matrix.of fun i j => ⟨mat g⁻¹ i j, hi i j⟩
  have hM : ρ.mapMatrix M = mat g := rfl
  have hN : ρ.mapMatrix N = mat g⁻¹ := rfl
  have hinj : Function.Injective (ρ.mapMatrix : Mat O →+* Mat L) := by
    intro X Y h
    exact Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  have hMN : M * N = 1 := by
    apply hinj
    rw [map_mul, hM, hN, map_one]
    exact g.val.val_inv
  let A : GL (Fin 3) O := ⟨M, N, hMN, mul_eq_one_comm.mp hMN⟩
  have hJ : ρ.mapMatrix (WittPrimitiveIsotropicColumns.J : Mat O) = antiJ L 3 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [WittPrimitiveIsotropicColumns.J, antiJ, ρ]
  have hT : ρ.mapMatrix (M.map σO).transpose = cT σ (mat g) := by
    ext i j : 1
    exact hσO (M j i)
  have hGram : WittPrimitiveIsotropicColumns.gram σO A.val = WittPrimitiveIsotropicColumns.J := by
    apply hinj
    change ρ.mapMatrix ((M.map σO).transpose * WittPrimitiveIsotropicColumns.J * M) = _
    rw [map_mul, map_mul, hT, hJ, hM]
    exact g.property
  exact ⟨⟨A, hGram⟩, Units.ext hM⟩

/-- The residue line and trace-zero label bound the actual local right quotient. -/
theorem wittNeighborHeckeCosets_le (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (σO : O ≃+* O) (hσO : ∀ x : O, (σO x : L) = σ (x : L))
    (hinv : Function.Involutive σO) (π : O) (hπ0 : (π : L) ≠ 0) (hσπ : σ (π : L) = π)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span ({π} : Set O))
    (q : ℕ) (hq : q ≠ 0) (hfrob : ∀ x : Residue O, residueConjugation σO x = x ^ q)
    (hLineCard : Nat.card (HermitianIsotropicLineCharts.IsotropicLine q (Residue O)) = q ^ 3 + 1)
    (hTraceCard : Nat.card (WittNeighborCosetCount.TraceZero (residueConjugation σO)) = q) :
    let a := Witt.wittNeighborStep (π : L) hπ0 hσπ
    Finite (HeckeCosets (KU σ 3) a) ∧ Nat.card (HeckeCosets (KU σ 3) a) ≤ q * (q ^ 3 + 1) := by
  let a := Witt.wittNeighborStep (π : L) hπ0 hσπ
  let K := KU σ 3
  let s := WittNeighborCosetCount.rightKCosetRel K a
  let ρ := (intL L).subtype
  let red := IsLocalRing.residue O
  let τ := residueConjugation σO
  let A (x : K) := (exists_integralWittLift hσv σO hσO x).choose
  have hA (x : K) : bc ρ (A x).1 = x.val.val :=
    (exists_integralWittLift hσv σO hσO x).choose_spec
  have hπ : σO π = π := Subtype.ext ((hσO π).trans hσπ)
  have hπO : π ≠ 0 := fun h => hπ0 (by rw [h]; rfl)
  have hker := residue_eq_zero_iff_pi_dvd π hmax
  let rLine (x : K) := realizedLine (A x)
  let base := reference (sigma := σO)
  let delta (x : K) := correction π hmax (A x)
  have hShift (x : K) :
      WittNeighborCosetCount.shift (base (rLine x)) π (delta x) = normalizedColumn (A x) :=
    (normalizedColumn_eq_reference_add_pi_correction π hmax (A x)).symm
  have hIsotropic (x : K) : WittNeighborCosetCount.herm σO
      (WittNeighborCosetCount.shift (base (rLine x)) π (delta x))
      (WittNeighborCosetCount.shift (base (rLine x)) π (delta x)) = 0 := by
    rw [hShift]
    exact normalizedColumn_isotropic (A x)
  have hSameLine (x y : K) : rLine x = rLine y ↔ line (A x) = line (A y) :=
    ⟨fun h => congrArg (fun t : RealizedLine σO => t.val) h, fun h => Subtype.ext h⟩
  have hRel (x y : K) : s x y ↔ rLine x = rLine y ∧ π ^ 2 ∣ WittNeighborCosetCount.herm σO
      (WittNeighborCosetCount.shift (base (rLine x)) π (delta x))
      (WittNeighborCosetCount.shift (base (rLine y)) π (delta y)) := by
    let X := (A x).1⁻¹ * (A y).1
    have hX : bc ρ X = ((x.val : GU σ 3)⁻¹ * y.val).val := by
      change bc ρ ((A x).1⁻¹ * (A y).1) = _
      rw [map_mul, map_inv, hA, hA] <;> rfl
    rw [WittNeighborCosetCount.rightKCosetRel_iff, hShift, hShift, hSameLine]
    exact (wittStepConjugate_mem_level_iff hσv π hπ0 hσπ _ X hX).trans
      (WittIntegralCosetCriterion.threeDivisibilities_iff π hπ hmax (A x) (A y))
  let P := HermitianIsotropicLineCharts.IsotropicLine q (Residue O)
  let T := WittNeighborCosetCount.TraceZero τ
  let label (x : K) : P × T :=
    (⟨line (A x), reducedColumn (A x), reducedColumn_ne_zero (A x), rfl,
      reducedColumn_frobenius_isotropic q hfrob (A x)⟩,
      ⟨red (WittNeighborCosetCount.herm σO (base (rLine x)) (delta x)),
        WittNeighborCosetCount.residue_label_trace_zero σO hinv π hπO hπ red τ
          (fun z => (residueConjugation_residue σO z).symm) ((hker π).2 (dvd_refl π))
          (base (rLine x)) (delta x) (reference_isotropic _) (hIsotropic x)⟩)
  have hLabel (x y : K) : s x y ↔ label x = label y := by
    rw [hRel, WittNeighborCosetCount.line_and_label_iff σO π hπO hπ red hker
      rLine base delta (fun l => reference_isotropic l) hIsotropic]
    constructor
    · rintro ⟨hl, ht⟩
      exact Prod.ext (Subtype.ext ((hSameLine x y).mp hl)) (Subtype.ext ht)
    · intro h
      exact ⟨(hSameLine x y).mpr (congrArg (fun z : P × T => z.1.val) h),
        congrArg (fun z : P × T => z.2.val) h⟩
  letI : Finite P := Nat.finite_of_card_ne_zero (by rw [hLineCard]; exact Nat.succ_ne_zero _)
  letI : Finite T := Nat.finite_of_card_ne_zero (by rwa [hTraceCard])
  obtain ⟨hFinite, hBound⟩ := WittNeighborCosetCount.finite_quotient_bound s label
      (fun x y => (hLabel x y).mp) (fun x y => (hLabel x y).mpr) q hLineCard hTraceCard
  let e : Quotient s ≃ HeckeCosets K a :=
    Equiv.ofBijective _ (orbitQuotient_bijective K a)
  letI : Finite (Quotient s) := hFinite
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← Nat.card_congr e]
  exact hBound

#print axioms wittNeighborHeckeCosets_le

end

end K124.UnitaryNeighbors
