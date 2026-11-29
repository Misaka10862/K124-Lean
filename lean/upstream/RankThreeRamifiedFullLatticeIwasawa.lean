import RankThreeRamifiedLatticeBasis
import Development.AutomorphicSpectrum.Proofs.BlockDecomposition.UnitaryIwasawaBruhatDecomposition
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.AntiJMulApply

namespace K124

open Matrix Formalism.UG

noncomputable section

/-- The antidiagonal unitary group has a full integral Iwasawa
decomposition for any valuation-preserving involution. -/
theorem unitaryIwasawaWithFullIntegralGroup {L : Type} [Field L]
    [Valued L (WithZero (Multiplicative ℤ))] (σ : L →+* L)
    (hσ : ∀ x, σ (σ x) = x) (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (n : ℕ) (g : GU σ n) : ∃ b k : GU σ n, IsBorelU b ∧ k ∈ KU σ n ∧ g = b * k := by
  obtain ⟨b, w, i, π, hb, hw, hi, hg⟩ :=
    GlobalTheory.CompanionTheory.BruhatIw.bruhat_iwasawa L σ n hσ hσv g
  have hwK : w ∈ KU σ n := (GlobalTheory.SatakeWeyl.mem_KU_iff hσv w).2 fun a c => by
    change Valued.v (((w : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a c) ≤ 1
    rw [hw a c]
    split_ifs <;> simp
  have hiK : i ∈ KU σ n := (GlobalTheory.SatakeWeyl.mem_KU_iff hσv i).2
    ((GlobalTheory.CompanionTheory.SatPow.mem_iwU_iff hσv i).mp hi).1
  exact ⟨b, w * i, hb, (KU σ n).mul_mem hwK hiK, by simpa only [mul_assoc] using hg⟩

def integralConjugation {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
    (σ : L →+* L) (hσv : ∀ x, Valued.v (σ x) = Valued.v x) : (intL L) →+* (intL L) :=
  (σ.comp (intL L).subtype).codRestrict (intL L) fun x => by
    change Valued.v (σ (x : L)) ≤ 1
    rw [hσv]
    exact x.property

private theorem frameGramOverField {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
    (σ : L →+* L) (hσv : ∀ x, Valued.v (σ x) = Valued.v x) (T : GL (Fin 3) (intL L))
    (hGram : cT (integralConjugation σ hσv) T.val * T.val = -antiHermitianGram3 (intL L)) :
    cT σ (bc (intL L).subtype T).val * (bc (intL L).subtype T).val = -antiJ L 3 := by
  let f := (intL L).subtype
  have hc : (cT (integralConjugation σ hσv) T.val).map f = cT σ (T.val.map f) := rfl
  have hJ : (antiHermitianGram3 (intL L)).map f = antiJ L 3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [antiHermitianGram3, antiJ, f]
  have he := congrArg (fun A : Matrix (Fin 3) (Fin 3) (intL L) => A.map f) hGram
  rw [Matrix.map_mul, hc, Matrix.map_neg f (map_neg f), hJ] at he
  exact he

private theorem inverseGramChange {L : Type} [Field L] {n : ℕ}
    (σ : L →+* L) (T : GL (Fin n) L) (J J' : Matrix (Fin n) (Fin n) L)
    (hJ : cT σ T.val * J * T.val = J') : cT σ T.inv * J' * T.inv = J := by
  have hI : cT σ T.inv * cT σ T.val = 1 := by
    rw [← cT_mul, T.val_inv, cT_one]
  rw [← hJ]
  calc
    _ = (cT σ T.inv * cT σ T.val) * J * (T.val * T.inv) := by simp only [Matrix.mul_assoc]
    _ = J := by rw [hI, T.val_inv, Matrix.one_mul, Matrix.mul_one]

private theorem conjMemUnitaryOfGram {L : Type} [Field L] {n : ℕ}
    (σ : L →+* L) (T : GL (Fin n) L) (J J' : Matrix (Fin n) (Fin n) L)
    (hJ : cT σ T.val * J * T.val = J') (X : GL (Fin n) L) (hX : X ∈ UJ σ J') :
    T * X * T⁻¹ ∈ UJ σ J := by
  change cT σ X.val * J' * X.val = J' at hX
  change cT σ (T.val * X.val * T.inv) * J * (T.val * X.val * T.inv) = J
  simp only [cT_mul]
  calc
    _ = cT σ T.inv * (cT σ X.val * (cT σ T.val * J * T.val) * X.val) * T.inv := by
      simp only [Matrix.mul_assoc]
    _ = J := by rw [hJ, hX, inverseGramChange σ T J J' hJ]

private def unitaryGramChange {L : Type} [Field L] {n : ℕ}
    (σ : L →+* L) (T : GL (Fin n) L) (J J' : Matrix (Fin n) (Fin n) L)
    (hJ : cT σ T.val * J * T.val = J') : UJ σ J' ≃* UJ σ J where
  toFun x := ⟨T * x.val * T⁻¹, conjMemUnitaryOfGram σ T J J' hJ x.val x.property⟩
  invFun x := ⟨T⁻¹ * x.val * T, by
    simpa only [inv_inv] using
      conjMemUnitaryOfGram σ T⁻¹ J' J (inverseGramChange σ T J J' hJ) x.val x.property⟩
  left_inv x := Subtype.ext <| by group
  right_inv x := Subtype.ext <| by group
  map_mul' x y := Subtype.ext <| by
    change T * (x.val * y.val) * T⁻¹ = (T * x.val * T⁻¹) * (T * y.val * T⁻¹)
    group

private theorem negGramMemIff {L : Type} [Field L] {n : ℕ} (σ : L →+* L)
    (J : Matrix (Fin n) (Fin n) L) (g : GL (Fin n) L) :
    g ∈ UJ σ (-J) ↔ g ∈ UJ σ J := by
  change cT σ g.val * (-J) * g.val = -J ↔ cT σ g.val * J * g.val = J
  rw [Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- Transport the integral Iwasawa decomposition to the standard
Hermitian lattice, with the full lattice stabilizer on the right. -/
theorem standardUnitaryIwasawaOfIntegralAntidiagonalBasis3
    {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
    (σ : L →+* L) (hσ : ∀ x, σ (σ x) = x) (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (T : GL (Fin 3) (intL L))
    (hGram : cT (integralConjugation σ hσv) T.val * T.val = -antiHermitianGram3 (intL L))
    (g : UJ σ (1 : Matrix (Fin 3) (Fin 3) L)) :
    ∃ (b : GU σ 3) (k : GL (Fin 3) L), IsBorelU b ∧
      k ∈ intPts (intL L).subtype (UJ σ (1 : Matrix (Fin 3) (Fin 3) L)) ∧
      g.val = (bc (intL L).subtype T) * b.val * (bc (intL L).subtype T)⁻¹ * k := by
  let S := bc (intL L).subtype T
  have hS : cT σ S.val * (1 : Matrix (Fin 3) (Fin 3) L) * S.val = -antiJ L 3 := by
    simpa only [Matrix.mul_one] using frameGramOverField σ hσv T hGram
  let e := unitaryGramChange σ S 1 (-antiJ L 3) hS
  let x : GU σ 3 := ⟨(e.symm g).val, (negGramMemIff σ _ _).1 (e.symm g).property⟩
  obtain ⟨b, k, hb, hk, hbk⟩ := unitaryIwasawaWithFullIntegralGroup σ hσ hσv 3 x
  let b' : UJ σ (-antiJ L 3) := ⟨b.val, (negGramMemIff σ _ _).2 b.property⟩
  let k' : UJ σ (-antiJ L 3) := ⟨k.val, (negGramMemIff σ _ _).2 k.property⟩
  have hEq : e.symm g = b' * k' := Subtype.ext (congrArg (fun u : GU σ 3 => u.val) hbk)
  have hFact : g = e b' * e k' := by rw [← e.apply_symm_apply g, hEq, map_mul]
  have hKr : k.val ∈ (bc (n := Fin 3) (intL L).subtype).range := by
    change k.val ∈ GU σ 3 ⊓ (bc (n := Fin 3) (intL L).subtype).range at hk
    exact hk.2
  have hSr : S ∈ (bc (n := Fin 3) (intL L).subtype).range := ⟨T, rfl⟩
  have hKr' : (e k').val ∈ (bc (n := Fin 3) (intL L).subtype).range :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hSr hKr) (Subgroup.inv_mem _ hSr)
  exact ⟨b, (e k').val, hb, ⟨(e k').property, hKr'⟩, congrArg Subtype.val hFact⟩

/-- A fixed integral change of basis puts the Borel into upper triangular
form and gives Iwasawa decomposition with the full standard lattice group. -/
def StandardUnitaryFullLatticeIwasawa3
    {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] (σ : L →+* L) : Prop :=
  ∃ T : GL (Fin 3) (intL L), ∀ g : UJ σ (1 : Matrix (Fin 3) (Fin 3) L),
    ∃ (b : GU σ 3) (k : GL (Fin 3) L), IsBorelU b ∧
      k ∈ intPts (intL L).subtype (UJ σ (1 : Matrix (Fin 3) (Fin 3) L)) ∧
      g.val = (bc (intL L).subtype T) * b.val * (bc (intL L).subtype T)⁻¹ * k

/-- The integral Witt frame identifies the antidiagonal unitary group with
the unitary group of the standard rank-three form. -/
def standardUnitaryWittEquiv3 {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
    (σ : L →+* L) (hσv : ∀ x, Valued.v (σ x) = Valued.v x) (T : GL (Fin 3) (intL L))
    (hGram : cT (integralConjugation σ hσv) T.val * T.val = -antiHermitianGram3 (intL L)) :
    GU σ 3 ≃* UJ σ (1 : Matrix (Fin 3) (Fin 3) L) := by
  let S := bc (intL L).subtype T
  have hS : cT σ S.val * (1 : Matrix (Fin 3) (Fin 3) L) * S.val = -antiJ L 3 := by
    simpa only [Matrix.mul_one] using frameGramOverField σ hσv T hGram
  let e : GU σ 3 ≃* UJ σ (-antiJ L 3) :=
    { toFun := fun x => ⟨x.val, (negGramMemIff σ _ _).2 x.property⟩
      invFun := fun x => ⟨x.val, (negGramMemIff σ _ _).1 x.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  exact e.trans (unitaryGramChange σ S 1 (-antiJ L 3) hS)

theorem standardUnitaryWittEquiv3_val {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
    (σ : L →+* L) (hσv : ∀ x, Valued.v (σ x) = Valued.v x) (T : GL (Fin 3) (intL L))
    (hGram : cT (integralConjugation σ hσv) T.val * T.val = -antiHermitianGram3 (intL L))
    (g : GU σ 3) :
    (standardUnitaryWittEquiv3 σ hσv T hGram g).val =
      (bc (intL L).subtype T) * g.val * (bc (intL L).subtype T)⁻¹ := rfl

theorem standardUnitaryWittEquiv3_symm_val {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
    (σ : L →+* L) (hσv : ∀ x, Valued.v (σ x) = Valued.v x) (T : GL (Fin 3) (intL L))
    (hGram : cT (integralConjugation σ hσv) T.val * T.val = -antiHermitianGram3 (intL L))
    (g : UJ σ (1 : Matrix (Fin 3) (Fin 3) L)) :
    ((standardUnitaryWittEquiv3 σ hσv T hGram).symm g).val =
      (bc (intL L).subtype T)⁻¹ * g.val * (bc (intL L).subtype T) := rfl

#print axioms unitaryIwasawaWithFullIntegralGroup
#print axioms standardUnitaryIwasawaOfIntegralAntidiagonalBasis3
#print axioms standardUnitaryWittEquiv3
#print axioms standardUnitaryWittEquiv3_val
#print axioms standardUnitaryWittEquiv3_symm_val

end

end K124
