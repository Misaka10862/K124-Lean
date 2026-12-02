import CyclotomicDeckSheafScalars
open CategoryTheory AlgebraicGeometry Opposite Stacks.EtaleCohomology
noncomputable section
namespace K124
open private S from CyclotomicDeckSheafScalars
open private unitLiftConstIso from CyclotomicCoverTensorPowers

private def rootUnitIso (n : ℕ) [Fact (n+1).Prime] :
    etaleConstantSheaf (integralRootCover (n+1)) (ZMod (n+1)) ≅ etaleTateSheaf (integralRootCover (n+1)) (n+1) 0 :=
  (S _).mapIso (unitLiftConstIso _ (n+1)).symm

private def fromUnitIso (n : ℕ) [Fact (n+1).Prime] (k : ℕ) :
    etaleTateSheaf (integralRootCover (n+1)) (n+1) 0 ≅ etaleTateSheaf (integralRootCover (n+1)) (n+1) k :=
  (rootUnitIso n).symm ≪≫ primeCoverConstantIsoTate (n+1) k

private theorem fromUnitIso_hom (n : ℕ) [Fact (n+1).Prime] (k : ℕ) :
    (fromUnitIso n k).hom = primeCoverTensorFromUnit n k := by
  change (rootUnitIso n).inv ≫ (rootUnitIso n).hom ≫ _ = _
  exact (rootUnitIso n).inv_hom_id_assoc (primeCoverTensorFromUnit n k)

/-- The residue scalar for comparing weight k and weight one. -/
def cyclotomicKummerScalar (ℓ : ℕ) (u : (ZMod ℓ)ˣ) (k : ℕ) : ℕ :=
  ((u * (u ^ k)⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ).val

private theorem scalarModEq (ℓ : ℕ) [NeZero ℓ] (u : (ZMod ℓ)ˣ) (k : ℕ) :
    cyclotomicKummerScalar ℓ u k * ((u : ZMod ℓ)^k).val ≡ (u : ZMod ℓ).val [MOD ℓ] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simp only [cyclotomicKummerScalar, Nat.cast_mul, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val]
  change (((u * (u ^ k)⁻¹) * u^k : (ZMod ℓ)ˣ) : ZMod ℓ) = (u : ZMod ℓ)
  rw [mul_assoc, inv_mul_cancel, mul_one]

private theorem divide_weights {C : Type*} [Category C] [Preadditive C] (D : C ⥤ C)
    {O P Q : C} (p : O ≅ P) (q : O ≅ Q) (r₀ : D.obj O ⟶ O) (rP : D.obj P ⟶ P) (rQ : D.obj Q ⟶ Q)
    (ℓ a b c : ℕ) (hℓ : ℓ • 𝟙 Q = 0) (hc : c * a ≡ b [MOD ℓ])
    (hp : D.map p.hom ≫ rP = a • (r₀ ≫ p.hom))
    (hq : D.map q.hom ≫ rQ = b • (r₀ ≫ q.hom)) :
    D.map (p.inv ≫ q.hom) ≫ rQ = c • (rP ≫ p.inv ≫ q.hom) := by
  have hk : ℓ • (r₀ ≫ q.hom) = 0 := by
    calc
      _ = (r₀ ≫ q.hom) ≫ (ℓ • 𝟙 Q) := by rw [Preadditive.comp_nsmul, Category.comp_id]
      _ = _ := by rw [hℓ, Limits.comp_zero]
  have hs : (c * a) • (r₀ ≫ q.hom) = b • (r₀ ≫ q.hom) := by
    rw [nsmul_eq_mod_nsmul _ hk, nsmul_eq_mod_nsmul b hk, show (c*a)%ℓ=b%ℓ from hc]
  rw [← cancel_epi (D.map p.hom), Functor.map_comp, ← Category.assoc (D.map p.hom),
    ← Functor.map_comp_assoc, p.hom_inv_id, D.map_id, Category.id_comp,
    hq, Preadditive.comp_nsmul, ← Category.assoc (D.map p.hom), hp, Preadditive.nsmul_comp,
    Category.assoc, Iso.hom_inv_id_assoc, smul_smul, hs]

private def comparedTateOneKummer (ℓ : ℕ) [Fact ℓ.Prime] :
    etaleTateSheaf (integralRootCover ℓ) ℓ 1 ≅ Stacks.Kummer.rootsOfUnitySheaf.{0,0} (integralRootCover ℓ) ℓ :=
  (primeCoverConstantIsoTate ℓ 1).symm ≪≫ primeCoverConstantIsoKummerRoots ℓ

/-- Transport of the degree-one geometric inverse-image isomorphism to the
ordinary Kummer sheaf using the canonical cyclotomic root on the cover. -/
def cyclotomicKummerDeckMap (ℓ : ℕ) [Fact ℓ.Prime] (u : (ZMod ℓ)ˣ) :
    (smallEtalePullbackAb (primeCyclotomicDeck ℓ u).hom).obj
      (Stacks.Kummer.rootsOfUnitySheaf.{0,0} (integralRootCover ℓ) ℓ) ⟶
        Stacks.Kummer.rootsOfUnitySheaf.{0,0} (integralRootCover ℓ) ℓ :=
  let d := (primeCyclotomicDeck ℓ u).hom
  let c := comparedTateOneKummer ℓ
  (smallEtalePullbackAb d).map c.inv ≫ (etalePullbackTateSheafIso d ℓ 1).hom ≫ c.hom

/-- Coordinate change from degree k to the Kummer roots, using the specified
cyclotomic generator. -/
def coverTateIsoKummer (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    etaleTateSheaf (integralRootCover ℓ) ℓ k ≅ Stacks.Kummer.rootsOfUnitySheaf.{0,0} (integralRootCover ℓ) ℓ :=
  (primeCoverConstantIsoTate ℓ k).symm ≪≫ primeCoverConstantIsoKummerRoots ℓ

private theorem through_weights {C : Type*} [Category C] {Z O P Q G : C}
    (e : Z ≅ O) (p : Z ≅ P) (q : Z ≅ Q) (b : Z ≅ G) :
    (p.symm ≪≫ b).hom = ((e.symm ≪≫ p).inv ≫ (e.symm ≪≫ q).hom) ≫ (q.symm ≪≫ b).hom := by simp

private theorem transportSquare {C : Type*} [Category C] [Preadditive C] (D : C ⥤ C)
    {P Q G : C} (t : P ⟶ Q) (e : Q ≅ G) (rP : D.obj P ⟶ P) (rQ : D.obj Q ⟶ Q) (a : ℕ)
    (h : D.map t ≫ rQ = a • (rP ≫ t)) :
    D.map (t ≫ e.hom) ≫ (D.map e.inv ≫ rQ ≫ e.hom) = a • (rP ≫ t ≫ e.hom) := by
  have he : D.map e.hom ≫ D.map e.inv = 𝟙 _ := by rw [← D.map_comp, e.hom_inv_id, D.map_id]
  rw [D.map_comp, Category.assoc, ← Category.assoc (D.map e.hom) (D.map e.inv), he, Category.id_comp,
    ← Category.assoc (D.map t), h, Preadditive.nsmul_comp, Category.assoc]

/-- The actual square over the covering scheme has scalar u^(1-k), with the
automorphism given by the hom of the original scheme deck isomorphism. -/
theorem primeDeck_kummer_square (ℓ : ℕ) [Fact ℓ.Prime] (u : (ZMod ℓ)ˣ) (k : ℕ) :
    let d := (primeCyclotomicDeck ℓ u).hom
    (smallEtalePullbackAb d).map (coverTateIsoKummer ℓ k).hom ≫ cyclotomicKummerDeckMap ℓ u =
      cyclotomicKummerScalar ℓ u k • ((etalePullbackTateSheafIso d ℓ k).hom ≫ (coverTateIsoKummer ℓ k).hom) := by
  cases ℓ with
  | zero => exact False.elim ((Fact.out : Nat.Prime 0).ne_zero rfl)
  | succ n =>
    let ℓ := n+1
    let d := (primeCyclotomicDeck ℓ u).hom
    let D := smallEtalePullbackAb d
    let r (j : ℕ) := (etalePullbackTateSheafIso d ℓ j).hom
    let p := fromUnitIso n k
    let q := fromUnitIso n 1
    let b := comparedTateOneKummer ℓ
    have hp : D.map p.hom ≫ r k = ((u : ZMod ℓ)^k).val • (r 0 ≫ p.hom) := by
      dsimp only [p]
      rw [fromUnitIso_hom]
      exact primeDeck_tensorGenerator_sheaf n u k
    have hq : D.map q.hom ≫ r 1 = (u : ZMod ℓ).val • (r 0 ≫ q.hom) := by
      dsimp only [q]
      rw [fromUnitIso_hom]
      simpa only [pow_one] using primeDeck_tensorGenerator_sheaf n u 1
    have hcmp : (coverTateIsoKummer ℓ k).hom = (p.inv ≫ q.hom) ≫ b.hom :=
      through_weights (rootUnitIso n) (primeCoverConstantIsoTate ℓ k) (primeCoverConstantIsoTate ℓ 1) (primeCoverConstantIsoKummerRoots ℓ)
    have h := divide_weights D p q (r 0) (r k) (r 1) ℓ _ _ _ (etaleTateSheaf_nsmul_id _ ℓ 1)
      (scalarModEq ℓ u k) hp hq
    change D.map (coverTateIsoKummer ℓ k).hom ≫ (D.map b.inv ≫ r 1 ≫ b.hom) =
      _ • (r k ≫ (coverTateIsoKummer ℓ k).hom)
    rw [hcmp]
    exact transportSquare D (p.inv ≫ q.hom) b (r k) (r 1) _ h

#print axioms primeDeck_kummer_square

end K124
end
