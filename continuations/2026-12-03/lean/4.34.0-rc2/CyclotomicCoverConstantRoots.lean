import CyclotomicEtaleCover
import EtaleRootsAbelian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootsOfUnityConstantOverRing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.InverseImage

noncomputable section
namespace K124
open AlgebraicGeometry CategoryTheory Opposite Polynomial

/-- Separation of the canonical cyclotomic root from all its nontrivial powers
over a ring in which the prime conductor is invertible. -/
theorem primeCyclotomicRoot_powers_separated {R : Type} [CommRing R]
    (ℓ : ℕ) [Fact ℓ.Prime] (hu : IsUnit (ℓ : R)) {i : ℕ} (hi : 0 < i) (hlt : i < ℓ) :
    IsUnit (1 - AdjoinRoot.root (cyclotomic ℓ R) ^ i) := by
  let ζ := AdjoinRoot.root (cyclotomic ℓ R)
  have hpow : ζ ^ ℓ = 1 := primeCyclotomicRoot_pow ℓ
  have hcop : i.Coprime ℓ := ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hi h))).symm
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime
    (x := ζ) (Nat.Coprime.of_dvd_right (orderOf_dvd_of_pow_eq_one hpow) hcop)
  have hd : ζ ^ i - 1 ∣ ζ - 1 := by
    simpa only [hk] using sub_one_dvd_pow_sub_one (ζ ^ i) k
  have hunit : IsUnit (ζ ^ i - 1) := isUnit_of_dvd_unit hd (primeCyclotomicRoot_sub_one_isUnit ℓ hu)
  simpa only [neg_sub] using hunit.neg

/-- The integral cyclotomic cover constructed from the prime-inverted integers. -/
abbrev integralRootCover (ℓ : ℕ) : Scheme.{0} :=
  Spec (.of (primeCyclotomicAlgebra (R := Localization.Away (ℓ : ℤ)) ℓ))

/-- A constant generator for the actual Kummer roots sheaf over the cyclotomic cover. -/
def primeCoverConstantIsoKummerRoots (ℓ : ℕ) [Fact ℓ.Prime] :
    Stacks.EtaleCohomology.etaleConstantSheaf (integralRootCover ℓ) (ZMod ℓ) ≅
      Stacks.Kummer.rootsOfUnitySheaf.{0,0} (integralRootCover ℓ) ℓ := by
  let R := Localization.Away (ℓ : ℤ)
  let A := primeCyclotomicAlgebra (R := R) ℓ
  have hu : IsUnit (ℓ : R) := isUnit_in_integerPrimeInvertedRing ℓ
  apply Stacks.Kummer.OverRing.rootsOfUnityConstantIso (𝟙 (Spec (.of A)))
    (primeCyclotomicRoot_pow (R := R) ℓ) (Fact.out : ℓ.Prime).ne_zero
  · exact fun _ hi hlt => primeCyclotomicRoot_powers_separated ℓ hu hi hlt
  · rw [← map_natCast (algebraMap R A) ℓ]
    exact hu.map (algebraMap R A)

private def stacksRootsToK124Section (X : Scheme.{0}) (n : ℕ) (U : X.Etaleᵒᵖ) :
    (Stacks.Kummer.rootsOfUnitySheaf.{0,0} X (n+1)).obj.obj U ⟶
      (etaleAbelianRootsSheaf X n).obj.obj U := AddCommGrpCat.ofHom {
  toFun s := ULift.up (Additive.ofMul (⟨(Stacks.Kummer.rootsOfUnitySection.{0,0} X (n+1) U s).1,
    (Stacks.Kummer.rootsOfUnitySection.{0,0} X (n+1) U s).2⟩ : rootsOfUnity (n+1) (Γ(U.unop.left, ⊤))))
  map_zero' := by
    apply ULift.ext
    apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg (fun a : ULift.{1} (Additive (Γ(U.unop.left, ⊤) : Type)ˣ) => a.down.toMul)
      ((Stacks.Kummer.rootsOfUnityι.{0,0} X (n+1)).hom.app U).hom.map_zero
  map_add' x y := by
    apply ULift.ext
    apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg (fun a : ULift.{1} (Additive (Γ(U.unop.left, ⊤) : Type)ˣ) => a.down.toMul)
      (((Stacks.Kummer.rootsOfUnityι.{0,0} X (n+1)).hom.app U).hom.map_add x y) }

private theorem stacksRootsToK124Section_bijective (X : Scheme.{0}) (n : ℕ) (U : X.Etaleᵒᵖ) :
    Function.Bijective (stacksRootsToK124Section X n U) := by
  let e := Stacks.Kummer.rootsOfUnitySectionsEquiv.{0,0} X (n+1) U
  constructor
  · intro x y h
    apply e.injective
    exact Subtype.ext (congrArg (fun a : ULift.{1} (Additive (rootsOfUnity (n+1) (Γ(U.unop.left, ⊤)))) =>
      a.down.toMul.val) h)
  · intro y
    obtain ⟨s,hs⟩ := e.surjective ⟨y.down.toMul.val,y.down.toMul.property⟩
    exact ⟨s, ULift.ext _ _ (Additive.toMul.injective (Subtype.ext (congrArg Subtype.val hs)))⟩

/-- Match the Kummer kernel and the project's actual abelian roots sheaf by sending
a section to the same root in the ring of global functions of each étale object. -/
def kummerRootsIsoEtaleAbelianRoots (X : Scheme.{0}) (n : ℕ) :
    Stacks.Kummer.rootsOfUnitySheaf.{0,0} X (n+1) ≅ etaleAbelianRootsSheaf X n := by
  apply (fullyFaithfulSheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{1}).preimageIso
  refine NatIso.ofComponents (fun U =>
    (AddEquiv.ofBijective (stacksRootsToK124Section X n U).hom
      (stacksRootsToK124Section_bijective X n U)).toAddCommGrpIso) ?_
  intro U V f
  apply ConcreteCategory.hom_ext
  intro s
  apply ULift.ext
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Stacks.Kummer.rootsOfUnitySection_naturality.{0,0} X (n+1) f.unop s

def primeCoverConstantIsoTateOne (ℓ : ℕ) [Fact ℓ.Prime] :
    Stacks.EtaleCohomology.etaleConstantSheaf (integralRootCover ℓ) (ZMod ℓ) ≅
      etaleTateSheaf (integralRootCover ℓ) ℓ 1 := by
  cases ℓ with
  | zero => exact False.elim ((Fact.out : Nat.Prime 0).ne_zero rfl)
  | succ n => exact primeCoverConstantIsoKummerRoots (n+1) ≪≫
      kummerRootsIsoEtaleAbelianRoots (integralRootCover (n+1)) n ≪≫
      (etaleFirstTateIsoRoots (integralRootCover (n+1)) n).symm

#print axioms primeCyclotomicRoot_powers_separated
#print axioms primeCoverConstantIsoKummerRoots
#print axioms kummerRootsIsoEtaleAbelianRoots
#print axioms primeCoverConstantIsoTateOne
end K124
end
