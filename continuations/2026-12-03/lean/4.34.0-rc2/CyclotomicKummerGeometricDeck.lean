import CyclotomicKummerDeckSquare

open CategoryTheory AlgebraicGeometry Opposite Stacks.EtaleCohomology
open scoped MonoidalCategory
noncomputable section
namespace K124
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open private modLift primeRootAbelianSeed primeRootModuleGenerator_underlying unitLiftConstIso unitPresheaf from CyclotomicCoverTensorPowers
open private S primeCoverAbelianTensorGenerator from CyclotomicDeckSheafScalars
open private rootUnitIso fromUnitIso fromUnitIso_hom comparedTateOneKummer from CyclotomicKummerDeckSquare

/-- This comparison is defined for every scheme and uses no generator or cyclotomic cover. -/
def geometricTateOneIsoKummer (X : Scheme.{0}) (n : ℕ) :
    etaleTateSheaf X (n+1) 1 ≅ Stacks.Kummer.rootsOfUnitySheaf.{0,0} X (n+1) :=
  etaleFirstTateIsoRoots X n ≪≫ (kummerRootsIsoEtaleAbelianRoots X n).symm

private theorem sheafify_seed {X : Scheme.{0}} {P C : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{1}}
    {Q : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}} (t : P ⟶ C) (e : (S X).obj C ⟶ Q) :
    (S X).map (t ≫ toSheafify X.smallEtaleTopology C ≫ e.hom) ≫ (sheafificationIso Q).inv =
      (S X).map t ≫ e := by
  let adj := sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{1}
  have hQ : (sheafificationIso Q).inv = adj.counit.app Q := by
    rw [← cancel_epi (sheafificationIso Q).hom, Iso.hom_inv_id]
    apply Sheaf.hom_ext
    exact (adj.right_triangle_components Q).symm
  have hn : (S X).map e.hom ≫ adj.counit.app Q = adj.counit.app ((S X).obj C) ≫ e :=
    adj.counit.naturality e
  rw [hQ, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hn,
    ← Category.assoc ((S X).map (toSheafify X.smallEtaleTopology C)),
    adj.left_triangle_components, Category.id_comp]

private theorem generator_one_unitor (X : Scheme.{0}) (ℓ : ℕ)
    (f : unitPresheaf X ℓ ⟶ etaleRootsPresheaf X ℓ) :
    tateTensorGenerator X ℓ f 1 ≫ (λ_ (etaleRootsPresheaf X ℓ)).hom = f := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (1 : ZMod ℓ) • (f.app V (1 : ZMod ℓ)) = _
  rw [one_smul]
  rfl

/-- Applying the degree-one unit comparison to the normalized tensor generator
recovers precisely the original cyclotomic-root section used by Kummer. -/
theorem primeCoverTensorOne_compat (n : ℕ) [Fact (n+1).Prime] :
    let ℓ := n+1
    let X := integralRootCover ℓ
    primeCoverTensorFromUnit n 1 ≫ (etaleFirstTateIsoRoots X n).hom =
      (rootUnitIso n).inv ≫ (primeCoverConstantIsoKummerRoots ℓ).hom ≫ (kummerRootsIsoEtaleAbelianRoots X n).hom := by
  let ℓ := n+1
  let X := integralRootCover ℓ
  let R := etaleRootsPresheaf X ℓ
  let U := modLift ℓ
  let W := (Functor.whiskeringRight X.Etaleᵒᵖ (ModuleCat.{0} (ZMod ℓ)) AddCommGrpCat.{1}).obj U
  let l := Functor.isoWhiskerRight (λ_ R) U
  let Q := etaleAbelianRootsSheaf X n
  have hpre : primeCoverAbelianTensorGenerator n 1 ≫ l.hom = primeRootAbelianSeed n := by
    change W.map (tateTensorGenerator X ℓ (primeRootModuleGenerator n) 1) ≫ W.map (λ_ R).hom = _
    rw [← W.map_comp, generator_one_unitor]
    exact primeRootModuleGenerator_underlying n
  change (S X).map (primeCoverAbelianTensorGenerator n 1) ≫ (S X).map l.hom ≫
    (sheafificationIso Q).inv = _
  rw [← Category.assoc ((S X).map (primeCoverAbelianTensorGenerator n 1)), ← (S X).map_comp, hpre]
  exact sheafify_seed (unitLiftConstIso X ℓ).hom
    ((primeCoverConstantIsoKummerRoots ℓ).hom ≫ (kummerRootsIsoEtaleAbelianRoots X n).hom)

/-- The weight-one comparison used in the deck scalar computation agrees with
the canonical roots-as-units comparison, independently of a chosen generator. -/
theorem comparedTateOneKummer_eq_geometric (n : ℕ) [Fact (n+1).Prime] :
    comparedTateOneKummer (n+1) = geometricTateOneIsoKummer (integralRootCover (n+1)) n := by
  let X := integralRootCover (n+1)
  let K := primeCoverConstantIsoKummerRoots (n+1)
  let r := kummerRootsIsoEtaleAbelianRoots X n
  let q := etaleFirstTateIsoRoots X n
  apply Iso.ext
  apply (cancel_epi (fromUnitIso n 1).hom).mp
  have hl : (fromUnitIso n 1).hom ≫ (comparedTateOneKummer (n+1)).hom = (rootUnitIso n).inv ≫ K.hom := by
    simp [fromUnitIso, comparedTateOneKummer, K]
  rw [hl, fromUnitIso_hom]
  change _ = primeCoverTensorFromUnit n 1 ≫ q.hom ≫ r.inv
  rw [← Category.assoc, primeCoverTensorOne_compat]
  simp [K, r, X]

/-- Pullback of the Kummer coefficient along an étale morphism, expressed entirely
using the root sheaf and restriction of the genuine groups of units of sections. -/
def geometricKummerPullback {X Y : Scheme.{0}} (d : Y ⟶ X) [Etale d] (n : ℕ) :
    (smallEtalePullbackAb d).obj (Stacks.Kummer.rootsOfUnitySheaf.{0,0} X (n+1)) ⟶
      Stacks.Kummer.rootsOfUnitySheaf.{0,0} Y (n+1) :=
  (smallEtalePullbackAb d).map (geometricTateOneIsoKummer X n).inv ≫
    (etalePullbackTateSheafIso d (n+1) 1).hom ≫ (geometricTateOneIsoKummer Y n).hom

theorem cyclotomicKummerDeckMap_eq_geometric (n : ℕ) [Fact (n+1).Prime] (u : (ZMod (n+1))ˣ) :
    cyclotomicKummerDeckMap (n+1) u = geometricKummerPullback (primeCyclotomicDeck (n+1) u).hom n := by
  unfold cyclotomicKummerDeckMap geometricKummerPullback
  rw [comparedTateOneKummer_eq_geometric]

#print axioms cyclotomicKummerDeckMap_eq_geometric
#print axioms primeCoverTensorOne_compat
end K124
end
