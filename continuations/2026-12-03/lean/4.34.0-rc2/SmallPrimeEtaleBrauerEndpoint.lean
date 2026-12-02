import KummerPullbackNormalization
import KummerPicardAction
import CyclotomicFixedPicard

open CategoryTheory AlgebraicGeometry Stacks.Kummer Stacks.EtaleCohomology
noncomputable section
namespace K124
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

theorem primeCover_isUnit_in_sections (p : ℕ) :
    IsUnit (p : Γ(integralRootCover p, ⊤)) := by
  let R := Localization.Away (p : ℤ)
  let A := AdjoinRoot (Polynomial.cyclotomic p R)
  exact (show IsUnit (p : Γ(integralRootCover p, ⊤)) from by
    simpa only [map_natCast] using
      ((isUnit_in_integerPrimeInvertedRing p).map (algebraMap R A)).map (Scheme.ΓSpecIso (.of A)).inv.hom)

theorem etaleH2Twist63_below100_of_noCoverBrauer (p : ℕ) [Fact p.Prime]
    (hp : 2 < p) (hlt : p < 100)
    (hBr : ∀ z : (multiplicativeSheaf.{0,0} (integralRootCover p)).H 2, p • z = 0 → z = 0) :
    Subsingleton (integerEtaleH2Twist63 p) := by
  let Y := integralRootCover p
  have hp0 := (Fact.out : p.Prime).ne_zero
  have hu := primeCover_isUnit_in_sections p
  let e := canonicalKummerPicardEquiv Y hp0 hu hBr
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  apply subsingleton_of_forall_eq 0
  intro x
  let y := integerTate63RestrictionToKummer p x
  have hy0 : e y = 0 := by
    apply integralRootCoverPicardMod_eq_zero_below100_of_pow62_fixed p hp hlt
    intro u hu62
    let d := (primeCyclotomicDeck p u).hom
    have hn := canonicalKummerPicardEquiv_naturality d hp0 hu hBr hBr y
    have hy : rootsOfUnityPullbackMap.{0,0,1} d p 2 y = y := by
      have hval : (((u⁻¹)^62 : (ZMod p)ˣ) : ZMod p).val = 1 := by
        rw [inv_pow, hu62, inv_one, Units.val_one, ZMod.val_one]
      exact (integerTate63RestrictionToKummer_standardEigen p u x).trans
        (by change (((u⁻¹)^62 : (ZMod p)ˣ) : ZMod p).val • y = y; rw [hval, one_nsmul])
    exact hn.symm.trans (congrArg e hy)
  apply (integerTate63RestrictionToKummer_injective p)
  exact e.injective ((e.map_zero ▸ hy0).trans (congrArg e (map_zero (integerTate63RestrictionToKummer p))).symm)

#print axioms etaleH2Twist63_below100_of_noCoverBrauer
end K124
