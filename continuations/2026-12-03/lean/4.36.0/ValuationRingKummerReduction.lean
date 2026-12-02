import CyclotomicCoverFieldDetection436
import AlpogeCompletedIntegerRing
import Mathlib.RingTheory.Henselian
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open EtaleCohomology Stacks.Kummer NumberField IsDedekindDomain
noncomputable section
universe u
namespace K124.Native436
set_option maxHeartbeats 2800000
set_option maxRecDepth 9000
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

-- NYLL, KummerH1Kernel: the action on the indicated cohomology is the power map.
theorem etaleMultiplicativeGroupPower_cohomology_apply
    (X : Scheme.{u}) (n i : ℕ)
    (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) i) :
    Sheaf.H.map (etaleMultiplicativeGroupPower X n) i a = n • a := by
  change ((Sheaf.functorH.{u,u} X.smallEtaleTopology i).map
    (n • 𝟙 (etaleMultiplicativeGroupSheaf X))) a = n • a
  have hm : ((Sheaf.functorH.{u,u} X.smallEtaleTopology i).map
      (n • 𝟙 (etaleMultiplicativeGroupSheaf X))) a =
        (n • 𝟙 ((Sheaf.functorH.{u,u} X.smallEtaleTopology i).obj
          (etaleMultiplicativeGroupSheaf X))) a := by
    simp only [(Sheaf.functorH.{u,u} X.smallEtaleTopology i).map_nsmul,
      (Sheaf.functorH.{u,u} X.smallEtaleTopology i).map_id]
  have hv : (n • 𝟙 ((Sheaf.functorH.{u,u} X.smallEtaleTopology i).obj
      (etaleMultiplicativeGroupSheaf X))) a = n • a := rfl
  exact hm.trans hv

-- Stacks Tag 04GM, specialized to a complete local ring.
theorem henselianLocalRing_of_isAdicComplete_maximalIdeal
    (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    HenselianLocalRing R :=
  .mk fun f hf a₀ ha₀ ha₀' =>
    (IsAdicComplete.henselianRing R _).is_henselian f hf a₀ ha₀
      (ha₀'.map (Ideal.Quotient.mk _))


/-- The local input can be given solely in terms of the actual small-universe
root-of-unity sheaf, without assuming any comparison for local Brauer groups. -/
theorem n_torsion_zero_of_rootsH2 {A : Type} [CommRing A] (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : A))
    (hz : Subsingleton (Sheaf.H.{0} (etaleRootsOfUnitySheaf (Spec (.of A)) n) 2))
    (b : (multiplicativeSheaf.{0,0} (Spec (.of A))).H 2) (hb : n • b = 0) : b = 0 := by
  let X := Spec (.of A)
  let e := (stacksUnitsHToNyll X 2).symm
  obtain ⟨y,hy⟩ := e.surjective b
  have ht : n • y = 0 := by
    apply e.injective
    exact (map_nsmul e n y).trans ((congrArg (fun t => n • t) hy).trans (hb.trans (map_zero e).symm))
  have huX : IsUnit (n : Γ(X, ⊤)) := by
    simpa only [map_natCast] using hu.map (Scheme.ΓSpecIso (.of A)).inv.hom
  have hs := etaleKummerComplex_shortExact X hn huX
  have hy₀ : y = 0 := by
    obtain ⟨t,ht'⟩ := Sheaf.H.longSequence_exact₂ hs y
      ((etaleMultiplicativeGroupPower_cohomology_apply X n 2 y).trans ht)
    exact ht'.symm.trans ((congrArg (Sheaf.H.map (etaleKummerComplex X n).f 2)
      (hz.elim t 0)).trans (map_zero _))
  exact hy.symm.trans ((congrArg e hy₀).trans (map_zero e))

/-- The original integral-cover-to-field map kills p-torsion as soon as
H²(mu_p) vanishes on finite-residue henselian local rings. -/
theorem cyclotomic_cover_generic_zero_of_henselian_roots
    (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hlocal : ∀ (A : Type) [CommRing A] [HenselianLocalRing A] [Finite (IsLocalRing.ResidueField A)],
      IsUnit (p : A) → Subsingleton (Sheaf.H.{0} (etaleRootsOfUnitySheaf (Spec (.of A)) p) 2))
    (x : (multiplicativeSheaf.{0,0} (integralRootCover p)).H 2) (hx : p • x = 0) :
    etaleBrauerPullback (canonicalNumberFieldPoint p) x = 0 := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let hz := IsCyclotomicExtension.zeta_spec p ℚ K
  refine cover_generic_zero_of_integer_pullbacks p hp x ?_
  change ∀ (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∉ v.asIdeal),
    etaleBrauerPullback (valuationIntegersPointOnRootCover p hz v hv) x = 0
  intro v hv
  let A := v.adicCompletionIntegers K
  let : IsAdicComplete (IsLocalRing.maximalIdeal A) A :=
    GlobalTheory.SelfDualGenus.isAdicComplete_adicCompletionIntegers v
  let : HenselianLocalRing A := henselianLocalRing_of_isAdicComplete_maximalIdeal A
  let : Finite (IsLocalRing.ResidueField A) := GlobalTheory.SelfDualGenus.finite_residueField_adicCompletionIntegers v
  have hu : IsUnit (p : A) := by
    simpa only [map_natCast] using (GlobalTheory.SelfDualGenus.isUnit_algebraMap_iff v (p : 𝓞 K)).mpr hv
  apply n_torsion_zero_of_rootsH2 p (Fact.out : p.Prime).pos hu (hlocal A hu)
  exact (map_nsmul (etaleBrauerPullback (valuationIntegersPointOnRootCover p hz v hv)) p x).symm.trans
    ((congrArg (etaleBrauerPullback (valuationIntegersPointOnRootCover p hz v hv)) hx).trans (map_zero _))

#print axioms n_torsion_zero_of_rootsH2
#print axioms cyclotomic_cover_generic_zero_of_henselian_roots
end K124.Native436
