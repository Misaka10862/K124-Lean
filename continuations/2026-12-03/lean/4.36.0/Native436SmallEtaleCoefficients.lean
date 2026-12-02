import NativeComparison436
import StacksFrontier.CategoryTheory.Sites.UniverseLiftSeparator
import StacksFrontier.CategoryTheory.Sites.UniverseLiftCohomology

open CategoryTheory AlgebraicGeometry Stacks.Sheaves.UniverseLift Stacks.Kummer EtaleCohomology
universe u
namespace K124.Native436
noncomputable section

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

/-- The Stacks separator criterion gives preservation of injectives by raising
the coefficients on the actual small étale site of any scheme. -/
theorem preservesInjectives (X : Scheme.{u}) :
    (uliftSheafFunctor.{u + 1,u} X.smallEtaleTopology).PreservesInjectiveObjects := by
  have : HasSeparator (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    @IsGrothendieckAbelian.hasSeparator.{u} _ _ _
      (Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X AddCommGrpCat.{u})
  have : IsGrothendieckAbelian.{u+1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u+1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u+1,u+1,u,u+2,u+1} X.smallEtaleTopology AddCommGrpCat.{u+1}
  exact preservesInjectiveObjects_uliftSheafFunctor_of_hasSeparator.{u+1,u+1,u,u,u+1} X.smallEtaleTopology

attribute [local instance] preservesInjectives

/-- Change both the actual coefficient universe and the Ext universe. -/
def smallEtaleHUlift (X : Scheme.{u}) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf.H.{u} F n ≃+ Sheaf.H.{u+1} ((uliftSheafFunctor.{u+1,u} X.smallEtaleTopology).obj F) n :=
  sheafHUliftAddEquiv.{u,u+1} X.smallEtaleTopology F n

/-- Naturality in a map of coefficient sheaves on a fixed small étale site. -/
theorem smallEtaleHUlift_naturality (X : Scheme.{u})
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (f : F ⟶ G) (n : ℕ) (a : Sheaf.H.{u} F n) :
    smallEtaleHUlift X G n (Sheaf.H.map f n a) =
      Sheaf.H.map ((uliftSheafFunctor.{u+1,u} X.smallEtaleTopology).map f) n (smallEtaleHUlift X F n a) :=
  sheafHUliftAddEquiv_naturality.{u,u+1} X.smallEtaleTopology f n a

/-- Compare the two independently implemented étale sheaves of units, in their
original coefficient universes, in every degree. -/
def stacksUnitsHToNyll (X : Scheme.{u}) (n : ℕ) :
    Sheaf.H.{u+1} (multiplicativeSheaf.{u,0} X) n ≃+
    Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) n :=
  (stacksUnitsH_eq_lift X n).trans (smallEtaleHUlift X (etaleMultiplicativeGroupSheaf X) n).symm

/-- H² of the Stacks unit sheaf on the actual spectrum of every field is the
Brauer group used by the global Brauer localization map. -/
def stacksFieldH2Brauer (K : Type u) [Field K] :
    Sheaf.H.{u+1} (multiplicativeSheaf.{u,0} (Spec (.of K))) 2 ≃+
      ClassFieldTheory.Brauer.Br K :=
  (stacksUnitsHToNyll (Spec (.of K)) 2).trans (K124.fieldEtaleUnitsH2BrauerEquiv K)

open ClassFieldTheory.Brauer NumberField IsDedekindDomain

/-- Local invariants away from the conductor detect classes in the original
Stacks-unit H² of the cyclotomic field. -/
theorem cyclotomicStacksH2_eq_zero_of_invariants (K : Type u) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) [IsCyclotomicExtension {p} ℚ K]
    (a : Sheaf.H.{u+1} (multiplicativeSheaf.{u,0} (Spec (.of K))) 2)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∉ v.asIdeal →
      placeBrauerInvariant K (.inl v) (localization K (stacksFieldH2Brauer K a) (.inl v)) = 0) :
    a = 0 := by
  apply (stacksFieldH2Brauer K).injective
  rw [map_zero]
  exact K124.cyclotomicBrauer_eq_zero_of_invariants_off_conductor K p hp _ hoff

#print axioms preservesInjectives
#print axioms smallEtaleHUlift
#print axioms stacksUnitsHToNyll
#print axioms stacksFieldH2Brauer
#print axioms smallEtaleHUlift_naturality
#print axioms cyclotomicStacksH2_eq_zero_of_invariants

end
end K124.Native436
