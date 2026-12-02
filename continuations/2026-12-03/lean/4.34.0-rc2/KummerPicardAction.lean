import GeometricKummerPicard

open CategoryTheory AlgebraicGeometry Stacks.Kummer Stacks.EtaleCohomology
noncomputable section
namespace K124
local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

/-- The inverse of the actual Kummer coboundary on the Picard quotient. -/
def canonicalKummerPicardEquiv (X : Scheme.{0}) {n : ℕ} (hn : n ≠ 0) (hu : IsUnit (n : Γ(X, ⊤)))
    (hBr : ∀ z : (multiplicativeSheaf.{0,0} X).H 2, n • z = 0 → z = 0) :
    (rootsOfUnitySheaf.{0,0} X n).H 2 ≃+ NsmulQuotient n (Stacks.Picard.ofScheme X) :=
  (AddEquiv.ofBijective (picardModKummerMap X hn hu)
    ⟨picardModKummerMap_injective X hn hu, picardModKummerMap_surjective_of_noBrauerTorsion X hn hu hBr⟩).symm

/-- Pullback on μ-cohomology acts on the Picard quotient by pullback of line bundles. -/
theorem canonicalKummerPicardEquiv_naturality {X Y : Scheme.{0}} (f : X ⟶ Y) {n : ℕ}
    (hn : n ≠ 0) (hu : IsUnit (n : Γ(Y, ⊤)))
    (hX : ∀ z : (multiplicativeSheaf.{0,0} X).H 2, n • z = 0 → z = 0)
    (hY : ∀ z : (multiplicativeSheaf.{0,0} Y).H 2, n • z = 0 → z = 0)
    (x : (rootsOfUnitySheaf.{0,0} Y n).H 2) :
    canonicalKummerPicardEquiv X hn (isUnit_natCast_of_hom f hu) hX (rootsOfUnityPullbackMap.{0,0,1} f n 2 x) =
      nsmulQuotientMap n (Stacks.Picard.schemePullbackClassHom f) (canonicalKummerPicardEquiv Y hn hu hY x) := by
  let eX := canonicalKummerPicardEquiv X hn (isUnit_natCast_of_hom f hu) hX
  let eY := canonicalKummerPicardEquiv Y hn hu hY
  apply eX.symm.injective
  change eX.symm (eX _) = picardModKummerMap X hn _ (nsmulQuotientMap n _ (eY x))
  rw [eX.symm_apply_apply, ← picardModKummerMap_naturality f hn hu]
  exact congrArg (rootsOfUnityPullbackMap.{0,0,1} f n 2) (eY.symm_apply_apply x).symm

#print axioms canonicalKummerPicardEquiv_naturality
end K124
