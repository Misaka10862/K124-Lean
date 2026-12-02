import HenselianKummerCohomology
import FiniteRootsProjection

open CategoryTheory AlgebraicGeometry EtaleCohomology Stacks.Kummer NumberField IsDedekindDomain
open IsLocalRing K124.Native436
noncomputable section
namespace K124.FiniteSite

/-- The degree-two residue comparison needed by the integral arithmetic endpoint.
The coefficient is NYLL's actual Kummer kernel on the full small étale site. -/
theorem henselian_rootsH2_zero (R : Type) [CommRing R] [HenselianLocalRing R] [Finite (ResidueField R)]
    (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : R)) :
    Subsingleton (Sheaf.H.{0} (etaleRootsOfUnitySheaf (Spec (.of R)) n) 2) := by
  let : NeZero n := ⟨hn.ne'⟩
  let e := rootsCohomologyComparison R n 2 (fun V => HenselianRefinement.projection_roots_bijective R V n hu)
  have hk : IsUnit (n : ResidueField R) := by simpa only [map_natCast] using hu.map (residue R)
  have z := finiteField_etaleRootsH2 (ResidueField R) n hn hk
  exact ⟨fun a b => e.injective (z.elim _ _)⟩

theorem rootsH2ToResidue_injective (R : Type) [CommRing R] [HenselianLocalRing R] [Finite (ResidueField R)]
    (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : R)) : Function.Injective (rootsH2ToResidue R n) :=
  fun a b _ => (henselian_rootsH2_zero R n hn hu).elim a b

theorem henselian_Brauer_torsion_zero (R : Type) [CommRing R] [HenselianLocalRing R] [Finite (ResidueField R)]
    (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : R))
    (b : (multiplicativeSheaf.{0,0} (Spec (.of R))).H 2) (hb : n • b = 0) : b = 0 :=
  n_torsion_zero_of_rootsH2 n hn hu (henselian_rootsH2_zero R n hn hu) b hb

/-- Every p-torsion Brauer class on the original integral cyclotomic cover has
zero pullback at the actual generic cyclotomic field point, for every odd prime. -/
theorem cyclotomic_cover_generic_zero (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (x : (multiplicativeSheaf.{0,0} (integralRootCover p)).H 2) (hx : p • x = 0) :
    etaleBrauerPullback (canonicalNumberFieldPoint p) x = 0 := by
  apply cyclotomic_cover_generic_zero_of_henselian_roots p hp _ x hx
  intro A _ _ _ hu
  exact henselian_rootsH2_zero A p (Fact.out : p.Prime).pos hu

#print axioms henselian_rootsH2_zero
#print axioms rootsH2ToResidue_injective
#print axioms henselian_Brauer_torsion_zero
#print axioms cyclotomic_cover_generic_zero
end K124.FiniteSite
