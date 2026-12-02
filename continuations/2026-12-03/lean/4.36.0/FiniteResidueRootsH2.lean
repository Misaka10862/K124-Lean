import ValuationRingKummerReduction
import Nyll.ClassFieldTheory.Algebra.Brauer.CyclicNorm
import Nyll.ClassFieldTheory.Algebra.Brauer.FiniteRepresentative
import Nyll.EtaleCohomology.Classical.FieldKummer
import Mathlib.FieldTheory.Finite.GaloisField

open CategoryTheory AlgebraicGeometry EtaleCohomology ClassFieldTheory.Brauer
open LocalFieldTheory TopRep
noncomputable section
namespace K124.Native436
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

/-- The finite extensions representing NYLL Brauer classes over a finite field
are cyclic, and the norm on units of each such extension is surjective. -/
theorem finiteField_Br_zero (k : Type u) [Field k] [Finite k] (x : Br k) : x = 0 := by
  obtain ⟨E,y,rfl⟩ := exists_finiteInflation_eq x
  let : Finite E := Module.finite_of_finite k
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(E/k))
  let t := continuousRelativeUnitsH2Equiv k E
  obtain ⟨a,ha⟩ := cyclicUnitClass_surjective k E g hg (t y)
  have hnorm : a.toMul ∈ localNormSubgroup k E := FiniteField.unitsMap_norm_surjective k E a.toMul
  have h₀ : t y = 0 := ha.symm.trans ((cyclicUnitClass_eq_zero_iff_norm k E g hg a.toMul).mpr hnorm)
  have hy : y = 0 := t.injective (h₀.trans t.map_zero.symm)
  rw [hy, map_zero]

/-- Finite-residue vanishing for the same small coefficient as in the local-ring
Kummer reduction, by Hilbert 90 and the finite-field Brauer calculation. -/
theorem finiteField_etaleRootsH2 (k : Type u) [Field k] [Finite k] (n : ℕ) (hn : 0 < n)
    (hu : IsUnit (n : k)) : Subsingleton (Sheaf.H.{u} (etaleRootsOfUnitySheaf (Spec (.of k)) n) 2) := by
  let X := Spec (.of k)
  have huX : IsUnit (n : Γ(X, ⊤)) := by
    simpa only [map_natCast] using hu.map (Scheme.ΓSpecIso (.of k)).inv.hom
  let hs := etaleKummerComplex_shortExact X hn huX
  apply subsingleton_of_forall_eq 0
  intro a
  have hzero (b : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 2) : b = 0 := by
    let t := K124.fieldEtaleUnitsH2BrauerEquiv k
    exact t.injective ((finiteField_Br_zero k (t b)).trans t.map_zero.symm)
  obtain ⟨c,hc⟩ := Sheaf.H.longSequence_exact₁ hs a (hzero _) (n₀ := 1) rfl
  exact hc.symm.trans ((congrArg (Sheaf.H.δ hs 1 2 rfl)
    (etaleMultiplicativeGroup_H1_eq_zero_of_field k c)).trans (map_zero _))

#print axioms finiteField_Br_zero
#print axioms finiteField_etaleRootsH2
end K124.Native436
