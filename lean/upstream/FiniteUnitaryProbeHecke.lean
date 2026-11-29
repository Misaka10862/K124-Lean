import FiniteUnitaryProbeProjection
import UnitaryHeckeCosetCoverage

/-! Transfer of a complete one-place double-coset list to the finite-adelic
unitary group. -/

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain HeightOneSpectrum Matrix Formalism.UG
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [NumberField K] [IsCMField K]
variable (v : HeightOneSpectrum (𝓞 K)) (hv : UpperTheory.V.Af.Bc.cPl v = v)

local notation "G" => finU K 3
local notation "S" => finiteUnitaryStandardLevel K 3
local notation "P" => StandardUnitaryThree (cmConjAtFixedCompletion v hv)
local notation "L" => standardCompletionLevel3 (cmConjAtFixedCompletion v hv)
local notation "pr" => finiteUnitaryAtFixedProbe v hv

private def completedMatrixAt (w : HeightOneSpectrum (𝓞 K)) :
    G →* GL (Fin 3) (w.adicCompletion K) :=
  (Units.map (finiteAdeleMatrixAt K (Fin 3) w).toMonoidHom).comp (finiteUnitaryMatrix K 3)

/-- The subgroup imposing integer-matrix-unit conditions away from the probe. -/
def finiteUnitaryAwayLevel : Subgroup G :=
  ⨅ w : {w : HeightOneSpectrum (𝓞 K) // w ≠ v},
    (bc (n := Fin 3) (w.val.adicCompletionIntegers K).subtype).range.comap
      (completedMatrixAt w.val)

theorem finiteUnitaryAwayLevel_mem_iff {g : G} :
    g ∈ finiteUnitaryAwayLevel v ↔
      ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v →
        ∃ u : GL (Fin 3) (w.adicCompletionIntegers K),
          (w.adicCompletionIntegers K).subtype.mapMatrix u.val =
            finiteAdeleMatrixAt K (Fin 3) w (finiteUnitaryMatrix K 3 g).val := by
  rw [finiteUnitaryAwayLevel, Subgroup.mem_iInf]
  constructor
  · intro h w hw
    obtain ⟨u, hu⟩ := h ⟨w, hw⟩
    exact ⟨u, congrArg Units.val hu⟩
  · intro h w
    obtain ⟨u, hu⟩ := h w.val w.property
    exact ⟨u, Units.ext hu⟩

theorem finiteUnitaryStandardLevel_probe_iff (g : G) :
    g ∈ S ↔ g ∈ finiteUnitaryAwayLevel v ∧ pr g ∈ L := by
  constructor
  · intro h
    exact ⟨(finiteUnitaryAwayLevel_mem_iff v).mpr fun w _ =>
        (finiteUnitaryStandardLevel_mem_iff K 3 g).mp h w,
      finiteUnitaryAtFixedProbe_mem_level v hv h⟩
  · rintro ⟨hAway, hAt⟩
    apply (finiteUnitaryStandardLevel_mem_iff K 3 g).mpr
    intro w
    by_cases hw : w = v
    · subst w
      obtain ⟨u, hu⟩ := hAt
      exact ⟨u, (congrArg Units.val hu).trans (finiteUnitaryAtFixedProbe_val v hv g)⟩
    · exact (finiteUnitaryAwayLevel_mem_iff v).mp hAway w hw

theorem finiteUnitaryDoubleCoset_probe_iff (a : G) (ha : a ∈ finiteUnitaryAwayLevel v)
    (lift : ∀ k : P, k ∈ L → ∃ l : G, l ∈ S ∧ pr l = k) (g : G) :
    g ∈ DoubleCoset.doubleCoset a S S ↔
      g ∈ finiteUnitaryAwayLevel v ∧ pr g ∈ DoubleCoset.doubleCoset (pr a) L L := by
  let A := finiteUnitaryAwayLevel v
  constructor
  · intro h
    obtain ⟨l, hl, r, hr, rfl⟩ := DoubleCoset.mem_doubleCoset.mp h
    obtain ⟨hlA, hlL⟩ := (finiteUnitaryStandardLevel_probe_iff v hv l).mp hl
    obtain ⟨hrA, hrL⟩ := (finiteUnitaryStandardLevel_probe_iff v hv r).mp hr
    exact ⟨A.mul_mem (A.mul_mem hlA ha) hrA,
      DoubleCoset.mem_doubleCoset.mpr ⟨pr l, hlL, pr r, hrL, by rw [map_mul, map_mul]⟩⟩
  · rintro ⟨hgA, hg⟩
    obtain ⟨l, hl, r, hr, hEq⟩ := DoubleCoset.mem_doubleCoset.mp hg
    obtain ⟨l', hl', hlv⟩ := lift l hl
    let r' := a⁻¹ * (l')⁻¹ * g
    have hr' : r' ∈ S := (finiteUnitaryStandardLevel_probe_iff v hv r').mpr ⟨
      A.mul_mem (A.mul_mem (A.inv_mem ha)
        (A.inv_mem ((finiteUnitaryStandardLevel_probe_iff v hv l').mp hl').1)) hgA, by
        suffices h : pr r' = r by rwa [h]
        dsimp [r']
        rw [map_mul, map_mul, map_inv, map_inv, hlv, hEq]
        group⟩
    exact DoubleCoset.mem_doubleCoset.mpr ⟨l', hl', r', hr', by dsimp [r']; group⟩

theorem finiteUnitaryRightCoset_probe_iff {g h : G}
    (hg : g ∈ finiteUnitaryAwayLevel v) (hh : h ∈ finiteUnitaryAwayLevel v) :
    (g : G ⧸ S) = h ↔ (pr g : P ⧸ L) = pr h := by
  have hA := (finiteUnitaryAwayLevel v).mul_mem ((finiteUnitaryAwayLevel v).inv_mem hg) hh
  rw [QuotientGroup.eq, QuotientGroup.eq, finiteUnitaryStandardLevel_probe_iff v hv]
  simp only [hA, true_and, map_mul, map_inv]

/-- A classwise complete local list gives the reindexing of the actual finite
Hecke sum once the completed standard level has an integral section. -/
theorem finiteUnitaryHeckeReindex_of_probe {I : Type} (a : G) (r : I → G)
    (ha : a ∈ finiteUnitaryAwayLevel v)
    (lift : ∀ k : P, k ∈ L → ∃ l : G, l ∈ S ∧ pr l = k)
    (hAway : ∀ i, r i ∈ finiteUnitaryAwayLevel v)
    (hLocal : ∀ i, pr (r i) ∈ DoubleCoset.doubleCoset (pr a) L L)
    (hDistinct : Function.Injective (fun i => (pr (r i) : P ⧸ L)))
    (hCover : ∀ g ∈ DoubleCoset.doubleCoset (pr a) L L, ∃ i, (pr (r i) : P ⧸ L) = g) :
    ∃ (perm : S → Equiv.Perm I) (factor : S → I → S),
      ∀ (l : S) (i : I), (l : G) * r i = r (perm l i) * (factor l i : G) := by
  apply rightCosetReindexOfDoubleCosetCoverage S a r
  · intro i
    exact (finiteUnitaryDoubleCoset_probe_iff v hv a ha lift (r i)).mpr ⟨hAway i, hLocal i⟩
  · intro i j h
    exact hDistinct ((finiteUnitaryRightCoset_probe_iff v hv (hAway i) (hAway j)).mp h)
  · intro g hg
    obtain ⟨hgAway, hgAt⟩ := (finiteUnitaryDoubleCoset_probe_iff v hv a ha lift g).mp hg
    obtain ⟨i, hi⟩ := hCover (pr g) hgAt
    exact ⟨i, (finiteUnitaryRightCoset_probe_iff v hv (hAway i) hgAway).mpr hi⟩

#print axioms finiteUnitaryStandardLevel_probe_iff
#print axioms finiteUnitaryDoubleCoset_probe_iff
#print axioms finiteUnitaryRightCoset_probe_iff
#print axioms finiteUnitaryHeckeReindex_of_probe

end

end K124.UnitaryNeighbors
