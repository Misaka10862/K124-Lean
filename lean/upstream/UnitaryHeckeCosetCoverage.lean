import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Card

/-! A finite exhaustive list of cosets in a double coset supplies the reindexing
and integral factors used by `rightCosetHecke`. -/

namespace K124

variable {G I : Type*} [Group G]

/-- The cosets `gL` contained in a specified double coset `LaL`. -/
abbrev HeckeCosets (L : Subgroup G) (a : G) :=
  {x : G ⧸ L // x ∈ QuotientGroup.mk '' DoubleCoset.doubleCoset a L L}

private theorem mul_mem_heckeDoubleCoset (L : Subgroup G) (a : G) (l : L)
    {g : G} (hg : g ∈ DoubleCoset.doubleCoset a L L) :
    (l : G) * g ∈ DoubleCoset.doubleCoset a L L := by
  rcases DoubleCoset.mem_doubleCoset.mp hg with ⟨u, hu, v, hv, h⟩
  exact DoubleCoset.mem_doubleCoset.mpr ⟨(l : G) * u, L.mul_mem l.property hu, v, hv,
    by simp only [h, mul_assoc]⟩

/-- Exhaustive distinct representatives give the reindexing and right factors
for left multiplication by the level subgroup. -/
theorem rightCosetReindexOfDoubleCosetCoverage (L : Subgroup G) (a : G) (r : I → G)
    (hMem : ∀ i, r i ∈ DoubleCoset.doubleCoset a L L)
    (hInj : Function.Injective (fun i => (r i : G ⧸ L)))
    (hCover : ∀ g ∈ DoubleCoset.doubleCoset a L L, ∃ i, (r i : G ⧸ L) = g) :
    ∃ (perm : L → Equiv.Perm I) (factor : L → I → L),
      ∀ (l : L) (i : I), (l : G) * r i = r (perm l i) * (factor l i : G) := by
  classical
  have hm (l : L) (i : I) : ∃ j, (r j : G ⧸ L) = (l : G) • (r i : G ⧸ L) := by
    simpa only [MulAction.Quotient.smul_coe, smul_eq_mul] using
      hCover ((l : G) * r i) (mul_mem_heckeDoubleCoset L a l (hMem i))
  let next (l : L) (i : I) : I := (hm l i).choose
  have hn (l : L) (i : I) : (r (next l i) : G ⧸ L) = (l : G) • (r i : G ⧸ L) :=
    (hm l i).choose_spec
  let perm (l : L) : Equiv.Perm I := {
    toFun := next l
    invFun := next l⁻¹
    left_inv := by
      intro i
      apply hInj
      change (r (next l⁻¹ (next l i)) : G ⧸ L) = r i
      rw [hn, hn]
      simp
    right_inv := by
      intro i
      apply hInj
      change (r (next l (next l⁻¹ i)) : G ⧸ L) = r i
      rw [hn, hn]
      simp }
  let factor (l : L) (i : I) : L := ⟨(r (next l i))⁻¹ * ((l : G) * r i), by
    apply QuotientGroup.eq.mp
    simpa only [MulAction.Quotient.smul_coe, smul_eq_mul] using hn l i⟩
  refine ⟨perm, factor, fun l i => ?_⟩
  change (l : G) * r i = r (next l i) * ((r (next l i))⁻¹ * ((l : G) * r i))
  rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- For a double coset with a certified number of `gL` cosets,
membership and distinctness suffice for exhaustion. -/
theorem doubleCosetCoverageOfCard [Fintype I] (L : Subgroup G) (a : G)
    (r : I → G) (hMem : ∀ i, r i ∈ DoubleCoset.doubleCoset a L L)
    (hInj : Function.Injective (fun i => (r i : G ⧸ L)))
    [Fintype (HeckeCosets L a)] (hCard : Fintype.card (HeckeCosets L a) = Fintype.card I) :
    ∀ g ∈ DoubleCoset.doubleCoset a L L, ∃ i, (r i : G ⧸ L) = g := by
  let R (i : I) : HeckeCosets L a := ⟨r i, ⟨r i, hMem i, rfl⟩⟩
  have hR : Function.Injective R := fun i j h => hInj (congrArg Subtype.val h)
  have hSurj := ((Fintype.bijective_iff_injective_and_card R).2
    ⟨hR, hCard.symm⟩).2
  intro g hg
  obtain ⟨i, hi⟩ := hSurj ⟨g, ⟨g, hg, rfl⟩⟩
  exact ⟨i, congrArg Subtype.val hi⟩

#print axioms rightCosetReindexOfDoubleCosetCoverage
#print axioms doubleCosetCoverageOfCard

end K124
