import GroundTheory.ProfiniteCohomology.GlobalEulerCharacteristic.ShaCount
import GroundTheory.ProfiniteCohomology.PoitouTate.PoitouTateNineTermGs

namespace K124

open CategoryTheory NumberField IsDedekindDomain GroundTheory.ProfCoh GroundTheory.Global
open scoped BigOperators

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

attribute [local instance 2000] Rep.hV2

private theorem cohomologyZeroCardOfCoveredAction
    {k G H : Type} [CommRing k] [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (A : Rep.{0} k G) [IsDiscreteRep A] (φ : H →ₜ* G)
    [IsDiscreteRep (Rep.res φ.toMonoidHom A)]
    (hCover : ∀ g : G, ∃ h : H, A.ρ (φ h) = A.ρ g) :
    Nat.card (cohomology (Rep.res φ.toMonoidHom A) 0) = Nat.card (cohomology A 0) := by
  have he : (Rep.res φ.toMonoidHom A).ρ.invariants = A.ρ.invariants := by
    ext x
    change (∀ h : H, A.ρ (φ h) x = x) ↔ (∀ g : G, A.ρ g x = x)
    constructor
    · intro hx g
      obtain ⟨h, hh⟩ := hCover g
      rw [← hh]
      exact hx h
    · intro hx h
      exact hx (φ h)
  rw [Nat.card_congr (H0Iso (Rep.res φ.toMonoidHom A)).toLinearEquiv.toEquiv,
    Nat.card_congr (H0Iso A).toLinearEquiv.toEquiv, he]

/-- For a single finite prime, Poitou--Tate identifies the vanishing
of degree two for the dual representation from the degree-one
localization kernel and the equality of dual invariant spaces. -/
theorem gsCohomologyTwoDualSubsingletonOfShaOne
    {K : FiniteSubfield} (S : Set (HeightOneSpectrum (𝓞 K.1))) [Fintype S]
    (ιs : ∀ v : S, AlgebraicClosure ℚ →ₐ[K.1]
      AlgebraicClosure ((v : HeightOneSpectrum (𝓞 K.1)).adicCompletion K.1))
    (v₀ : S) (hSingleton : ∀ v : S, v = v₀)
    {N : ℕ} [NeZero N]
    (hS : ∀ v : HeightOneSpectrum (𝓞 K.1), ((N : ℕ) : 𝓞 K.1) ∈ v.asIdeal → v ∈ S)
    (hOdd : Odd N)
    (M : Rep.{0} (ULift.{0} ℤ) (galUnramifiedOutside K.1 (AlgebraicClosure ℚ) S))
    [IsDiscreteRep M] [Finite M] (hM : ∀ m : M, N • m = 0)
    (hSha : Subsingleton (ptSha (gsFinFamily S ιs) M 1))
    (hCover : ∀ g, ∃ u,
      (dualRep (gsRoots S N) (dualRep (gsRoots S N) M)).ρ (gsFinFamily S ιs v₀ u) =
        (dualRep (gsRoots S N) (dualRep (gsRoots S N) M)).ρ g) :
    Subsingleton (cohomology (dualRep (gsRoots S N) M) 2) := by
  classical
  haveI := hSha
  let D := gsRoots S N
  let A := dualRep D M
  let B := dualRep D A
  have hK : Odd N ∨ IsTotallyComplex K.1 := Or.inl hOdd
  have hDE := nonempty_addEquiv_gsRoots_of_mem S hS
  have hD : ∀ d : D, N • d = 0 := nsmul_eq_zero_of_nonempty_addEquiv hDE
  letI : Finite D := finite_of_nonempty_addEquiv hDE
  letI : Finite A := finite_dualRep
  letI : Finite B := finite_dualRep
  letI : IsDiscreteRep A := isDiscreteRep_dualRep D M
  letI : IsDiscreteRep B := isDiscreteRep_dualRep D A
  letI : ∀ v : S, IsDiscreteRep (Rep.res (gsFinFamily S ιs v).toMonoidHom B) :=
    fun v => IsDiscreteRep.res (continuous_toMonoidHom (gsFinFamily S ιs v)) B
  have hA : ∀ a : A, N • a = 0 := nsmul_dualRep_eq_zero hD
  obtain ⟨_, _, _, hPair⟩ := poitouTate_sha_gs S ιs hS hK M hM
  haveI : Subsingleton (ptSha (gsFinFamily S ιs) A 2) := by
    refine ⟨fun x y => hPair.injective ?_⟩
    ext a
    rw [show a = 0 from Subsingleton.elim a 0, map_zero, map_zero]
  have hCardSha : Nat.card (ptSha (gsFinFamily S ιs) A 2) = 1 := by
    letI : Unique (ptSha (gsFinFamily S ιs) A 2) := uniqueOfSubsingleton 0
    exact Nat.card_unique
  have hI : (∏ v : S, Nat.card (cohomology (Rep.res (gsFinFamily S ιs v).toMonoidHom B) 0)) =
      Nat.card (cohomology B 0) := by
    calc
      _ = Nat.card (cohomology (Rep.res (gsFinFamily S ιs v₀).toMonoidHom B) 0) := by
        apply Finset.prod_eq_single v₀
        · intro v _ hv
          exact (hv (hSingleton v)).elim
        · simp
      _ = _ := cohomologyZeroCardOfCoveredAction B (gsFinFamily S ιs v₀) hCover
  have hCount := natCard_gs_cohomology_two_mul S ιs hS hK (gsBaseCase S ιs hS hK) A hA
  change Nat.card (cohomology A 2) * Nat.card (cohomology B 0) =
    Nat.card (ptSha (gsFinFamily S ιs) A 2) *
      ∏ v : S, Nat.card (cohomology (Rep.res (gsFinFamily S ιs v).toMonoidHom B) 0) at hCount
  rw [hCardSha, hI] at hCount
  haveI : Finite (cohomology B 0) :=
    Finite.of_equiv _ (H0Iso B).toLinearEquiv.toEquiv.symm
  have hPos : 0 < Nat.card (cohomology B 0) :=
    Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩)
  have hOne : Nat.card (cohomology A 2) = 1 :=
    Nat.eq_of_mul_eq_mul_right hPos hCount
  exact (Nat.card_eq_one_iff_unique.mp hOne).1

private theorem dualActionEqOfActionsEq
    {k G Q : Type} [CommRing k] [Group G] [Group Q] (π : G →* Q)
    (D A : Rep.{0} k G)
    (hD : ∀ g g' : G, π g = π g' → D.ρ g = D.ρ g')
    (hA : ∀ g g' : G, π g = π g' → A.ρ g = A.ρ g')
    (g g' : G) (hg : π g = π g') : (dualRep D A).ρ g = (dualRep D A).ρ g' := by
  have hInv : π g⁻¹ = π g'⁻¹ := by rw [map_inv, map_inv, hg]
  ext f x
  change D.ρ g (f (A.ρ g⁻¹ x)) = D.ρ g' (f (A.ρ g'⁻¹ x))
  rw [hD g g' hg, hA g⁻¹ g'⁻¹ hInv]

/-- The required coverage of the twice-dual action follows from
surjectivity onto a common quotient for the two original actions. -/
theorem gsCohomologyTwoDualSubsingletonOfShaOneAndLocalQuotient
    {K : FiniteSubfield} (S : Set (HeightOneSpectrum (𝓞 K.1))) [Fintype S]
    (ιs : ∀ v : S, AlgebraicClosure ℚ →ₐ[K.1]
      AlgebraicClosure ((v : HeightOneSpectrum (𝓞 K.1)).adicCompletion K.1))
    (v₀ : S) (hSingleton : ∀ v : S, v = v₀)
    {N : ℕ} [NeZero N]
    (hS : ∀ v : HeightOneSpectrum (𝓞 K.1), ((N : ℕ) : 𝓞 K.1) ∈ v.asIdeal → v ∈ S)
    (hOdd : Odd N)
    (M : Rep.{0} (ULift.{0} ℤ) (galUnramifiedOutside K.1 (AlgebraicClosure ℚ) S))
    [IsDiscreteRep M] [Finite M] (hM : ∀ m : M, N • m = 0)
    (hSha : Subsingleton (ptSha (gsFinFamily S ιs) M 1))
    {Q : Type} [Group Q] (π : galUnramifiedOutside K.1 (AlgebraicClosure ℚ) S →* Q)
    (hD : ∀ g g', π g = π g' → (gsRoots S N).ρ g = (gsRoots S N).ρ g')
    (hFact : ∀ g g', π g = π g' → M.ρ g = M.ρ g')
    (hLocal : Function.Surjective (fun u => π (gsFinFamily S ιs v₀ u))) :
    Subsingleton (cohomology (dualRep (gsRoots S N) M) 2) := by
  refine gsCohomologyTwoDualSubsingletonOfShaOne S ιs v₀ hSingleton hS hOdd M hM hSha fun g => ?_
  obtain ⟨u, hu⟩ := hLocal (π g)
  have hDual := dualActionEqOfActionsEq π (gsRoots S N) M hD hFact
  exact ⟨u, dualActionEqOfActionsEq π (gsRoots S N) (dualRep (gsRoots S N) M)
    hD hDual (gsFinFamily S ιs v₀ u) g hu⟩

#print axioms gsCohomologyTwoDualSubsingletonOfShaOne
#print axioms gsCohomologyTwoDualSubsingletonOfShaOneAndLocalQuotient

end

end K124
