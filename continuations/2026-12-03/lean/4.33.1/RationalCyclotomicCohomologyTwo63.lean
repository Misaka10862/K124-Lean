import Development.AbelianVarietyTheory.Proofs.InertiaEigenvalues.CyclotomicCharInertiaSurjective
import Development.AutomorphicArithmetic.AutomorphicVarieties.CharacterLevelBounds.PlacesQ
import AbsoluteRestrictionToGs
import CyclotomicShaOne62
import GsCyclotomicTwists62
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.DecompositionGroupLocalGaloisIso
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.ExistsLocalEmbeddingOverPlace
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.RestrictScalarsHomContinuousKrullStatement

namespace K124

open CategoryTheory NumberField IsDedekindDomain Formalism.ConjugateSelfDual
  ReciprocityTheory.Gal GroundTheory.ProfCoh GroundTheory.Global GlobalTheory.LocDict

noncomputable section

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

attribute [local instance 2000] Rep.hV2

local notation "ℚ̄" => AlgebraicClosure ℚ

/-- The rational base field in the number-field model used by Poitou--Tate. -/
abbrev rationalBaseField : FiniteSubfield := ⟨⊥, inferInstance⟩

private abbrev rationalBaseIntermediateField : IntermediateField ℚ ℚ̄ := rationalBaseField.1

local notation "K₀" => rationalBaseIntermediateField

local instance rationalBaseIsAlgClosure : IsAlgClosure K₀ ℚ̄ :=
  ⟨inferInstance, Algebra.IsAlgebraic.extendScalars (algebraMap ℚ K₀).injective⟩

local instance rationalBaseIsGalois : IsGalois K₀ ℚ̄ :=
  IsAlgClosure.isGalois K₀ ℚ̄

private def rationalAbsoluteEquiv : G K₀ ℚ̄ ≃* G ℚ ℚ̄ where
  toFun g := g.restrictScalars ℚ
  invFun g := {
    g.toRingEquiv with
    commutes' := fun x => by
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp x.property
      change g (x : ℚ̄) = (x : ℚ̄)
      rw [← hq, AlgEquiv.commutes] }
  left_inv g := by ext x; rfl
  right_inv g := by ext x; rfl
  map_mul' g h := by ext x; rfl

private theorem rationalAbsoluteEquiv_symm_continuous : Continuous rationalAbsoluteEquiv.symm := by
  have h : Continuous rationalAbsoluteEquiv.toEquiv :=
    GlobalTheory.T.continuous_restrictScalarsHom' ℚ ℚ̄ rationalBaseField.1
  exact h.continuous_symm_of_equiv_compact_to_t2

private theorem liftRational_mem_Dec (A : ValuationSubring ℚ̄) {g : G ℚ ℚ̄}
    (hg : g ∈ Dec (F := ℚ) A) : rationalAbsoluteEquiv.symm g ∈ Dec (F := K₀) A :=
  mem_Dec.mpr (mem_Dec.mp hg)

private theorem liftRational_mem_Ine (A : ValuationSubring ℚ̄) {g : G ℚ ℚ̄}
    (hg : g ∈ Ine (F := ℚ) A) : rationalAbsoluteEquiv.symm g ∈ Ine (F := K₀) A := by
  obtain ⟨hD, hI⟩ := mem_Ine.mp hg
  exact mem_Ine.mpr ⟨liftRational_mem_Dec A hD, hI⟩

variable (ℓ : ℕ) [Fact ℓ.Prime]

private def rationalBaseIntegerEquiv : 𝓞 K₀ ≃+* ℤ :=
  (RingOfIntegers.mapRingEquiv (IntermediateField.botEquiv ℚ ℚ̄).toRingEquiv).trans Rat.ringOfIntegersEquiv

private theorem primeInRationalBase : Prime ((ℓ : ℕ) : 𝓞 K₀) := by
  have h : Prime ((ℓ : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : ℓ.Prime)
  rw [← map_natCast rationalBaseIntegerEquiv ℓ] at h
  exact (MulEquiv.prime_iff rationalBaseIntegerEquiv).mp h

def rationalPrimePlace : HeightOneSpectrum (𝓞 K₀) where
  asIdeal := Ideal.span {((ℓ : ℕ) : 𝓞 K₀)}
  isPrime := (Ideal.span_singleton_prime (primeInRationalBase ℓ).ne_zero).mpr (primeInRationalBase ℓ)
  ne_bot := by rw [Ne, Ideal.span_singleton_eq_bot]; exact (primeInRationalBase ℓ).ne_zero

def rationalPrimeSet : Set (HeightOneSpectrum (𝓞 K₀)) := {rationalPrimePlace ℓ}

theorem rationalPrimeSet_contains (v : HeightOneSpectrum (𝓞 K₀))
    (hv : ((ℓ : ℕ) : 𝓞 K₀) ∈ v.asIdeal) : v ∈ rationalPrimeSet ℓ := by
  change v = rationalPrimePlace ℓ
  apply HeightOneSpectrum.ext
  symm
  apply Ideal.IsMaximal.eq_of_le (rationalPrimePlace ℓ).isMaximal v.isPrime.ne_top
  show Ideal.span {((ℓ : ℕ) : 𝓞 K₀)} ≤ v.asIdeal
  rwa [Ideal.span_le, Set.singleton_subset_iff]

private theorem mem_rationalPrimePlace : ((ℓ : ℕ) : 𝓞 K₀) ∈ (rationalPrimePlace ℓ).asIdeal :=
  Ideal.subset_span (Set.mem_singleton _)

instance : Unique (rationalPrimeSet ℓ) where
  default := ⟨rationalPrimePlace ℓ, by simp [rationalPrimeSet]⟩
  uniq v := Subtype.ext v.property

instance : Fintype (rationalPrimeSet ℓ) := Fintype.ofSubsingleton default

local notation "Sℓ" => rationalPrimeSet ℓ
local notation "Gₛ" => galUnramifiedOutside K₀ ℚ̄ Sℓ

instance (priority := 2000) rationalCyclotomicTwistDiscrete (n : ℤ) :
    IsDiscreteRep (gsCyclotomicTwist (K := rationalBaseField) Sℓ ℓ (rationalPrimeSet_contains ℓ) n) :=
  gsCyclotomicTwist_discrete (K := rationalBaseField) Sℓ ℓ (rationalPrimeSet_contains ℓ) n

private def restrictRationalAbsolute : G ℚ ℚ̄ →ₜ* Gₛ :=
  (restrictAbsoluteToGs K₀ ℚ̄ Sℓ).comp
    ⟨rationalAbsoluteEquiv.symm.toMonoidHom, rationalAbsoluteEquiv_symm_continuous⟩

private theorem restrictRationalAbsolute_surjective : Function.Surjective (restrictRationalAbsolute ℓ) :=
  (restrictAbsoluteToGs_surjective K₀ ℚ̄ Sℓ).comp rationalAbsoluteEquiv.symm.surjective

private theorem restrictRationalAbsolute_apply (g : G ℚ ℚ̄) (x : maxUnramifiedOutside K₀ ℚ̄ Sℓ) :
    (restrictRationalAbsolute ℓ g x : ℚ̄) = g (x : ℚ̄) :=
  AlgEquiv.restrictNormal_commutes (rationalAbsoluteEquiv.symm g) _ x

private theorem restrictRationalAbsolute_residue (g : G ℚ ℚ̄) :
    gsCyclotomicResidue (K := rationalBaseField) Sℓ ℓ (rationalPrimeSet_contains ℓ) (restrictRationalAbsolute ℓ g) =
      rationalCyclotomicResidue ℚ̄ ℓ g :=
  gsCyclotomicResidue_eq_rational (K := rationalBaseField) Sℓ ℓ (rationalPrimeSet_contains ℓ) g
    (restrictRationalAbsolute ℓ g) (restrictRationalAbsolute_apply ℓ g)

private theorem valuation_prime_lt_one_iff (A : ValuationSubring ℚ̄)
    (v : HeightOneSpectrum (𝓞 K₀)) (hA : IsPlaceOver A v) :
    A.valuation (ℓ : ℚ̄) < 1 ↔ ((ℓ : ℕ) : 𝓞 K₀) ∈ v.asIdeal := by
  have h := hA ((ℓ : ℕ) : 𝓞 K₀)
  change A.valuation (algebraMap K₀ ℚ̄ (ℓ : K₀)) < 1 ↔ _ at h
  simpa only [map_natCast] using h

private theorem restrictRationalAbsolute_away (A : ValuationSubring ℚ̄)
    (hA : ¬ A.valuation (ℓ : ℚ̄) < 1) (g : G ℚ ℚ̄) (hg : g ∈ Ine (F := ℚ) A) :
    restrictRationalAbsolute ℓ g = 1 := by
  have hg' := liftRational_mem_Ine A hg
  change restrictAbsoluteToGs K₀ ℚ̄ Sℓ (rationalAbsoluteEquiv.symm g) = 1
  by_cases hTop : A = ⊤
  · rw [(UpperTheory.V.Base.places K₀ ℚ̄ ℓ A).2.1 hTop |>.1, Subgroup.mem_bot] at hg'
    rw [hg', map_one]
  obtain ⟨v, hv⟩ := (UpperTheory.V.Base.places K₀ ℚ̄ ℓ A).1 hTop
  have hvS : v ∉ Sℓ := by
    intro hs
    change v = rationalPrimePlace ℓ at hs
    apply hA
    apply (valuation_prime_lt_one_iff ℓ A v hv).2
    rw [hs]
    exact mem_rationalPrimePlace ℓ
  exact restrictAbsoluteToGs_eq_one_of_inertia K₀ ℚ̄ Sℓ ℓ v hvS A hv _ hg'

/-- Vanishing of the canonical cyclotomic class-group component forces
vanishing of continuous degree-two cohomology over the rational field
with weight `63` and ramification allowed only at the coefficient prime. -/
theorem rationalCyclotomicH2Twist63SubsingletonOfClassWeightZero (hOdd : 2 < ℓ)
    (C : IntermediateField ℚ ℚ̄) [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (hWeight : ∀ v : cyclotomicWeightSpace62 (cyclotomicClassGroupAction ℚ̄ ℓ C), v = 0) :
    Subsingleton (cohomology (gsCyclotomicTwist (K := rationalBaseField) Sℓ ℓ (rationalPrimeSet_contains ℓ) 63) 2) := by
  classical
  let v₀ : Sℓ := default
  let ιs (v : Sℓ) : ℚ̄ →ₐ[K₀] Kbar (v : HeightOneSpectrum (𝓞 K₀)) := IsAlgClosed.lift
  let A₀ : ValuationSubring ℚ̄ :=
    (GlobalTheory.LocEmbExist.intValRing (v₀ : HeightOneSpectrum (𝓞 K₀))).comap (ιs v₀).toRingHom
  have hι : IsLocEmb A₀ v₀.1 (ιs v₀) := fun _ => Iff.rfl
  have hMem (x : K₀) : algebraMap K₀ ℚ̄ x ∈ A₀ ↔ v₀.1.valuation K₀ x ≤ 1 := by
    rw [hι, AlgHom.commutes]
    exact GlobalTheory.LocEmbExist.isIntegral_algebraMap_iff v₀.1 x
  have hPlace : IsPlaceOver A₀ v₀.1 := by
    intro x
    rw [GlobalTheory.LocEmbExist.valuation_lt_one_iff_of_mem_iff A₀ v₀.1 hMem]
    exact v₀.1.valuation_lt_one_iff_mem (K := K₀) x
  have hAt : A₀.valuation (ℓ : ℚ̄) < 1 :=
    (valuation_prime_lt_one_iff ℓ A₀ v₀.1 hPlace).2 (mem_rationalPrimePlace ℓ)
  obtain ⟨θ, _, _, hθ⟩ := GlobalTheory.LocDec.decomposition_mulEquiv_galLoc
    K₀ ℚ̄ A₀ v₀.1 hPlace (ιs v₀) hι
  have hLift (g : G ℚ ℚ̄) (hg : g ∈ Dec (F := ℚ) A₀) :
      ∃ u : GalLoc v₀.1, gsFinFamily (F := K₀) Sℓ ιs v₀ u = restrictRationalAbsolute ℓ g := by
    let t : Dec (F := K₀) A₀ := ⟨rationalAbsoluteEquiv.symm g, liftRational_mem_Dec A₀ hg⟩
    refine ⟨θ t, AlgEquiv.ext fun y => ?_⟩
    apply Subtype.ext
    apply (ιs v₀).injective
    exact (gsFinFamily_apply (F := K₀) Sℓ ιs v₀ (θ t) y).trans
      ((show (θ t) ((ιs v₀) (y : ℚ̄)) = (ιs v₀) (g (y : ℚ̄)) from hθ t (y : ℚ̄)).trans
        (congrArg (ιs v₀) (restrictRationalAbsolute_apply ℓ g y).symm))
  have hCover (A : ValuationSubring ℚ̄) (hA : A.valuation (ℓ : ℚ̄) < 1) :
      ∃ (v : Sℓ) (a : G ℚ ℚ̄), ∀ g ∈ Dec (F := ℚ) A,
        ∃ u, gsFinFamily (F := K₀) Sℓ ιs v u = restrictRationalAbsolute ℓ (a * g * a⁻¹) := by
    obtain ⟨a, ha, _⟩ := (UpperTheory.V.Chr.placesQ ℚ̄).2.2 ℓ A A₀ Fact.out hA hAt
    refine ⟨v₀, a⁻¹, fun g hg => ?_⟩
    simpa only [inv_inv] using hLift (a⁻¹ * g * a) (ha g hg)
  let π := gsCyclotomicResidue (K := rationalBaseField) Sℓ ℓ (rationalPrimeSet_contains ℓ)
  have hLocal : Function.Surjective (fun u : GalLoc v₀.1 => π (gsFinFamily (F := K₀) Sℓ ιs v₀ u)) := by
    intro a
    obtain ⟨g, hg⟩ := rationalCyclotomicResidue_surjective ℚ̄ ℓ a
    obtain ⟨s, hs, he⟩ := GlobalTheory.CycInertia.cycZ_Ine_surjective ℚ̄ ℓ A₀ hAt (cycZ ℚ ℚ̄ ℓ g)
    obtain ⟨u, hu⟩ := hLift s (Ine_le_Dec A₀ hs)
    refine ⟨u, ?_⟩
    change gsCyclotomicResidue (K := rationalBaseField) Sℓ ℓ (rationalPrimeSet_contains ℓ) (gsFinFamily (F := K₀) Sℓ ιs v₀ u) = a
    rw [hu, restrictRationalAbsolute_residue, ← hg]
    exact congrArg (Units.map (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ).toMonoidHom) he
  let M := gsCyclotomicTwist (K := rationalBaseField) Sℓ ℓ (rationalPrimeSet_contains ℓ) (-62)
  letI : IsDiscreteRep M :=
    gsCyclotomicTwist_discrete (K := rationalBaseField) Sℓ ℓ (rationalPrimeSet_contains ℓ) (-62)
  let e := rankOneIntCoordinate π (-62)
  have hAct (g : G ℚ ℚ̄) (m : M) :
      e (M.ρ (restrictRationalAbsolute ℓ g) m) = residualSelmerCharacter ℚ̄ ℓ 62 g * e m := by
    rw [show e (M.ρ (restrictRationalAbsolute ℓ g) m) =
      (gsCyclotomicResidue (K := rationalBaseField) Sℓ ℓ (rationalPrimeSet_contains ℓ) (restrictRationalAbsolute ℓ g) ^
        (-62 : ℤ) : (ZMod ℓ)ˣ).val * e m from rankOneIntCoordinate_action π (-62) _ m,
      restrictRationalAbsolute_residue, residualSelmerCharacter_eq_residueTwist] <;> rfl
  have hSha := shaOneSubsingletonOfCyclotomicClassVanishing62 ℚ̄ ℓ hOdd C hWeight
    (restrictRationalAbsolute ℓ) (restrictRationalAbsolute_surjective ℓ) (gsFinFamily (F := K₀) Sℓ ιs) M e hAct
    (restrictRationalAbsolute_away ℓ) hCover
  exact gsCohomologyTwist63SubsingletonOfShaTwistNeg62 (K := rationalBaseField) Sℓ ℓ (rationalPrimeSet_contains ℓ) ιs v₀
    (fun _ => Subsingleton.elim _ _) ((Fact.out : ℓ.Prime).odd_of_ne_two (by omega)) hSha hLocal

#print axioms rationalCyclotomicH2Twist63SubsingletonOfClassWeightZero

end

end K124
