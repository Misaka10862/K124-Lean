import RankOneCyclotomicTwists
import OnePrimePoitouTate
import RationalCyclotomicResidue
import GroundTheory.ProfiniteCohomology.RestrictedRamification.Finite

namespace K124

open CategoryTheory NumberField IsDedekindDomain Formalism.ConjugateSelfDual
  ReciprocityTheory.Gal GroundTheory.ProfCoh GroundTheory.Global
open PositivityTheory.Lit1.GEN.X (nsmul_intRep)

noncomputable section

set_option maxHeartbeats 3000000

attribute [local instance 2000] Rep.hV2

local notation "ℚ̄" => AlgebraicClosure ℚ

variable {K : FiniteSubfield} (S : Set (HeightOneSpectrum (𝓞 K.1)))
  (ℓ : ℕ) [Fact ℓ.Prime]
  (hS : ∀ v : HeightOneSpectrum (𝓞 K.1), ((ℓ : ℕ) : 𝓞 K.1) ∈ v.asIdeal → v ∈ S)

private abbrev gsField (K : FiniteSubfield) (S : Set (HeightOneSpectrum (𝓞 K.1))) :
    IntermediateField K.1 ℚ̄ := maxUnramifiedOutside K.1 ℚ̄ S

private abbrev gsGroup (K : FiniteSubfield) (S : Set (HeightOneSpectrum (𝓞 K.1))) :=
  galUnramifiedOutside K.1 ℚ̄ S

local notation "L" => gsField K S
local notation "Gₛ" => gsGroup K S

include hS in
private theorem gsRootsCard : Nat.card (rootsOfUnity ℓ L) = ℓ :=
  card_rootsOfUnity_maxUnramifiedOutside K S ℓ (Fact.out : ℓ.Prime).ne_zero
    (fun v hv h => hv (hS v h))

/-- The residue character of the actual restricted Galois group. Its
construction acts on the `ℓ`th roots in the maximal unramified-outside-`S`
extension, which contains all these roots since `S` contains the primes above `ℓ`. -/
def gsCyclotomicResidue : Gₛ →* (ZMod ℓ)ˣ where
  toFun g := modularCyclotomicCharacter L (gsRootsCard S ℓ hS) g.toRingEquiv
  map_one' := map_one (modularCyclotomicCharacter L (gsRootsCard S ℓ hS))
  map_mul' g h := map_mul (modularCyclotomicCharacter L (gsRootsCard S ℓ hS))
    g.toRingEquiv h.toRingEquiv

private theorem gsCyclotomicResidue_apply (g : Gₛ) (t : rootsOfUnity ℓ L) :
    g ((t : Lˣ) : L) = ((t : Lˣ) : L) ^ (gsCyclotomicResidue S ℓ hS g).val.val := by
  exact modularCyclotomicCharacter.spec L (gsRootsCard S ℓ hS) g.toRingEquiv t.property

private theorem gsRoots_action_eq_nsmul (g : Gₛ) (d : gsRoots S ℓ) :
    (gsRoots S ℓ).ρ g d = (gsCyclotomicResidue S ℓ hS g).val.val • d := by
  rw [galRootsOfUnity_ρ_apply]
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  rw [toMul_ofMul, coe_galRootsOfUnityHom_apply]
  change g (((Additive.toMul d : rootsOfUnity ℓ L) : Lˣ) : L) = _
  simpa only [toMul_nsmul, Subgroup.coe_pow, Units.val_pow_eq_pow_val] using
    (gsCyclotomicResidue_apply S ℓ hS g (Additive.toMul d))

def gsRootsCoordinate : gsRoots S ℓ ≃+ ZMod ℓ :=
  (nonempty_addEquiv_gsRoots_of_mem S hS).some

theorem gsRootsCoordinate_action (g : Gₛ) (d : gsRoots S ℓ) :
    gsRootsCoordinate S ℓ hS ((gsRoots S ℓ).ρ g d) =
      (gsCyclotomicResidue S ℓ hS g).val * gsRootsCoordinate S ℓ hS d := by
  rw [gsRoots_action_eq_nsmul S ℓ hS, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem gsRoots_action_factors {g h : Gₛ}
    (hgh : gsCyclotomicResidue S ℓ hS g = gsCyclotomicResidue S ℓ hS h) :
    (gsRoots S ℓ).ρ g = (gsRoots S ℓ).ρ h := by
  apply LinearMap.ext
  intro d
  rw [gsRoots_action_eq_nsmul S ℓ hS, gsRoots_action_eq_nsmul S ℓ hS, hgh]

theorem gsCyclotomicResidue_openKernel : IsOpen ((gsCyclotomicResidue S ℓ hS).ker : Set Gₛ) := by
  let e := gsRootsCoordinate S ℓ hS
  rw [show ((gsCyclotomicResidue S ℓ hS).ker : Set Gₛ) =
      (stabilizer (gsRoots S ℓ).ρ (e.symm 1) : Set Gₛ) by
    ext g
    change gsCyclotomicResidue S ℓ hS g = 1 ↔ (gsRoots S ℓ).ρ g (e.symm 1) = e.symm 1
    have h : e ((gsRoots S ℓ).ρ g (e.symm 1)) = (gsCyclotomicResidue S ℓ hS g).val := by
      rw [show e ((gsRoots S ℓ).ρ g (e.symm 1)) =
        (gsCyclotomicResidue S ℓ hS g).val * e (e.symm 1) from gsRootsCoordinate_action S ℓ hS g _,
        e.apply_symm_apply, mul_one]
    exact ⟨fun hg => e.injective (by rw [h, hg, Units.val_one, e.apply_symm_apply]),
      fun hg => Units.ext (h.symm.trans ((congrArg e hg).trans (e.apply_symm_apply 1)))⟩]
  exact isOpen_stabilizer (gsRoots S ℓ) _

private theorem padicFirstReductionVal (u : ℤ_[ℓ]) :
    (PadicInt.toZModPow 1 u).val = (PadicInt.toZMod u).val := by
  have h := PadicInt.toZMod_spec u
  rw [ZMod.cast_eq_val, PadicInt.maximalIdeal_eq_span_p, ← pow_one (ℓ : ℤ_[ℓ]),
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, map_natCast] at h
  rw [h, ZMod.val_natCast_of_lt]
  simpa only [pow_one] using ZMod.val_lt (PadicInt.toZMod u)

private theorem rationalCyclotomicResidue_primitiveRoot
    (σ : G ℚ ℚ̄) {ζ : ℚ̄} (hζ : IsPrimitiveRoot ζ ℓ) :
    σ ζ = ζ ^ (rationalCyclotomicResidue ℚ̄ ℓ σ).val.val := by
  have h := cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ
    (show ζ ^ ℓ ^ 1 = 1 by simpa only [pow_one] using hζ.pow_eq_one)
  rw [padicFirstReductionVal ℓ] at h
  exact h

/-- Compare the restricted residue character to the rational absolute
one by their action on a primitive root in the restricted field. -/
theorem gsCyclotomicResidue_eq_rational
    (σ : G ℚ ℚ̄) (σS : Gₛ) (hσ : ∀ x : L, (σS x : ℚ̄) = σ (x : ℚ̄)) :
    gsCyclotomicResidue S ℓ hS σS = rationalCyclotomicResidue ℚ̄ ℓ σ := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_maxUnramifiedOutside K S ℓ
    (Fact.out : ℓ.Prime).ne_zero (fun v hv h => hv (hS v h))
  let hℓ0 := (Fact.out : ℓ.Prime).ne_zero
  have hu := hζ.isUnit_unit hℓ0
  have ha := gsCyclotomicResidue_apply S ℓ hS σS
    (⟨(hζ.isUnit hℓ0).unit, hu.mem_rootsOfUnity⟩ : rootsOfUnity ℓ L)
  change σS (↑(hζ.isUnit hℓ0).unit : L) =
    (↑(hζ.isUnit hℓ0).unit : L) ^ (gsCyclotomicResidue S ℓ hS σS).val.val at ha
  rw [IsUnit.unit_spec] at ha
  have hb := congrArg (algebraMap L ℚ̄) ha
  change (σS ζ : ℚ̄) = algebraMap L ℚ̄ (ζ ^ _) at hb
  rw [map_pow, hσ] at hb
  have hζ' := hζ.map_of_injective (algebraMap L ℚ̄).injective
  have hc := rationalCyclotomicResidue_primitiveRoot ℓ σ hζ'
  apply Units.ext
  apply ZMod.val_injective
  exact hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (hb.symm.trans hc)

/-- Integral model of the weight `n` Tate twist of `ZMod ℓ` on `Gₛ`. -/
abbrev gsCyclotomicTwist (n : ℤ) : Rep.{0} (ULift.{0} ℤ) Gₛ :=
  PositivityTheory.Lit1.GEN.X.intRep (rankOneTwist (gsCyclotomicResidue S ℓ hS) n)

instance gsCyclotomicTwist_discrete (n : ℤ) : IsDiscreteRep (gsCyclotomicTwist S ℓ hS n) := by
  letI := rankOneTwist_isDiscrete (gsCyclotomicResidue S ℓ hS) n (gsCyclotomicResidue_openKernel S ℓ hS)
  dsimp only [gsCyclotomicTwist]
  infer_instance

/-- The coefficient module and its dual are concrete Tate twists.
The local input that remains is surjectivity onto the residue character. -/
theorem gsCohomologyTwist63SubsingletonOfShaTwistNeg62 [Fintype S]
    (ιs : ∀ v : S, ℚ̄ →ₐ[K.1] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 K.1)).adicCompletion K.1))
    (v₀ : S) (hSingleton : ∀ v : S, v = v₀) (hOdd : Odd ℓ)
    (hSha : Subsingleton (ptSha (gsFinFamily S ιs) (gsCyclotomicTwist S ℓ hS (-62)) 1))
    (hLocal : Function.Surjective (fun u => gsCyclotomicResidue S ℓ hS (gsFinFamily S ιs v₀ u))) :
    Subsingleton (cohomology (gsCyclotomicTwist S ℓ hS 63) 2) := by
  let π := gsCyclotomicResidue S ℓ hS
  let D := gsRoots S ℓ
  let M := gsCyclotomicTwist S ℓ hS (-62)
  let A := gsCyclotomicTwist S ℓ hS 63
  letI : Finite M := (inferInstance : Finite (ZMod ℓ))
  letI : Subsingleton (cohomology (dualRep D M) 2) :=
    gsCohomologyTwoDualSubsingletonOfShaOneAndLocalQuotient S ιs v₀ hSingleton hS hOdd M
      (nsmul_intRep _) hSha π (fun _ _ => gsRoots_action_factors S ℓ hS)
      (fun _ _ => rankOneInt_action_factors π (-62)) hLocal
  let eD := gsRootsCoordinate S ℓ hS
  have hD : ∀ d : D, ℓ • d = 0 := nsmul_gsRoots S ℓ
  let f := rankOneTateDualCoordinate π (-62) D hD eD
  let e : dualRep D M ≃+ A := f.trans (rankOneIntCoordinate π 63).symm
  have hAct (g : Gₛ) (x : dualRep D M) : e ((dualRep D M).ρ g x) = A.ρ g (e x) := by
    apply (rankOneIntCoordinate π 63).injective
    change (rankOneIntCoordinate π 63) ((rankOneIntCoordinate π 63).symm (f ((dualRep D M).ρ g x))) =
      (rankOneIntCoordinate π 63) ((gsCyclotomicTwist S ℓ hS 63).ρ g ((rankOneIntCoordinate π 63).symm (f x)))
    rw [AddEquiv.apply_symm_apply, rankOneIntCoordinate_action, AddEquiv.apply_symm_apply]
    exact rankOneTateDualCoordinate_action π (-62) D hD eD (gsRootsCoordinate_action S ℓ hS) g x
  exact (cohomologyAddEquivOfEquiv e hAct 2).symm.injective.subsingleton

#print axioms gsCyclotomicResidue_openKernel
#print axioms gsCyclotomicResidue_eq_rational
#print axioms gsCohomologyTwist63SubsingletonOfShaTwistNeg62

end

end K124
