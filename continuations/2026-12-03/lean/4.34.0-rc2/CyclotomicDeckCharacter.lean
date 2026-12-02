import CyclotomicIntegerCoverSplit
import CyclotomicInvariantRestriction

open Polynomial AlgebraicGeometry CategoryTheory
noncomputable section
namespace K124

abbrev primeDeckBase (ℓ : ℕ) := Localization.Away (ℓ : ℤ)
abbrev primeDeckAlgebra (ℓ : ℕ) := AdjoinRoot (cyclotomic ℓ (primeDeckBase ℓ))
abbrev primeDeckRoot (ℓ : ℕ) : primeDeckAlgebra ℓ := AdjoinRoot.root _

variable (ℓ : ℕ) [Fact ℓ.Prime]
local instance : IsDomain (primeDeckAlgebra ℓ) := primeIntegerCyclotomicCover_isDomain ℓ

theorem primeDeckRoot_primitive : IsPrimitiveRoot (primeDeckRoot ℓ) ℓ :=
  primeCyclotomicRoot_isPrimitive ℓ (primeDeckBase ℓ) (isUnit_in_integerPrimeInvertedRing ℓ)

def primeDeckPowerHom (u : (ZMod ℓ)ˣ) :
    primeDeckAlgebra ℓ →ₐ[primeDeckBase ℓ] primeDeckAlgebra ℓ :=
  AdjoinRoot.liftAlgHom (cyclotomic ℓ (primeDeckBase ℓ)) (Algebra.ofId _ _)
    ((primeDeckRoot ℓ) ^ (u : ZMod ℓ).val) (by
      change (cyclotomic ℓ (primeDeckBase ℓ)).eval₂ (algebraMap _ _) _ = 0
      rw [← Polynomial.eval_map, Polynomial.map_cyclotomic]
      exact IsPrimitiveRoot.isRoot_cyclotomic (Fact.out : ℓ.Prime).pos
        ((primeDeckRoot_primitive ℓ).pow_of_coprime _ (ZMod.val_coe_unit_coprime u)))

@[simp] theorem primeDeckPowerHom_root (u : (ZMod ℓ)ˣ) :
    primeDeckPowerHom ℓ u (primeDeckRoot ℓ) = (primeDeckRoot ℓ) ^ (u : ZMod ℓ).val :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem primeDeckPowerHom_mul (u v : (ZMod ℓ)ˣ) :
    (primeDeckPowerHom ℓ u).comp (primeDeckPowerHom ℓ v) = primeDeckPowerHom ℓ (u*v) := by
  apply AdjoinRoot.algHom_ext
  change primeDeckPowerHom ℓ u (primeDeckPowerHom ℓ v (primeDeckRoot ℓ)) =
    primeDeckPowerHom ℓ (u*v) (primeDeckRoot ℓ)
  rw [primeDeckPowerHom_root, map_pow, primeDeckPowerHom_root, primeDeckPowerHom_root,
    ← pow_mul, Units.val_mul, ZMod.val_mul]
  simpa only [← (primeDeckRoot_primitive ℓ).eq_orderOf] using
    (pow_mod_orderOf (primeDeckRoot ℓ) ((u : ZMod ℓ).val * (v : ZMod ℓ).val)).symm

theorem primeDeckPowerHom_one : primeDeckPowerHom ℓ 1 = AlgHom.id _ _ := by
  have : Fact (1 < ℓ) := ⟨(Fact.out : ℓ.Prime).one_lt⟩
  apply AdjoinRoot.algHom_ext
  change primeDeckPowerHom ℓ 1 (primeDeckRoot ℓ) = primeDeckRoot ℓ
  simpa only [Units.val_one, ZMod.val_one, pow_one] using primeDeckPowerHom_root ℓ 1

def primeDeckPowerEquiv (u : (ZMod ℓ)ˣ) : primeDeckAlgebra ℓ ≃ₐ[primeDeckBase ℓ] primeDeckAlgebra ℓ :=
  AlgEquiv.ofAlgHom (primeDeckPowerHom ℓ u) (primeDeckPowerHom ℓ u⁻¹)
    (by rw [primeDeckPowerHom_mul, mul_inv_cancel, primeDeckPowerHom_one])
    (by rw [primeDeckPowerHom_mul, inv_mul_cancel, primeDeckPowerHom_one])

/-- All automorphisms of the integral cyclotomic cover are measured by their
exponent on its distinguished root. -/
def primeDeckCharacterEquiv :
    (primeDeckAlgebra ℓ ≃ₐ[primeDeckBase ℓ] primeDeckAlgebra ℓ) ≃* (ZMod ℓ)ˣ := by
  let hζ := primeDeckRoot_primitive ℓ
  let χ := hζ.autToPow (primeDeckBase ℓ)
  apply MulEquiv.ofBijective χ
  constructor
  · intro e f hef
    apply AlgEquiv.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    change e (primeDeckRoot ℓ) = f (primeDeckRoot ℓ)
    exact (hζ.autToPow_spec (primeDeckBase ℓ) e).symm.trans
      ((congrArg (fun u : (ZMod ℓ)ˣ => primeDeckRoot ℓ ^ (u : ZMod ℓ).val) hef).trans
        (hζ.autToPow_spec (primeDeckBase ℓ) f))
  · intro u
    refine ⟨primeDeckPowerEquiv ℓ u, ?_⟩
    apply Units.ext
    apply ZMod.val_injective
    apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    exact (hζ.autToPow_spec (primeDeckBase ℓ) _).trans (primeDeckPowerHom_root ℓ u)

/-- The scheme automorphism induced by the integral exponent action. -/
def primeCyclotomicDeck (u : (ZMod ℓ)ˣ) : Spec (.of (primeDeckAlgebra ℓ)) ≅ Spec (.of (primeDeckAlgebra ℓ)) :=
  Scheme.Spec.mapIso (primeDeckPowerEquiv ℓ u).toRingEquiv.toCommRingCatIso.op

theorem primeCyclotomicDeck_over (u : (ZMod ℓ)ˣ) :
    integerCyclotomicProjection ℓ = (primeCyclotomicDeck ℓ u).hom ≫ integerCyclotomicProjection ℓ := by
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact ((primeDeckPowerEquiv ℓ u).commutes a).symm

set_option maxHeartbeats 1800000 in
theorem baseH2_fixedByCyclotomicUnit (u : (ZMod ℓ)ˣ) (x : integerEtaleH2Twist63 ℓ) :
    let f := integerCyclotomicProjection ℓ
    let T := etaleTateSheaf (integerPrimeInvertedSpec ℓ) ℓ 63
    let y := Stacks.EtaleCohomology.etaleCohomologyPullback f
      (𝟙 ((Stacks.EtaleCohomology.smallEtalePullbackAb f).obj T)) 2 x
    deckCohomologyMap f T (primeCyclotomicDeck ℓ u).hom (primeCyclotomicDeck_over ℓ u) 2 y = y :=
  deckCohomologyMap_restriction (integerCyclotomicProjection ℓ) (etaleTateSheaf (integerPrimeInvertedSpec ℓ) ℓ 63)
    (primeCyclotomicDeck ℓ u).hom (primeCyclotomicDeck_over ℓ u) 2 x

#print axioms primeDeckCharacterEquiv
#print axioms primeCyclotomicDeck_over
#print axioms baseH2_fixedByCyclotomicUnit
end K124
