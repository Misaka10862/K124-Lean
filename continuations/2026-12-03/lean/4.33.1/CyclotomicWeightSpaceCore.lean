import ClassGroupModPrimeCore
namespace K124
open NumberField
/-- The common weight-`(-62)` eigenspace for the cyclotomic action. -/
def cyclotomicWeightSpace62 {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] [NumberField C]
    (ρ : (ZMod ℓ)ˣ →* ClassGroupModPrime ℓ C ≃ₗ[ZMod ℓ] ClassGroupModPrime ℓ C) :
    Submodule (ZMod ℓ) (ClassGroupModPrime ℓ C) where
  carrier := {v | ∀ a : (ZMod ℓ)ˣ, ρ a v = (((a ^ (-(62 : ℤ))) : (ZMod ℓ)ˣ) : ZMod ℓ) • v}
  zero_mem' := by
    intro a
    rw [map_zero, smul_zero]
  add_mem' {x y} hx hy := by
    intro a
    rw [map_add, hx a, hy a, smul_add]
  smul_mem' k x hx := by
    intro a
    rw [map_smul, hx a, smul_comm]

end K124
