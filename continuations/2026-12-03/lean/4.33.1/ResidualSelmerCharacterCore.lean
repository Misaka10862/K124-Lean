import ReciprocityTheory.GaloisValuations.Global
namespace K124
noncomputable section
private def integralTwist (Ω : Type) [Field Ω] [CharZero Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (e : ℕ) (g : Ω ≃ₐ[ℚ] Ω) : ℤ_[ℓ] :=
  ((cyclotomicCharacter Ω ℓ g.toRingEquiv ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])

def residualSelmerCharacter (Ω : Type) [Field Ω] [CharZero Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (e : ℕ) (g : Ω ≃ₐ[ℚ] Ω) : ZMod ℓ :=
  PadicInt.toZMod (integralTwist Ω ℓ e g)

end
end K124
