import CyclotomicKernelFixedField
namespace K124
open NumberField
noncomputable section
variable (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
  (ℓ : ℕ) [Fact ℓ.Prime] (C : IntermediateField ℚ Ω)
  [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C]

local notation "Kern" => MonoidHom.ker (rationalCyclotomicResidue Ω ℓ)

def cyclotomicKernelAut : Kern ≃* (Ω ≃ₐ[C] Ω) :=
  (MulEquiv.subgroupCongr (rationalCyclotomicKernel_eq_fixingSubgroup Ω ℓ C)).trans
    C.fixingSubgroupEquiv

end
end K124
