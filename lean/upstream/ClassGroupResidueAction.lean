import ClassGroupRingAction
import SelmerFromClassEigenvector
import Batteries.Tactic.OpenPrivate

namespace K124

open NumberField IsDedekindDomain
open private classGroupMultiples from SelmerFromClassEigenvector
open scoped Pointwise nonZeroDivisors

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

noncomputable section

variable (ℓ : ℕ) (K : Type) [Field K]

local notation "Cl" => ClassGroup (𝓞 K)
local notation "Q" => ClassGroupModPrime ℓ K

private def classGroupAddEquiv (e : MulAut Cl) : Additive Cl ≃+ Additive Cl :=
  { e.toEquiv with map_add' := e.map_mul }

private theorem multiplesPreserved (e : Additive Cl ≃+ Additive Cl) :
    (classGroupMultiples ℓ K).map e.toAddMonoidHom = classGroupMultiples ℓ K := by
  ext a
  change (∃ x ∈ classGroupMultiples ℓ K, e x = a) ↔ a ∈ classGroupMultiples ℓ K
  constructor
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    refine ⟨e y, ?_⟩
    change ℓ • e y = e (ℓ • y)
    rw [map_nsmul]
  · rintro ⟨y, rfl⟩
    refine ⟨ℓ • e.symm y, ⟨e.symm y, rfl⟩, ?_⟩
    change e (ℓ • e.symm y) = ℓ • y
    rw [map_nsmul, e.apply_symm_apply]

/-- Reduce a class group automorphism on the mod-prime quotient. -/
def classGroupResidueEquiv (e : MulAut Cl) : Q ≃ₗ[ZMod ℓ] Q :=
  let u := classGroupAddEquiv K e
  let q' : Q ≃+ Q := QuotientAddGroup.congr (classGroupMultiples ℓ K)
    (classGroupMultiples ℓ K) u (multiplesPreserved ℓ K u)
  LinearEquiv.ofBijective (q'.toAddMonoidHom.toZModLinearMap ℓ) q'.bijective

theorem classGroupResidueEquiv_on_class (e : MulAut Cl) (a : Cl) :
    classGroupResidueEquiv ℓ K e (classGroupResidue ℓ K (Additive.ofMul a)) =
      classGroupResidue ℓ K (Additive.ofMul (e a)) := by
  rfl

def classGroupResidueAction : MulAut Cl →* (Q ≃ₗ[ZMod ℓ] Q) where
  toFun := classGroupResidueEquiv ℓ K
  map_one' := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := classGroupResidue_surjective ℓ K x
    change classGroupResidueEquiv ℓ K 1 (classGroupResidue ℓ K (Additive.ofMul a.toMul)) = _
    rw [classGroupResidueEquiv_on_class]
    rfl
  map_mul' f g := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := classGroupResidue_surjective ℓ K x
    change classGroupResidueEquiv ℓ K (f * g) (classGroupResidue ℓ K (Additive.ofMul a.toMul)) =
      classGroupResidueEquiv ℓ K f (classGroupResidueEquiv ℓ K g (classGroupResidue ℓ K (Additive.ofMul a.toMul)))
    rw [classGroupResidueEquiv_on_class, classGroupResidueEquiv_on_class, classGroupResidueEquiv_on_class]
    rfl

#print axioms classGroupResidueAction

end

end K124
