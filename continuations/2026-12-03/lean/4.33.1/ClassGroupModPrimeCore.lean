import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Group.TypeTags.Hom
namespace K124
open NumberField
noncomputable section
variable (ℓ : ℕ) (K : Type) [Field K] [NumberField K]
private def classGroupMultiples : AddSubgroup (Additive (ClassGroup (𝓞 K))) :=
  (ℓ • AddMonoidHom.id (Additive (ClassGroup (𝓞 K)))).range

/-- The quotient of the ideal class group by multiplication by the
coefficient characteristic, written additively. -/
def ClassGroupModPrime : Type :=
  Additive (ClassGroup (𝓞 K)) ⧸ classGroupMultiples ℓ K

instance : AddCommGroup (ClassGroupModPrime ℓ K) :=
  inferInstanceAs (AddCommGroup (Additive (ClassGroup (𝓞 K)) ⧸ classGroupMultiples ℓ K))

instance : Module (ZMod ℓ) (ClassGroupModPrime ℓ K) :=
  QuotientAddGroup.zmodModule (fun x => ⟨x, by simp⟩)

def classGroupResidue : Additive (ClassGroup (𝓞 K)) →+ ClassGroupModPrime ℓ K :=
  QuotientAddGroup.mk' (classGroupMultiples ℓ K)

omit [NumberField K] in
theorem classGroupResidue_surjective : Function.Surjective (classGroupResidue ℓ K) :=
  QuotientAddGroup.mk'_surjective (classGroupMultiples ℓ K)

end
end K124
