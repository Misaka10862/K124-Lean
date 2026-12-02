import CyclotomicPlusClassEndpoint
import Fermat.FiveHundredEightySeven.SinnottKummer
import Fermat.SixHundredSeven.SinnottKummer

open NumberField
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace K124

/-- A kernel element of the Kummer-to-field map must already be zero when the
weight class is zero. The local restrictions of the image vanish independently. -/
theorem integerEtaleH2Weight63_zero_of_class_and_detection (p : ℕ) [Fact p.Prime]
    (hp : 2 < p) (hclass : canonicalClassWeight63Vanishes p)
    (hfield : fieldEtaleBrauerDetectedAway p) : Subsingleton (integerEtaleH2Twist63 p) := by
  have hi := (cyclotomicCover_generic_Brauer_injective p hp).comp
    (etale63ToCoverBrauer_injective_of_classWeight p hclass)
  apply subsingleton_of_forall_eq 0
  intro x
  apply hi
  change etale63ToCyclotomicFieldBrauer p x = etale63ToCyclotomicFieldBrauer p 0
  rw [map_zero]
  exact hfield _ (etale63ToCyclotomicFieldBrauer_p_torsion p x)
    (fun v hv => etale63ToCyclotomicFieldBrauer_locally_zero_away p v hv x)

private theorem classInput587or607 (p : ℕ) [Fact p.Prime] (hp : p = 587 ∨ p = 607) :
    ¬ p ∣ classNumber (maximalRealSubfield (CyclotomicField p ℚ)) := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have hz := IsCyclotomicExtension.zeta_spec p ℚ K
  rcases hp with rfl | rfl
  · exact Fermat.FiveHundredEightySeven.SinnottKummer.not_dvd_classNumber hz
  · exact Fermat.SixHundredSeven.SinnottKummer.not_dvd_classNumber hz

theorem etale63_field_injection_587_or_607 (p : ℕ) [Fact p.Prime] (h : p = 587 ∨ p = 607) :
    Function.Injective (etale63ToCyclotomicFieldBrauer p) :=
  etale63ToCyclotomicFieldBrauer_injective_of_plus p (by omega) (classInput587or607 p h)

/-- The actual mod-p quotient of the original Quillen group at either prime:
only detection and the comparison injection at that prime enter this conclusion. -/
theorem quillenQuotient_587_or_607 (p : ℕ) [Fact p.Prime] (h : p = 587 ∨ p = 607)
    (hfield : fieldEtaleBrauerDetectedAway p)
    (comp : NsmulQuotient p IntegerK124 →+ integerEtaleH2Twist63 p)
    (hi : Function.Injective comp) : Subsingleton (NsmulQuotient p IntegerK124) := by
  have hp : 2 < p := by omega
  have hE := integerEtaleH2Weight63_zero_of_class_and_detection p hp
    (canonicalClassWeight63Vanishes_of_plus p hp (classInput587or607 p h)) hfield
  exact ⟨fun x y => hi (hE.elim _ _)⟩

#print axioms etale63_field_injection_587_or_607
#print axioms quillenQuotient_587_or_607
end K124
