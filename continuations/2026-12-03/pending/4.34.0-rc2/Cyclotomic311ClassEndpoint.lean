import Cyclotomic311ClassNumber
import Weight63ClassEndpoint

noncomputable section
namespace K124.Period311
open NumberField
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
local instance : Fact (Nat.Prime 311) := ⟨by decide⟩

/-- The numerical and number-field certificates instantiated in the precise field of the K124 application. -/
theorem canonical311_classNumber_one : classNumber (canonicalWeight63Field 311) = 1 := by
  let K := CyclotomicField 311 ℚ
  let : NeZero (311 : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {311} ℚ K := CyclotomicField.isCyclotomicExtension 311 ℚ
  exact characterField_classNumber_one K

theorem canonical311_weight_zero : canonicalClassWeight63Vanishes 311 := by
  apply canonicalClassWeight63Vanishes_of_characterField
  rw [canonical311_classNumber_one]
  decide

theorem canonical311_etaleField_injective : Function.Injective (etale63ToCyclotomicFieldBrauer 311) :=
  (cyclotomicCover_generic_Brauer_injective 311 (by decide)).comp
    (etale63ToCoverBrauer_injective_of_classWeight 311 canonical311_weight_zero)

theorem canonical311_quotient_zero
    (d : fieldEtaleBrauerDetectedAway 311)
    (j : NsmulQuotient 311 IntegerK124 →+ integerEtaleH2Twist63 311)
    (hj : Function.Injective j) : Subsingleton (NsmulQuotient 311 IntegerK124) := by
  have z (a : integerEtaleH2Twist63 311) : a = 0 := by
    apply canonical311_etaleField_injective
    rw [map_zero]
    exact d _ (etale63ToCyclotomicFieldBrauer_p_torsion 311 a)
      (fun v hv => etale63ToCyclotomicFieldBrauer_locally_zero_away 311 v hv a)
  exact ⟨fun u v => hj ((z (j u)).trans (z (j v)).symm)⟩

#print axioms characterField_classNumber_one
#print axioms canonical311_classNumber_one
#print axioms canonical311_weight_zero
#print axioms canonical311_etaleField_injective
#print axioms canonical311_quotient_zero
end K124.Period311
