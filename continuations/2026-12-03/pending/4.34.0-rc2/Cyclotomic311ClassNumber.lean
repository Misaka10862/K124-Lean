import Cyclotomic311PrimeSupport
import Cyclotomic311Minkowski

noncomputable section
namespace K124.Period311
open NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
local instance : Fact (Nat.Prime 311) := ⟨by decide⟩

/-- The class number of the degree-five character field inside any prime-cyclotomic model. -/
theorem characterField_classNumber_one (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {311} ℚ K] : classNumber (weight63FixedField 311 K) = 1 :=
  classNumber_one_of_norm_witnesses_311
    (has_all_required_norms (IsCyclotomicExtension.zeta_spec 311 ℚ K))

#print axioms characterField_classNumber_one
end K124.Period311
