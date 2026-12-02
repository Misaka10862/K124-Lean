import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
namespace K124
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section
def finitePlaceClass {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

end
end K124
