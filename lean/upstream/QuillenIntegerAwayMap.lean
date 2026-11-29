import QuillenFreeZ
import QuillenAwayGraph

/-! The map from the original integer Quillen model to the localized free-module model. -/

namespace K124

open CategoryTheory

noncomputable section

/-- View the original integer roofs as roofs in the ring-parametrized skeleton. -/
def integerQuillenFreeFunctor : QuillenFreeZ ⥤ QuillenFreeOver ℤ where
  obj X := ⟨X.rank⟩
  map f := ⟨f.graph, f.singleValued, f.saturated, f.surjective⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The concrete model over the localization of the integers away from one integer. -/
abbrev IntegerAwayQuillenK (t : ℤ) (n : ℕ) := FreeQuillenK (Localization.Away t) n

/-- Inverting a nonzero integer induces the map on the positive homotopy group of roofs. -/
def integerQuillenAwayMap (t : ℤ) (ht : t ≠ 0) (n : ℕ) :
    IntegerQuillenK n →* IntegerAwayQuillenK t n :=
  SimplicialRealization.classifyingHomotopyMap
    (integerQuillenFreeFunctor ⋙ QuillenFreeOver.awayFunctor t ht)
    QuillenFreeZ.zeroObject n

#print axioms integerQuillenFreeFunctor
#print axioms integerQuillenAwayMap

end

end K124
