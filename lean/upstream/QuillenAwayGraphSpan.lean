import QuillenAwayGraph

/-! The cleared-denominator construction is scalar extension of the roof graph. -/

namespace K124.QuillenFreeOver

open CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open private awayObj awayGraph ClearedRoof Clears awayRoof from QuillenAwayGraph

variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
variable (t : R) [IsLocalization.Away t S]

private def coordinateImage {X Y : QuillenFreeOver R} (p : ModuleAt Y × ModuleAt X) :
    ModuleAt (awayObj (S := S) Y) × ModuleAt (awayObj (S := S) X) :=
  (fun j => algebraMap R S (p.1 j), fun i => algebraMap R S (p.2 i))

/-- A roof-localization graph is the localized-ring span of its coordinatewise
image. In particular the common-denominator definition implements base extension. -/
theorem awayFunctor_graph_eq_span (ht : t ≠ 0) {X Y : QuillenFreeOver R} (f : X ⟶ Y) :
    (show Roof (awayObj (S := S) X) (awayObj (S := S) Y) from (awayFunctor (S := S) t ht).map f).graph =
      Submodule.span S (coordinateImage (S := S) (X := X) (Y := Y) ''
        (f.graph : Set (ModuleAt Y × ModuleAt X))) := by
  let image := coordinateImage (S := S) (X := X) (Y := Y)
  let support : Set (ModuleAt (awayObj (S := S) Y) × ModuleAt (awayObj (S := S) X)) :=
    image '' (f.graph : Set (ModuleAt Y × ModuleAt X))
  change awayGraph t f = Submodule.span S support
  apply le_antisymm
  · rintro ⟨y, x⟩ ⟨n, b, a, h, hy, hx⟩
    let u := (IsLocalization.Away.algebraMap_pow_isUnit (S := S) t n).unit
    have hClear : (u : S) • (y, x) = image (b, a) := by
      apply Prod.ext <;> funext i
      · change (u : S) * y i = algebraMap R S (b i)
        rw [(IsLocalization.Away.algebraMap_pow_isUnit (S := S) t n).unit_spec]
        exact hy i
      · change (u : S) * x i = algebraMap R S (a i)
        rw [(IsLocalization.Away.algebraMap_pow_isUnit (S := S) t n).unit_spec]
        exact hx i
    have hImage : image (b, a) ∈ support := ⟨(b, a), h, rfl⟩
    have hBase : image (b, a) ∈ Submodule.span S support := Submodule.subset_span hImage
    rw [← hClear] at hBase
    have hUndo := (Submodule.span S support).smul_mem (↑u⁻¹ : S) hBase
    simpa only [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] using hUndo
  · apply Submodule.span_le.2
    rintro _ ⟨⟨b, a⟩, h, rfl⟩
    exact ⟨0, b, a, h, fun _ => by simp [image, coordinateImage],
      fun _ => by simp [image, coordinateImage]⟩

#print axioms awayFunctor_graph_eq_span

end

end K124.QuillenFreeOver
