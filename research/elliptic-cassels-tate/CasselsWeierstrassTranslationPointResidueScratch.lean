import CasselsWeierstrassTranslationResidueScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassTranslationPointResidueScratch

open WeierstrassCurve Affine
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassTranslationScratch
open CasselsWeierstrassInfinityValuationScratch CasselsWeierstrassTranslationResidueScratch
open scoped Classical WithZero

variable {F : Type} [Field F] [IsAlgClosed F]
variable (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "L" => W.FunctionField

/-- The pullback by an actual affine point translation takes the
coordinate functions to elements with that point's residues at O. -/
theorem infinity_residue_of_translation_coordinates {a b : F} (hab : W.Nonsingular a b) :
    let t := translation W (Point.some a b hab)
    infinityValuation W (t (genericX W)-algebraMap F L a) < 1 ∧
      infinityValuation W (t (genericY W)-algebraMap F L b) < 1 := by
  let x := genericX W
  let y := genericY W
  let a' := algebraMap F L a
  let b' := algebraMap F L b
  let t := translationHom W (Point.some a b hab)
  have hnx : x ≠ a' := by
    intro he
    apply genericX_transcendental W
    change IsAlgebraic F x
    rw [he]
    exact isIntegral_algebraMap.isAlgebraic
  have h := translationHom_on_generic W (Point.some a b hab)
  have hbad : ¬(a' = x ∧ b' = (W.baseChange L).negY x y) :=
    fun he => hnx he.1.symm
  have hs : (W.baseChange L).slope a' x b' y = (y-b')/(x-a') := by
    rw [Affine.slope_of_X_ne hnx.symm,
      show b'-y = -(y-b') by ring,show a'-x = -(x-a') by ring,neg_div_neg_eq]
  letI : (W.baseChange L).IsElliptic :=
    inferInstanceAs (W.map (algebraMap F L)).IsElliptic
  have ha' : (W.baseChange L).Nonsingular a' b' :=
    (W.map_nonsingular (RingHom.injective (algebraMap F L)) a b).2 hab
  have hg : (W.baseChange L).Nonsingular x y :=
    (Affine.equation_iff_nonsingular (W := W.baseChange L)).1 (generic_equation W)
  change Point.some (t x) (t y) _ = Point.some x y hg + Point.some a' b' ha' at h
  have hAdd := Point.add_some (W := W.baseChange L) (h₁ := ha') (h₂ := hg) hbad
  have hEq := h.trans ((add_comm _ _).trans hAdd)
  have hh := Point.some.inj hEq
  rw [hs] at hh
  obtain ⟨hx,hy⟩ := hh
  change infinityValuation W (t x-a') < 1 ∧ infinityValuation W (t y-b') < 1
  rw [hx,hy]
  exact genericSecant_coordinates_residue W hab

#print axioms infinity_residue_of_translation_coordinates

end CasselsWeierstrassTranslationPointResidueScratch
