module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.Minors9
public import TruthMines.ChowdhuryArcMatrixRankSeparation.Orbits9

/-! # The two representatives are eight-arcs -/

@[expose] public section

open Matrix Finset TruthMines.ArcMatrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

private def firstParameter (r : Fin 2) (i : Fin 5) := decodeK9 (((orbitRep r)[i.val]!).1.val)
private def secondParameter (r : Fin 2) (i : Fin 5) := decodeK9 (((orbitRep r)[i.val]!).2.val)

set_option maxRecDepth 20000 in
private theorem all_rep_minors : ∀ (r : Fin 2) (R : Fin 256) (u : Fin 8),
    (labelSet R.val).card = 4 → ¬ R.val.testBit u.val →
    MinorExpr.eval (firstParameter r) (secondParameter r) (MinorExpr.formula R u) ≠ 0 := by
  decide +kernel

private theorem rep_minor_ne_zero (r : Fin 2) (C : Row 8 4) (u : Fin 8) (hu : u ∉ C.val) :
    minor (orbitFrame (orbitRep r)) C u ≠ 0 := by
  obtain ⟨R,hR⟩ := mask_covers C.val
  have hc : (labelSet R.val).card = 4 := hR ▸ C.property
  have hbits : ¬ R.val.testBit u.val := fun h => hu (hR ▸ (mem_label _ _).mpr h)
  have he : (⟨_,hc⟩ : Row 8 4) = C := Subtype.ext hR
  have hn := all_rep_minors r R u hc hbits
  rw [MinorExpr.eval_formula _ _ _ _ hc hbits, labelAt_eq R hc] at hn
  rw [← he]
  exact hn

/-- Every ordering of five distinct labels in either representative has nonzero determinant. -/
theorem orbitRep_isArc (r : Fin 2) : IsArc (orbitFrame (orbitRep r)) := by
  classical
  refine ⟨by decide, fun f => ?_⟩
  let t : Fin 4 ↪ Fin 8 := (Fin.succEmb 4).trans f
  let C : Row 8 4 := ⟨univ.map t, by simp⟩
  have hu : f 0 ∉ C.val := by
    intro h
    obtain ⟨j, _, hj⟩ := mem_map.mp h
    exact j.succ_ne_zero (f.injective hj)
  let g : Fin 5 → Fin 8 := Fin.cons (f 0) (C.val.orderEmbOfFin C.property)
  have hg : Function.Injective g :=
    Fin.cons_injective_of_injective (by rw [range_orderEmbOfFin]; exact hu)
      (C.val.orderEmbOfFin C.property).injective
  have hr : ∀ i, ∃ j, f j = g i := Fin.cases ⟨0,rfl⟩ (fun i => by
    have hi := C.val.orderEmbOfFin_mem C.property i
    obtain ⟨j, _, hj⟩ := mem_map.mp hi
    exact ⟨j.succ, hj⟩)
  choose σ hσ using hr
  have hi : Function.Injective σ := fun i j h => hg (by rw [← hσ i, ← hσ j, h])
  let e : Equiv.Perm (Fin 5) := Equiv.ofBijective σ ⟨hi, Finite.surjective_of_injective hi⟩
  let v := orbitFrame (orbitRep r)
  have hm : v.submatrix g id = (v.submatrix f id).submatrix e id := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun k => v k j) (hσ i).symm
  intro h
  apply rep_minor_ne_zero r C (f 0) hu
  change (v.submatrix g id).det = 0
  rw [hm, Matrix.det_permute]
  simp [v, h]

end TruthMines.ChowdhuryArcMatrixRankSeparation
