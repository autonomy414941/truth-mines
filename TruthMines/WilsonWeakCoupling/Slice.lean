module

public import TruthMines.WilsonWeakCoupling.Path
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.FixedBox

/-!
# Identifying the spatial cube with the Wilson time slice
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open WilsonTransfer WilsonThermal

/-- Periodic spatial cube, with the time slice convention used for
the original Wilson transfer. -/
abbrev cube (L : ℕ) : Fin 3 → ℕ := fun _ => L
abbrev Slice (L : ℕ) := SliceSpace (cube L) 2
abbrev Face (L : ℕ) := {p : Plaquette4D (sliceLengths (cube L)) // p.1.2.1 ≠ 0}
abbrev Plane := {ij : Fin 3 × Fin 3 // ij.1 < ij.2}

variable (L : ℕ)

def siteEquiv : Site L ≃ Site4D (sliceLengths (cube L)) where
  toFun x := Fin.cons (α := fun i => ZMod (sliceLengths (cube L) i)) 0 x
  invFun y i := y i.succ
  left_inv _ := rfl
  right_inv y := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact Subsingleton.elim (α := ZMod 1) _ _

theorem site_shift (x : Site L) (i : Fin 3) :
    shiftSite (siteEquiv L x) i.succ = siteEquiv L (x + axis L i) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [shiftSite, Function.update_of_ne i.succ_ne_zero.symm]
    rfl
  · by_cases h : k = i
    · subst k
      rw [shiftSite, Function.update_self]
      change x i + 1 = x i + axis L i i
      rw [axis_apply]
    · rw [shiftSite, Function.update_of_ne (mt Fin.succ_inj.mp h)]
      change x k = x k + axis L i k
      rw [axis_ne h, add_zero]

def linkEquiv : Fin 3 × Site L ≃ SliceLink (cube L) where
  toFun p := ⟨(siteEquiv L p.2,p.1.succ),p.1.succ_ne_zero⟩
  invFun e := (e.1.2.pred e.2, (siteEquiv L).symm e.1.1)
  left_inv p := by simp
  right_inv e := by
    apply Subtype.ext
    simp

theorem both_ne (p : Face L) : p.1.1.2.2 ≠ 0 :=
  (lt_of_le_of_lt (Fin.zero_le _) p.1.2).ne'

def faceEquiv : Plane × Site L ≃ Face L where
  toFun p := ⟨⟨(siteEquiv L p.2,p.1.1.1.succ,p.1.1.2.succ),
    Fin.succ_lt_succ_iff.mpr p.1.2⟩,p.1.1.1.succ_ne_zero⟩
  invFun e := (⟨(e.1.1.2.1.pred e.2, e.1.1.2.2.pred (both_ne L e)),
    (Fin.pred_lt_pred_iff (ha := e.2) (hb := both_ne L e)).mpr e.1.2⟩, (siteEquiv L).symm e.1.1.1)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      simp
    · simp
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    simp

variable [NeZero L]

theorem link_count : Fintype.card (SliceLink (cube L)) = 3 * L^3 := by
  rw [← Fintype.card_congr (linkEquiv L), Fintype.card_prod, Fintype.card_fin, sites]

theorem face_count : Fintype.card (Face L) = 3 * L^3 := by
  rw [← Fintype.card_congr (faceEquiv L), Fintype.card_prod, sites,
    show Fintype.card Plane = 3 by decide]

variable {L}

def spatial (V : Slice L) : Field L := fun i x => V (linkEquiv L (i,x))

def slice (U : Field L) : Slice L :=
  fun e => U ((linkEquiv L).symm e).1 ((linkEquiv L).symm e).2

omit [NeZero L] in
theorem spatial_slice (U : Field L) : spatial (slice U) = U := by
  funext i x
  simp [spatial, slice]

omit [NeZero L] in
theorem slice_one : slice (1 : Field L) = 1 := rfl

def faceDefect (V : Slice L) (p : Face L) : ℝ :=
  1 - halfTrace (plaquetteHolonomy (sliceLift V) p.1)

omit [NeZero L] in
theorem face_bend (V : Slice L) (p : Plane) (x : Site L) :
    bend (spatial V) p.1.1 p.1.2 x ^ 2 = 2 * faceDefect V (faceEquiv L (p,x)) := by
  rw [bend, chord_sq, mul_inv_rev, faceDefect, plaquetteHolonomy]
  simp only [faceEquiv, Equiv.coe_fn_mk, sliceLift, site_shift,
    ← mul_assoc]
  rfl

theorem spatial_sum (V : Slice L) (β : ℝ) :
    spatialActionOnSlice β (sliceLift V) = β * ∑ p : Face L, faceDefect V p := by
  simp only [spatialActionOnSlice, faceDefect, halfTrace, Nat.cast_ofNat]

theorem space_nonneg (V : Slice L) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ spatialActionOnSlice β (sliceLift V) := by
  rw [spatial_sum]
  exact mul_nonneg hβ (Finset.sum_nonneg fun _ _ => defect_nonneg _)

end TruthMines.WilsonWeakCoupling
