module

public import TruthMines.Results.AdderCube.Tails

/-!
# The dual inequality on the cyclic group of order four
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

open AdderSquare (sym)

namespace Index

variable (v : Index)

private theorem homogeneous (hq : v.q ≤ 3) {x : ℝ} (hx : 0 < x) (y z : ℝ) :
    (sym v.q x y + sym v.q x z)/2 ≤ v.bend*(v.quad x y z)^(v.q/2) := by
  have he : x^2*v.quad 1 (y/x) (z/x) = v.quad x y z := by
    have := v.delta_pos
    unfold quad
    field_simp
  have hh := mul_le_mul_of_nonneg_left (v.full_range hq (y/x) (z/x))
    (rpow_nonneg hx.le v.q)
  rw [← mul_div_assoc, mul_add, ← sym_mul hx.le, ← sym_mul hx.le, mul_one,
    mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hx.ne', mul_left_comm,
    show x^v.q = (x^2)^(v.q/2) by rw [AdderSquare.sq_power, abs_of_pos hx],
    ← mul_rpow (sq_nonneg _) (v.quad_nonneg _ _ _), he] at hh
  exact hh

private theorem all_real (hq : v.q ≤ 3) (x y z : ℝ) :
    (sym v.q x y + sym v.q x z)/2 ≤ v.bend*(v.quad x y z)^(v.q/2) := by
  let L (w : ℝ) := (sym v.q w |y| + sym v.q w |z|)/2
  let R (w : ℝ) := v.bend*(v.quad w |y| |z|)^(v.q/2)
  have hp := v.q_pos
  have hL : Continuous L := by unfold L sym; fun_prop
  have hR : Continuous R := by unfold R quad; fun_prop
  have h : Set.Ioi 0 ⊆ {w | L w ≤ R w} := fun _ hw ↦ v.homogeneous hq hw |y| |z|
  have hh : Set.Ici 0 ⊆ {w | L w ≤ R w} := by
    rw [← closure_Ioi]
    exact closure_minimal h (isClosed_le hL hR)
  have he : L |x| ≤ R |x| := hh (Set.mem_Ici.mpr (abs_nonneg x))
  simpa only [L, R, AdderSquare.sym_abs, quad, sq_abs] using he

/-- After taking the two symmetric pairs of dual entries, their displacements are
y+z and y−z. The quadratic cost on the right is fixed by the phase weights. -/
theorem four_cycle (hq : v.q ≤ 3) (x y z E : ℝ) (hE : 0 ≤ E)
    (he : v.quad x (y+z) (y-z) = v.alpha*E) :
    |x-y-z|^v.q + |x+y-z|^v.q + |x+y+z|^v.q + |x-y+z|^v.q ≤
      v.m^v.q*v.Z*E^(v.q/2) := by
  have h := v.all_real hq x (y+z) (y-z)
  rw [he, mul_rpow v.alpha_pos.le hE, sym, sym, ← add_assoc, ← sub_sub,
    ← add_sub_assoc, show x-(y-z) = x-y+z by ring] at h
  rw [← v.bend_factor]
  linarith only [h]

end Index

end TruthMines.Results.AdderCube
