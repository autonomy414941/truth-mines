module

public import TruthMines.Results.OpenErnstMap.Radial
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # The first inhomogeneous Cauchy–Riemann term -/

variable {g : Sym2Field4} {U : Set Vec4} {ψ : Scalar} {p : Vec4} {Z : Height}
  {k : ℕ} {b : ℂ}

open Frozen

namespace Late
variable (h : Late g U ψ p Z k)
include h

lemma defect_product : Order (k+2) (fun w =>
    cr (symb g p) (restriction g ψ p Z) w -
      discrepancyTerm (symb g p) (error g p Z w) * (Xd g 3 p : ℂ)) := by
  have ha := h.model.coef_smooth
  let S := symb g p
  let B := symb g ∘ diskMap Z p
  let V := normal g p Z
  let R := error g p Z
  let d := (Xd g 3 p : ℂ)
  let F := restriction g ψ p Z
  have hd : Order 1 (fun w => B w - S) :=
    one_of_zero (ha.mono fun _ hw => hw.sub contDiffAt_const)
      (by simp [B,S,disk_zero h.lift])
  have hv : Order 1 (fun w => V w - d) :=
    one_of_zero (h.normal_smooth.mono fun _ hw => hw.sub contDiffAt_const)
      (sub_eq_zero.mpr h.normal_center)
  have hx := order_mul_continuous_left h.continuous_rhs
    (mapped (mapped h.delayed Complex.reCLM) Complex.ofRealCLM)
  have hz := order_mul (discrepancy_order ha.self_of_nhds.continuousAt h.gap) hv
  have hr := mapped (mapped h.gap Complex.imCLM) Complex.ofRealCLM
  have hy := complex_diff h.slice_smoothness h.delayed ey
  have he := (order_mul_continuous_left (continuousAt_const (y := d)) hr).sub hy
  have hh := order_mul he hd
  refine ((hx.add hz).add hh).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [h.scalar_disk] with w hw
  change cr (B w) F w = _ + discrepancyTerm (B w) (R w) * V w at hw
  change rhs g (diskMap Z p w) * (X g (diskMap Z p w) : ℂ) +
    discrepancyTerm (B w) (R w) * (V w - d) +
    (d * (R w).im - along ey F w) * (B w - S) = cr S F w - discrepancyTerm S (R w) * d
  rw [← sub_eq_of_eq_add hw]
  simp only [cr,discrepancyTerm]
  ring

lemma source (hb : Order (k+1) (fun w =>
    frozenComponent g p Z 2 w - b * lin (symb g p) w ^ k)) :
    Order (k+2) (fun w => cr (symb g p) (restriction g ψ p Z) w -
      primitive (symb g p) b k (weight g p * Xd g 3 p) w) := by
  refine (h.defect_product.add (order_mul_continuous_left (continuousAt_const (y := (Xd g 3 p : ℂ)))
    (h.error_leading hb))).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with w
  simp only [primitive,Complex.ofReal_mul]
  ring

end Late

end TruthMines.Results.OpenErnstMap
end
