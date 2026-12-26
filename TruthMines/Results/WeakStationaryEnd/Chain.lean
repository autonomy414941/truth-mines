module

public import TruthMines.Results.WeakStationaryEnd.Ray
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # Chain rule on the lifted plane -/

namespace Ray
open Disk

variable {f k Z : Field} {g : Sym2Field4} {a R q : ℝ}

lemma dmul (hf : ContDiff ℝ ∞ f) (hk : ContDiff ℝ ∞ k) (v y : Plane) :
    along v (fun u => f u * k u) y = along v f y * k y + f y * along v k y := by
  have hd := ((hf.differentiable (by simp) y).hasFDerivAt).mul
    (hk.differentiable (by simp) y).hasFDerivAt
  unfold along
  change fderiv ℝ (f * k) y v = _
  rw [hd.fderiv]
  simp
  ring

lemma dadd (hf : ContDiff ℝ ∞ f) (hk : ContDiff ℝ ∞ k) (v y : Plane) :
    along v (fun u => f u + k u) y = along v f y + along v k y := by
  have hd := ((hf.differentiable (by simp) y).hasFDerivAt).add
    (hk.differentiable (by simp) y).hasFDerivAt
  unfold along
  change fderiv ℝ (f + k) y v = _
  rw [hd.fderiv]
  rfl

lemma dneg (hf : ContDiff ℝ ∞ f) (v y : Plane) :
    along v (fun u => -f u) y = -along v f y := by
  have hd := (hf.differentiable (by simp) y).hasFDerivAt.neg
  unfold along
  change fderiv ℝ (-f) y v = _
  rw [hd.fderiv]
  rfl

lemma dplanar (hf : ContDiff ℝ ∞ f) (v y : Plane) :
    along v (f ∘ planar) y = along (along v planar y) f (planar y) := by
  unfold along
  rw [fderiv_comp y (hf.differentiable (by simp) _) (smooth_planar.differentiable (by simp) _)]
  rfl

lemma dpx (r θ : ℝ) : along ex planar (r,θ) = (cos θ,sin θ) :=
  (has_x smooth_planar r θ).unique (dx r θ)

lemma dpy (r θ : ℝ) : along ey planar (r,θ) = (r * -sin θ,r * cos θ) :=
  (has_y smooth_planar r θ).unique (dy' r θ)

def vert (Z : Field) := Z ∘ planar

def Admissible (Z : Field) (F : Scalar) := ∀ w, ContDiffAt ℝ ∞ F (loc Z w)

variable {F : Scalar} (H : Graph g R q Z)
include H

lemma smooth_pull (hf : Admissible Z F) : ContDiff ℝ ∞ (pull Z F) :=
  contDiff_iff_contDiffAt.mpr fun y => (hf (planar y)).comp y (smooth_point H).contDiffAt

lemma dpull (hf : Admissible Z F) (v y : Plane) :
    along v (pull Z F) y = (along v planar y).1 * part 0 F (atP Z y) +
      (along v planar y).2 * part 1 F (atP Z y) + along v (vert Z) y * part 2 F (atP Z y) := by
  have hh : ContDiff ℝ ∞ (F ∘ loc Z) :=
    contDiff_iff_contDiffAt.mpr fun w => (hf w).comp w (smooth_liftPt 0 H.smooth.contDiffAt)
  change along v ((F ∘ loc Z) ∘ planar) y = _
  rw [dplanar hh, vert, dplanar H.smooth]
  change along _ (F ∘ liftPt 0 Z) _ = _
  rw [chain_lift ((hf (planar y)).differentiableAt (by simp)) H.smooth.contDiffAt]
  simp only [map_add,map_smul,smul_eq_mul,part,pderiv4,atP,Function.comp_apply,loc]
  rfl

lemma vz (r θ : ℝ) :
    along ex (vert Z) (r,θ) = rad θ (A g 1 (atP Z (r,θ))) (A g 2 (atP Z (r,θ))) ∧
    along ey (vert Z) (r,θ) =
      r * (ang θ (A g 1 (atP Z (r,θ))) (A g 2 (atP Z (r,θ))) + err g Z (r,θ)) := by
  have hh := radial_zero H r θ
  unfold rad defectX defectY at hh
  simp only [vert,dplanar H.smooth,dpx,dpy,atP,loc,Function.comp_apply]
  constructor
  · rw [decomp]
    simp only [smul_eq_mul,rad]
    linear_combination hh
  · rw [decomp]
    simp only [smul_eq_mul,err,ang,defectX,defectY]
    ring

lemma dpr (hf : Admissible Z F) (r θ : ℝ) :
    r * along ex (pull Z F) (r,θ) = dr g r θ (atP Z (r,θ)) F := by
  rw [dpull H hf,dpx,(vz H r θ).1]
  unfold dr rad horizontal
  change r * (cos θ * _ + sin θ * _ + _ * _) =
    r * (cos θ * (part 0 F _ + A g 1 _ * _) + sin θ * (part 1 F _ + A g 2 _ * _))
  ring

lemma dpa (hf : Admissible Z F) (r θ : ℝ) :
    along ey (pull Z F) (r,θ) =
      dy g r θ (atP Z (r,θ)) F + err g Z (r,θ) * dz r (atP Z (r,θ)) F := by
  rw [dpull H hf,dpy,(vz H r θ).2]
  unfold dy dz ang horizontal
  change r * -sin θ * _ + r * cos θ * _ + _ * _ =
    r * (-sin θ * (part 0 F _ + A g 1 _ * _) + cos θ * (part 1 F _ + A g 2 _ * _)) + _
  ring

end Ray
end TruthMines.Results.WeakStationaryEnd
