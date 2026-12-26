module

public import TruthMines.Results.WeakStationaryEnd.Cut
public import TruthMines.Results.WeakStationaryEnd.Circle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # Pullback along signed radii

The variables on this plane are the signed radius and the angle.
In particular the one-form calculation is valid at zero radius.
-/

namespace Ray
open Disk

def planar (y : Plane) : Plane := (y.1 * cos y.2, y.1 * sin y.2)

lemma smooth_planar : ContDiff ℝ ∞ planar := by unfold planar; fun_prop

lemma planar_seam (r : ℝ) : planar (r,2*π) = planar (r,0) := by simp [planar]

lemma planar_zero (θ : ℝ) : planar (0,θ) = 0 := by ext <;> simp [planar]

lemma dx (r θ : ℝ) : HasDerivAt (fun s => planar (s,θ)) (cos θ,sin θ) r := by
  have hd : HasDerivAt (fun s => planar (s,θ)) (1 * cos θ,1 * sin θ) r :=
    ((hasDerivAt_id' r).mul_const (cos θ)).prodMk ((hasDerivAt_id' r).mul_const (sin θ))
  simpa only [one_mul] using hd

lemma dy' (r θ : ℝ) : HasDerivAt (fun t => planar (r,t)) (r * -sin θ,r * cos θ) θ :=
  ((Real.hasDerivAt_cos θ).const_mul r).prodMk ((Real.hasDerivAt_sin θ).const_mul r)

variable {f Z : Field} {g : Sym2Field4} {a R q : ℝ}

def atP (Z : Field) := loc Z ∘ planar

def pull (Z : Field) (F : Scalar) := F ∘ atP Z

def err (g : Sym2Field4) (Z : Field) (y : Plane) :=
  ang y.2 (defectX g 0 Z (planar y)) (defectY g 0 Z (planar y))

lemma size_le (Z : Field) (r θ : ℝ) : |r| ≤ 2 * radius (atP Z (r,θ)) := by
  change |r| ≤ 2 * radius (Radial.point (planar (r,θ),Z (planar (r,θ))))
  rw [Radial.radius_eq]
  let m := max |r * cos θ| (max |r * sin θ| |Z (planar (r,θ))|)
  change |r| ≤ 2 * m
  have hx : |r * cos θ| ≤ m := le_max_left _ _
  have hy : |r * sin θ| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm := (abs_nonneg _).trans hx
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h1 h2
  have he : (r*cos θ)^2 + (r*sin θ)^2 = |r|^2 := by
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one,sq_abs]
  nlinarith

lemma has_rad (hf : ContDiff ℝ ∞ f) (r θ : ℝ) :
    HasDerivAt (fun s => f (planar (s,θ)))
      (rad θ (along ex f (planar (r,θ))) (along ey f (planar (r,θ)))) r := by
  have hd := (hf.differentiable (by simp) (planar (r,θ))).hasFDerivAt.comp_hasDerivAt r (dx r θ)
  refine hd.congr_deriv ?_
  exact decomp f (planar (r,θ)) (cos θ,sin θ)

lemma has_ang (hf : ContDiff ℝ ∞ f) (r θ : ℝ) :
    HasDerivAt (fun s => f (planar (r,s)))
      (r * ang θ (along ex f (planar (r,θ))) (along ey f (planar (r,θ)))) θ := by
  have hd := (hf.differentiable (by simp) (planar (r,θ))).hasFDerivAt.comp_hasDerivAt θ (dy' r θ)
  refine hd.congr_deriv ?_
  rw [← along, decomp]
  simp only [smul_eq_mul,ang]
  ring

variable (h : End g R a) (H : Graph g R q Z)
include H

lemma reg (y : Plane) : Regular g {x | R < radius x} (atP Z y) := H.reg _

lemma smooth_point : ContDiff ℝ ∞ (atP Z) := by
  have hh : ContDiff ℝ ∞ (loc Z) := contDiff_iff_contDiffAt.mpr fun _ =>
    smooth_liftPt _ H.smooth.contDiffAt
  exact hh.comp smooth_planar

lemma radial_zero (r θ : ℝ) :
    rad θ (defectX g 0 Z (planar (r,θ))) (defectY g 0 Z (planar (r,θ))) = 0 := by
  by_cases hr : r = 0
  · rw [hr,planar_zero]
    have hx := H.origin ex
    have hy := H.origin ey
    simp only [ex,ey,loc,one_mul,zero_mul,zero_add,add_zero] at hx hy
    simp [rad,defectX,defectY,ex,ey,hx,hy]
  · have hs := H.direction (planar (r,θ))
    rw [decomp,smul_eq_mul,smul_eq_mul] at hs
    refine (mul_eq_zero.mp (show r * rad θ (defectX g 0 Z (planar (r,θ)))
      (defectY g 0 Z (planar (r,θ))) = 0 from ?_)).resolve_left hr
    unfold rad defectX defectY
    unfold loc at hs
    simp only [planar] at hs ⊢
    linear_combination hs

lemma err_zero (θ : ℝ) : err g Z (0,θ) = 0 := by
  have hx := H.origin ex
  have hy := H.origin ey
  simp only [ex,ey,loc,one_mul,zero_mul,zero_add,add_zero] at hx hy
  simp [err,ang,planar_zero,defectX,defectY,ex,ey,hx,hy]

lemma defect_vals (r θ : ℝ) :
    defectX g 0 Z (planar (r,θ)) = -sin θ * err g Z (r,θ) ∧
    defectY g 0 Z (planar (r,θ)) = cos θ * err g Z (r,θ) := by
  have hr := radial_zero H r θ
  unfold rad at hr
  simp only [err,ang]
  have hc := Real.cos_sq_add_sin_sq θ
  constructor
  · linear_combination cos θ * hr - defectX g 0 Z (planar (r,θ)) * hc
  · linear_combination sin θ * hr - defectY g 0 Z (planar (r,θ)) * hc

include h

lemma smooth_defects : ContDiff ℝ ∞ (defectX g 0 Z) ∧ ContDiff ℝ ∞ (defectY g 0 Z) := by
  rw [contDiff_iff_contDiffAt,contDiff_iff_contDiffAt,← forall_and]
  intro w
  exact h.stat.smoothDefects (H.reg w) H.smooth.contDiffAt

lemma smooth_err : ContDiff ℝ ∞ (err g Z) := by
  obtain ⟨hx,hy⟩ := smooth_defects h H
  exact (contDiff_snd.sin.neg.mul (hx.comp smooth_planar)).add
    (contDiff_snd.cos.mul (hy.comp smooth_planar))

lemma err_deriv (r θ : ℝ) :
    r * along ex (err g Z) (r,θ) = errorT g r θ (atP Z (r,θ)) (err g Z (r,θ)) := by
  let w := planar (r,θ)
  obtain ⟨hx,hy⟩ := smooth_defects h H
  have hh := ((has_rad hx r θ).const_mul (-sin θ)).add ((has_rad hy r θ).const_mul (cos θ))
  have he : along ex (err g Z) (r,θ) =
      ang θ (rad θ (along ex (defectX g 0 Z) w) (along ey (defectX g 0 Z) w))
        (rad θ (along ex (defectY g 0 Z) w) (along ey (defectY g 0 Z) w)) :=
    (has_x (smooth_err h H) r θ).unique hh
  have hs : r * along ex (err g Z) (r,θ) + err g Z (r,θ) = -r * diskCurl g 0 Z w := by
    obtain ⟨ha,hb⟩ := h.stat.radial_defect (q := 0) (f := Z) (w := w)
      (H.reg w) H.smooth.contDiffAt (Eventually.of_forall H.direction)
    rw [decomp,smul_eq_mul,smul_eq_mul] at ha hb
    rw [he]
    change r * _ + ang θ (defectX g 0 Z w) (defectY g 0 Z w) = _
    have hwx : w.1 = r * cos θ := rfl
    have hwy : w.2 = r * sin θ := rfl
    rw [hwx,hwy] at ha hb
    unfold ang rad
    linear_combination -sin θ * ha + cos θ * hb - r * diskCurl g 0 Z w *
      Real.cos_sq_add_sin_sq θ
  obtain ⟨hx',hy'⟩ := defect_vals H r θ
  change defectX g 0 Z w = _ at hx'
  change defectY g 0 Z w = _ at hy'
  rw [diskCurl,hx',hy'] at hs
  have hu : atP Z (r,θ) = liftPt 0 Z w := rfl
  rw [hu]
  unfold errorT speedZ rad
  linear_combination hs

end Ray
end TruthMines.Results.WeakStationaryEnd
