module

public import TruthMines.Results.WeylBlackLens.BaseRicci
public import TruthMines.Results.WeylBlackLens.StaticChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ricci flatness of the Schwarzschild–Tangherlini chart
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Tangherlini

open Weyl

/-- The prolate numerator is twice the squared areal radius. -/
def H (p : Plane) := 1 + (rad 0 p + rad 1 p)

def factor (p : Plane) := H p / (8*(rad 0 p * rad 1 p))

variable {p : Plane}

theorem H_pos (hp : 0 < p.1) : 0 < H p := by
  have h0 := rad_open 0 hp
  have h1 := rad_open 1 hp
  unfold H
  positivity

theorem rad_C2 (hp : 0 < p.1) (i : ℝ) : ContDiffAt ℝ 2 (rad i) p :=
  ContDiffAt.sqrt (f := fun q : Plane => q.1^2 + (q.2-i)^2) (by fun_prop) (by positivity)

theorem conformal (hp : 0 < p.1) : Conformal factor p := by
  have h0 := rad_open 0 hp
  have h1 := rad_open 1 hp
  have h := H_pos hp
  refine ⟨by unfold factor; positivity,?_⟩
  exact (contDiffAt_const.add ((rad_C2 hp 0).add (rad_C2 hp 1))).div
    (contDiffAt_const.mul ((rad_C2 hp 0).mul (rad_C2 hp 1))) (by positivity)

theorem H_diff (hp : 0 < p.1) :
    Diff H p (sn 0 p + sn 1 p) (cs 0 p + cs 1 p) :=
  ((rad_diff (rad_open 0 hp).ne').add (rad_diff (rad_open 1 hp).ne')).const_add 1

theorem Diff.y {f : Plane → ℝ} {a b : ℝ} (hf : Diff f p a b) :
    fderiv ℝ f p (dir 0) = a := by
  rw [HasFDerivAt.fderiv hf,partials_apply]
  simp [dir]

theorem Diff.x {f : Plane → ℝ} {a b : ℝ} (hf : Diff f p a b) :
    fderiv ℝ f p (dir 1) = b := by
  rw [HasFDerivAt.fderiv hf,partials_apply]
  simp [dir]

def gradY (p : Plane) :=
  ((sn 0 p + sn 1 p)/H p - sn 0 p/rad 0 p - sn 1 p/rad 1 p)/2

def gradX (p : Plane) :=
  ((cs 0 p + cs 1 p)/H p - cs 0 p/rad 0 p - cs 1 p/rad 1 p)/2

theorem gradients (hp : 0 < p.1) :
    α factor 0 p = gradY p ∧ α factor 1 p = gradX p := by
  have h0 := rad_open 0 hp
  have h1 := rad_open 1 hp
  have h := H_pos hp
  have hc : Diff (fun _ => (8:ℝ)) p 0 0 := by
    simpa [Diff,partials] using hasFDerivAt_const (𝕜 := ℝ) (8:ℝ) p
  have he := (H_diff hp).div
    (hc.mul ((rad_diff h0.ne').mul (rad_diff h1.ne'))) (by positivity)
  unfold α baseRate factor gradY gradX
  rw [Diff.y he,Diff.x he]
  constructor <;> field_simp <;> ring

end Tangherlini

/-! ## Laplacian of the logarithmic conformal factor -/

namespace Tangherlini

open Weyl

variable {p : Plane}

theorem focus_harmonic (i : ℝ) (hp : 0 < p.1) :
    (axial i p*rad i p - sn i p*sn i p)/rad i p^2 +
    (normal i p*rad i p - cs i p*cs i p)/rad i p^2 = 0 := by
  have he := focus_eq i hp
  have hr := rad_open i hp
  have ht := trig hr.ne'
  field_simp at he ⊢
  linear_combination he - ht

theorem sum_norm (hp : 0 < p.1) :
    (sn 0 p + sn 1 p)^2 + (cs 0 p + cs 1 p)^2 =
    ((rad 0 p + rad 1 p)^2 - 1) / (rad 0 p * rad 1 p) := by
  have h0 := rad_open 0 hp
  have h1 := rad_open 1 hp
  have h : 2*(sn 0 p*sn 1 p + cs 0 p*cs 1 p) =
      (rad 0 p^2 + rad 1 p^2 - 1)/(rad 0 p * rad 1 p) := by
    unfold sn cs
    field_simp
    rw [rad_sq,rad_sq]
    ring
  field_simp at h ⊢
  linear_combination (rad 0 p * rad 1 p) * ((trig h0.ne') + (trig h1.ne')) + h

theorem H_laplacian (hp : 0 < p.1) :
    ((axial 0 p + axial 1 p)*H p - (sn 0 p + sn 1 p)*(sn 0 p + sn 1 p))/(H p)^2 +
    ((normal 0 p + normal 1 p)*H p - (cs 0 p + cs 1 p)*(cs 0 p + cs 1 p))/(H p)^2 =
    1/(rad 0 p * rad 1 p * H p) := by
  have h0 := rad_open 0 hp
  have h1 := rad_open 1 hp
  have h := H_pos hp
  rw [← add_div,← sq,← sq,sub_add_sub_comm,← add_mul,add_add_add_comm (axial 0 p),
    focus_eq 0 hp,focus_eq 1 hp,sum_norm hp]
  field_simp
  unfold H
  ring

theorem divergence_factor (hp : 0 < p.1) :
    divα factor p = 1/(2*rad 0 p*rad 1 p*H p) := by
  have h0 := (rad_open 0 hp).ne'
  have h1 := (rad_open 1 hp).ne'
  have hy : α factor 0 =ᶠ[𝓝 p] gradY := (nearby hp).mono fun _ hq => (gradients hq).1
  have hx : α factor 1 =ᶠ[𝓝 p] gradX := (nearby hp).mono fun _ hq => (gradients hq).2
  have hsy := ((((sn_diff h0).add (sn_diff h1)).div (H_diff hp) (H_pos hp).ne').sub
    ((sn_diff h0).div (rad_diff h0) h0) |>.sub ((sn_diff h1).div (rad_diff h1) h1)).half
  have hsx := ((((cs_diff h0).add (cs_diff h1)).div (H_diff hp) (H_pos hp).ne').sub
    ((cs_diff h0).div (rad_diff h0) h0) |>.sub ((cs_diff h1).div (rad_diff h1) h1)).half
  unfold divα dα
  rw [hy.fderiv_eq,hx.fderiv_eq]
  unfold gradY gradX
  rw [Diff.y hsy,Diff.x hsx]
  have ht := H_laplacian hp
  have ha := focus_harmonic 0 hp
  have hb := focus_harmonic 1 hp
  unfold axial normal at ht ha hb
  linear_combination (ht - ha - hb) / 2

end Tangherlini

/-! ## Tangherlini solves all components of the five-dimensional vacuum equations -/

namespace Tangherlini

open Weyl

variable {p : Plane}

theorem radial_identity (hp : 0 < p.1) :
    cs 0 p - cs 1 p + sn 0 p * sn 1 p + cs 0 p * cs 1 p - 1 =
      2*p.1^2/(rad 0 p*rad 1 p*H p) := by
  have hr := rad_open 0 hp
  have hs := rad_open 1 hp
  have hh := H_pos hp
  have he : cs 0 p - cs 1 p + sn 0 p * sn 1 p + cs 0 p * cs 1 p - 1 =
      (rad 0 p - p.2) * (1 + rad 0 p - rad 1 p)/(rad 0 p*rad 1 p) := by
    unfold sn cs
    field_simp
    linear_combination -(rad_sq 0 p)
  have ha : (1 + rad 0 p - rad 1 p) * H p = 2 * (rad 0 p + p.2) := by
    unfold H
    linear_combination rad_sq 0 p - rad_sq 1 p
  rw [he]
  field_simp
  rw [mul_assoc,ha]
  linear_combination 2 * rad_sq 0 p

theorem axial_identity (hp : 0 < p.1) :
    cs 0 p * sn 1 p + cs 1 p * sn 0 p + sn 0 p - sn 1 p =
      2*p.1*(cs 0 p+cs 1 p)/H p := by
  have hr := rad_open 0 hp
  have hs := rad_open 1 hp
  have hh := H_pos hp
  unfold sn cs
  field_simp
  unfold H
  linear_combination -(rad_sq 0 p) + rad_sq 1 p

theorem trace_tri (a b c : ℝ) : (tri a b c).trace = a+b+c := by
  simp [tri,Matrix.trace,Fin.sum_univ_succ,add_assoc]

theorem scalar_sum (hp : 0 < p.1) :
    8*p.1^2*divα factor p = 4 - (field.U p * field.U p).trace -
      (field.V p * field.V p).trace := by
  rw [divergence_factor hp]
  simp only [field,U,V,tri_mul,trace_tri]
  linear_combination 2*(trig (rad_open 0 hp).ne') + 2*(trig (rad_open 1 hp).ne') -
    2*(radial_identity hp)

theorem scalar_mixed (hp : 0 < p.1) :
    4*p.1*α factor 1 p = (field.U p * field.V p).trace := by
  rw [(gradients hp).2]
  simp only [field,U,V,tri_mul,trace_tri,gradX]
  have he := axial_identity hp
  unfold sn at he ⊢
  linear_combination -he

theorem scalar_difference (hp : 0 < p.1) :
    8*p.1*α factor 0 p = -4 + (field.U p * field.U p).trace - (field.V p * field.V p).trace := by
  have hr := rad_open 0 hp
  have hs := rad_open 1 hp
  have hh := H_pos hp
  have ht := scalar_sum hp
  rw [divergence_factor hp] at ht
  rw [(gradients hp).1]
  have hd : 8*p.1*gradY p =
      -(8*p.1^2 * (1/(2*rad 0 p*rad 1 p*H p))) - 2 * (field.V p * field.V p).trace := by
    simp only [gradY,field,V,tri_mul,trace_tri,sn]
    field_simp
    unfold H
    ring
  linear_combination hd - ht

theorem vacuum : field.Vacuum {0,1} := by
  refine ⟨chart,factor,fun p hp => ?_⟩
  have ha := conformal hp
  exact ⟨ha.pos,ha.smooth,chart.vanish hp ha (divergence p)
    (scalar_sum hp) (scalar_difference hp) (scalar_mixed hp)⟩

end Tangherlini

end

end TruthMines.Results.WeylBlackLens
