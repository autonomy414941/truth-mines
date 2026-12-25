module

public import TruthMines.Results.NewtonResistance.RimTaylor
public import TruthMines.Results.NewtonResistance.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The perturbed profiles satisfy the original global concavity constraint.
Rim tangent planes cover the flat top too, by minimizing their linear
part on its bounding circle. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
namespace TruthMines.Results.NewtonResistance

private theorem minimize (D : ℂ →L[ℝ] ℝ) {y : ℂ} {R : ℝ} (hy : ‖y‖ ≤ R) :
    ∃ z : ℂ, ‖z‖ = R ∧ D z ≤ D y := by
  have hr := (norm_nonneg y).trans hy
  rcases (norm_nonneg D).eq_or_lt with hh | hh
  · have he := norm_eq_zero.mp hh.symm
    exact ⟨R • (1 : ℂ), by rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg hr], by simp [he]⟩
  obtain ⟨e, he, hd⟩ := down_direction D hh
  refine ⟨R • e, by rw [norm_smul, Real.norm_of_nonneg hr, he, mul_one], ?_⟩
  rw [map_smul, hd, smul_eq_mul]
  have hb := D.le_opNorm_of_le hy
  rw [Real.norm_eq_abs] at hb
  linarith [(abs_le.mp hb).1]

variable {L : ℝ} {n : ℕ} {x y c : ℂ}

private theorem trial_support (hL : 0 ≤ L) (hL' : L ≤ 1 / 2) (hn : (n : ℝ) * L ≤ 6)
    (hc : ‖c‖ ≤ 1 / 1000) (hx : x ∈ disk) :
    ∃ D : ℂ →L[ℝ] ℝ, ∀ y ∈ disk, trial L n c y ≤ trial L n c x + D (y - x) := by
  rcases le_or_gt ‖x‖ (1 - L) with hr | hr
  · refine ⟨0, fun y hy => ?_⟩
    rw [show trial L n c x = height L from ite_eq_right (not_lt.mpr hr),
      zero_apply, add_zero]
    exact (trial_bounds hL hL' n hc hy).2
  refine ⟨plane L n c x, fun y _ => ?_⟩
  rcases le_total (1 - L) ‖y‖ with hs | hs
  · linarith [(rim_taylor hL hL' hn hc hx hr.le hs).2]
  obtain ⟨z, hz, hd⟩ := minimize (plane L n c x) hs
  have he := (rim_taylor hL hL' hn hc hx hr.le hz.ge).2
  rw [show trial L n c z = height L from ite_eq_right (not_lt.mpr hz.le), map_sub] at he
  rw [show trial L n c y = height L from ite_eq_right (not_lt.mpr hs), map_sub]
  linarith

theorem trial_admissible (hL : 0 ≤ L) (hL' : L ≤ 1 / 2) (hn : (n : ℝ) * L ≤ 6)
    (hc : ‖c‖ ≤ 1 / 1000) : Admissible (height L) (trial L n c) := by
  have hd : Convex ℝ disk := convex_ball (0 : ℂ) 1
  refine ⟨⟨hd, ?_⟩, fun _ hx => trial_bounds hL hL' n hc hx⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨D, hs⟩ := trial_support hL hL' hn hc (hd hx hy ha hb hab)
  let z := a • x + b • y
  have he : a * D x + b * D y = D z := by simp only [z, map_add, map_smul, smul_eq_mul]
  have h1 : trial L n c x ≤ trial L n c z + D x - D z := by
    simpa [map_sub, z, sub_eq_add_neg, add_assoc] using hs x hx
  have h2 : trial L n c y ≤ trial L n c z + D y - D z := by
    simpa [map_sub, z, sub_eq_add_neg, add_assoc] using hs y hy
  change a * trial L n c x + b * trial L n c y ≤ trial L n c z
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
    congrArg (fun r => r * (trial L n c z - D z)) hab]

theorem trial_radial (L : ℝ) (n : ℕ) : Radial (trial L n 0) := by
  intro x _ y _ he
  simp [trial, mode, depth, he]

theorem trial_speed (hL : 0 ≤ L) (hL' : L ≤ 1 / 2) (hn : (n : ℝ) * L ≤ 6)
    (hc : ‖c‖ ≤ 1 / 1000) (hx : x ∈ disk) (hr : 1 - L < ‖x‖) :
    speed (trial L n c) x ^ 2 = (1 + shift L n c x) ^ 2 + transverse L n c x ^ 2 := by
  have he : HasFDerivAt (trial L n c) (plane L n c x) x := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro a ha
    filter_upwards [ball_mem_nhds x (half_pos ha),
      (isOpen_lt continuous_const continuous_norm).mem_nhds hr] with y hy hs
    rw [mem_ball, dist_eq_norm] at hy
    change 1 - L < ‖y‖ at hs
    obtain ⟨hl, hh⟩ := rim_taylor hL hL' hn hc hx hr.le hs.le
    rw [Real.norm_eq_abs, abs_of_nonpos hh]
    nlinarith [norm_nonneg (y - x)]
  rw [speed, he.fderiv, plane_sq L n c (by linarith : 0 < ‖x‖)]

end TruthMines.Results.NewtonResistance
