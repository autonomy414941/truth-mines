module
public import TruthMines.Results.MyersPerryRigidity.FieldCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lie brackets and differentiated identities on an open region. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace LC
variable {U : Set Vec5} {X Y Z : VecField5} {x : Vec5}

theorem diff_map {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {F : Vec5 → B}
    (ho : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ F U) :
    DifferentiableAt ℝ (fderiv ℝ F) x :=
  regular ho hx (hf.fderiv_of_isOpen ho (by simp))

theorem deriv_switch {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {F : Vec5 → B}
    (ho : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ F U)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) :
    fderiv ℝ (fun y => fderiv ℝ F y (Y y)) x (X x) =
      fderiv ℝ (fun y => fderiv ℝ F y (X y)) x (Y x) + fderiv ℝ F x (bracket X Y x) := by
  rw [apply_deriv (diff_map ho hx hf) (regular ho hx hY),
    apply_deriv (diff_map ho hx hf) (regular ho hx hX),
    (hf.contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by simp) (X x) (Y x),
    bracket,map_sub]
  abel

theorem bracket_rate (ho : IsOpen U) (hx : x ∈ U)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) (v : Vec5) :
    fderiv ℝ (bracket X Y) x v =
      fderiv ℝ Y x (fderiv ℝ X x v) + fderiv ℝ (fderiv ℝ Y) x v (X x) -
      (fderiv ℝ X x (fderiv ℝ Y x v) + fderiv ℝ (fderiv ℝ X) x v (Y x)) := by
  have h₁ := diff_map ho hx hY
  have h₂ := diff_map ho hx hX
  unfold bracket
  rw [fderiv_fun_sub (h₁.clm_apply (regular ho hx hX)) (h₂.clm_apply (regular ho hx hY)),
    _root_.sub_apply,apply_deriv h₁ (regular ho hx hX),apply_deriv h₂ (regular ho hx hY)]

theorem jacobi (ho : IsOpen U) (hx : x ∈ U) (hX : ContDiffOn ℝ ∞ X U)
    (hY : ContDiffOn ℝ ∞ Y U) (hZ : ContDiffOn ℝ ∞ Z U) :
    bracket X (bracket Y Z) x = bracket (bracket X Y) Z x + bracket Y (bracket X Z) x := by
  change fderiv ℝ (bracket Y Z) x (X x) - fderiv ℝ X x (bracket Y Z x) =
    (fderiv ℝ Z x (bracket X Y x) - fderiv ℝ (bracket X Y) x (Z x)) +
    (fderiv ℝ (bracket X Z) x (Y x) - fderiv ℝ Y x (bracket X Z x))
  rw [bracket_rate ho hx hY hZ,bracket_rate ho hx hX hY,bracket_rate ho hx hX hZ]
  simp only [bracket,map_sub]
  rw [(hZ.contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by simp) (X x) (Y x),
    (hX.contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by simp) (Y x) (Z x),
    (hY.contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt (by simp) (X x) (Z x)]
  abel

theorem zero_rate {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {F : Vec5 → B}
    (ho : IsOpen U) (hx : x ∈ U) (he : ∀ y ∈ U, F y = 0) : fderiv ℝ F x = 0 := by
  have h : F =ᶠ[𝓝 x] (fun _ => (0 : B)) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact he y hy
  rw [h.fderiv_eq,fderiv_const_apply]

theorem commute_bracket (ho : IsOpen U) (hx : x ∈ U)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U) (hZ : ContDiffOn ℝ ∞ Z U)
    (ha : ∀ y ∈ U, bracket X Y y = 0) (hb : ∀ y ∈ U, bracket X Z y = 0) :
    bracket X (bracket Y Z) x = 0 := by
  rw [jacobi ho hx hX hY hZ]
  change (fderiv ℝ Z x (bracket X Y x) - fderiv ℝ (bracket X Y) x (Z x)) +
    (fderiv ℝ (bracket X Z) x (Y x) - fderiv ℝ Y x (bracket X Z x)) = 0
  simp only [zero_rate ho hx ha,zero_rate ho hx hb,ha _ hx,hb _ hx,map_zero,_root_.zero_apply,
    sub_zero,add_zero]

theorem tangent_bracket (ho : IsOpen U) (hr : U ⊆ Ref.domain) (hb : horizon ⊆ U)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (ha : ∀ y ∈ horizon, fderiv ℝ radius y (X y) = 0)
    (hc : ∀ y ∈ horizon, fderiv ℝ radius y (Y y) = 0)
    (hx : x ∈ horizon) : fderiv ℝ radius x (bracket X Y x) = 0 := by
  have hd := diff_map ho (hb hx) (smooth_radius.mono hr)
  have h₁ := congr_tangent hx (hd.clm_apply (regular ho (hb hx) hY))
    (differentiableAt_const (0:ℝ)) (fun y hy => hc y hy) (ha _ hx)
  have h₂ := congr_tangent hx (hd.clm_apply (regular ho (hb hx) hX))
    (differentiableAt_const (0:ℝ)) (fun y hy => ha y hy) (hc _ hx)
  rw [fderiv_const_apply,_root_.zero_apply] at h₁ h₂
  have he := deriv_switch ho (hb hx) (smooth_radius.mono hr) hX hY
  rw [h₁,h₂,zero_add] at he
  exact he.symm

end LC

end TruthMines.Results.MyersPerryRigidity
