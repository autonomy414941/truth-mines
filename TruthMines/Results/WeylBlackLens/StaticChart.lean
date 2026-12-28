module

public import TruthMines.Results.WeylBlackLens.Foci
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unit-mass Schwarzschild–Tangherlini field in doubled Weyl coordinates
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Tangherlini

def leftNorm (p : Plane) := rad 1 p - (p.2-1)
def rightNorm (p : Plane) := rad 0 p + (p.2-0)

def onAxis (x : ℝ) := if x < 0 then x/(1-x) else if 1 < x then -(x-1)/x else 0

def stationary (p : Plane) :=
  if p.1 = 0 then onAxis p.2 else -p.1^2/(leftNorm p * rightNorm p)

def gram (p : Plane) := tri (stationary p) (leftNorm p/2) (rightNorm p/2)

def mixed (i : ℝ) (p : Plane) := -((p.2-i)*p.1)/rad i p^3
def normal (i : ℝ) (p : Plane) := p.1^2/rad i p^3
def axial (i : ℝ) (p : Plane) := (p.2-i)^2/rad i p^3

def U (p : Plane) := tri (cs 0 p - cs 1 p) (1 + cs 1 p) (1 - cs 0 p)
def V (p : Plane) := tri (sn 1 p - sn 0 p) (-(sn 1 p)) (sn 0 p)

def field : Weyl where
  g := gram
  U := U
  V := V
  Uy p := tri (mixed 0 p-mixed 1 p) (mixed 1 p) (-mixed 0 p)
  Ux p := tri (normal 0 p-normal 1 p) (normal 1 p) (-normal 0 p)
  Vy p := tri (axial 1 p-axial 0 p) (-axial 1 p) (axial 0 p)
  Vx p := tri (mixed 1 p-mixed 0 p) (-mixed 1 p) (mixed 0 p)

variable {p : Plane}

theorem rad_strict (i : ℝ) (hp : 0 < p.1) : |p.2-i| < rad i p := by
  have h := rad_open i hp
  rw [abs_lt]
  constructor <;> nlinarith [rad_sq i p,sq_pos_of_pos hp]

theorem left_pos (hp : 0 < p.1) : 0 < leftNorm p :=
  sub_pos.mpr (abs_lt.mp (rad_strict 1 hp)).2

theorem right_pos (hp : 0 < p.1) : 0 < rightNorm p := by
  unfold rightNorm
  linarith [(abs_lt.mp (rad_strict 0 hp)).1]

@[fun_prop] theorem left_cont : Continuous leftNorm := by unfold leftNorm; fun_prop
@[fun_prop] theorem right_cont : Continuous rightNorm := by unfold rightNorm; fun_prop

theorem left_product (p : Plane) : leftNorm p * (rad 1 p + (p.2-1)) = p.1^2 := by
  rw [leftNorm,mul_comm,← sq_sub_sq,rad_sq,add_sub_cancel_right]

theorem right_product (p : Plane) : rightNorm p * (rad 0 p - (p.2-0)) = p.1^2 := by
  rw [rightNorm,← sq_sub_sq,rad_sq,add_sub_cancel_right]

theorem unit_bound (p : Plane) : ‖field.U p‖ ≤ 4 ∧ ‖field.V p‖ ≤ 4 := by
  obtain ⟨h0,h1⟩ := trig_bound 0 p
  obtain ⟨h2,h3⟩ := trig_bound 1 p
  rw [abs_le] at h0 h1 h2 h3
  constructor <;> apply tri_bound <;> rw [abs_le] <;> constructor <;> linarith

end Tangherlini

/-! ## Logarithmic derivatives of the Schwarzschild–Tangherlini Gram field -/

namespace Tangherlini

variable {p : Plane}

theorem left_diff (hp : 0 < p.1) :
    Diff leftNorm p (p.1⁻¹*((1+cs 1 p)*leftNorm p)) (p.1⁻¹*(-sn 1 p*leftNorm p)) := by
  have hr := (rad_open 1 hp).ne'
  have hd := (rad_diff hr).sub (Diff.shifted p 1)
  unfold leftNorm
  convert hd using 1 <;> simp only [sn,cs] <;> field_simp
  · nlinarith [rad_sq 1 p]
  · ring

theorem right_diff (hp : 0 < p.1) :
    Diff rightNorm p (p.1⁻¹*((1-cs 0 p)*rightNorm p)) (p.1⁻¹*(sn 0 p*rightNorm p)) := by
  have hr := (rad_open 0 hp).ne'
  have hd := (rad_diff hr).add (Diff.shifted p 0)
  unfold rightNorm
  convert hd using 1 <;> simp only [sn,cs] <;> field_simp
  · nlinarith [rad_sq 0 p]
  · ring

theorem stationary_diff (hp : 0 < p.1) :
    Diff stationary p (p.1⁻¹*((cs 0 p-cs 1 p)*stationary p))
      (p.1⁻¹*((sn 1 p-sn 0 p)*stationary p)) := by
  have hL := left_pos hp
  have hR := right_pos hp
  have hd := (Diff.fst p).square.neg.div ((left_diff hp).mul (right_diff hp))
    (mul_pos hL hR).ne'
  have he : stationary =ᶠ[𝓝 p] (fun z => -z.1^2/(leftNorm z * rightNorm z)) := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with z hz
    exact ite_eq_right (ne_of_gt hz)
  have ht : Diff (fun z => -z.1^2/(leftNorm z * rightNorm z)) p
      (p.1⁻¹*((cs 0 p-cs 1 p)*stationary p)) (p.1⁻¹*((sn 1 p-sn 0 p)*stationary p)) := by
    rw [he.eq_of_nhds]
    convert hd using 1 <;> field_simp <;> ring
  exact HasFDerivAt.congr_of_eventuallyEq ht he

theorem gram_jet (hp : 0 < p.1) : HasFDerivAt field.g
    (jet (p.1⁻¹ • (field.U p * field.g p)) (p.1⁻¹ • (field.V p * field.g p))) p := by
  have ht := tri_rate (stationary_diff hp) (left_diff hp).half (right_diff hp).half
  simp only [field,gram,U,V,tri_mul,tri_smul]
  simpa only [mul_div_assoc] using! ht

theorem area (hp : 0 < p.1) : (field.g p).det = -p.1^2/4 := by
  have hl := left_pos hp
  have hr := right_pos hp
  simp only [field,gram,stationary,ite_eq_right hp.ne',tri,det_diagonal,
    Fin.prod_univ_succ,cons_val_zero,cons_val_succ,Fin.prod_univ_zero,mul_one]
  field_simp
  norm_num

end Tangherlini

/-! ## The static chart and the divergence equation -/

namespace Tangherlini

variable {p : Plane} {i : ℝ}

theorem Ujet (hp : smoothPoint {0,1} p) :
    HasFDerivAt field.U (jet (field.Uy p) (field.Ux p)) p := by
  have h₀ := cs_diff (rad_ne (i := 0) hp (by simp))
  have h₁ := cs_diff (rad_ne (i := 1) hp (by simp))
  exact tri_rate (h₀.sub h₁) (h₁.const_add 1) (h₀.const_sub 1)

theorem Vjet (hp : smoothPoint {0,1} p) :
    HasFDerivAt field.V (jet (field.Vy p) (field.Vx p)) p := by
  have h₀ := sn_diff (rad_ne (i := 0) hp (by simp))
  have h₁ := sn_diff (rad_ne (i := 1) hp (by simp))
  exact tri_rate (h₁.sub h₀) h₁.neg h₀

theorem regular_focus (h : rad i p ≠ 0) :
    ContinuousAt (mixed i) p ∧ ContinuousAt (normal i) p ∧ ContinuousAt (axial i) p := by
  have hn := pow_ne_zero 3 h
  unfold mixed normal axial
  refine ⟨ContinuousAt.div ?_ ?_ hn,ContinuousAt.div ?_ ?_ hn,ContinuousAt.div ?_ ?_ hn⟩ <;>
    fun_prop

theorem rates_cont (hp : smoothPoint {0,1} p) :
    ContinuousAt field.Uy p ∧ ContinuousAt field.Ux p ∧
      ContinuousAt field.Vy p ∧ ContinuousAt field.Vx p := by
  obtain ⟨hm,hn,ha⟩ := regular_focus (rad_ne (i := 0) hp (by simp))
  obtain ⟨hu,hv,hw⟩ := regular_focus (rad_ne (i := 1) hp (by simp))
  exact ⟨tri_limit (hm.sub hu).tendsto hu.tendsto hm.neg.tendsto,
    tri_limit (hn.sub hv).tendsto hv.tendsto hn.neg.tendsto,
    tri_limit (hw.sub ha).tendsto hw.neg.tendsto ha.tendsto,
    tri_limit (hu.sub hm).tendsto hu.neg.tendsto hm.tendsto⟩

theorem divergence (p : Plane) : field.Uy p + field.Vx p = 0 := by
  simp [field,tri_sum]

theorem focus_eq (i : ℝ) (hp : 0 < p.1) :
    axial i p + normal i p = 1 / rad i p := by
  have hr := rad_open i hp
  unfold axial normal
  field_simp
  rw [rad_sq]
  ring

theorem chart : field.Chart {0,1} where
  symmetry _ _ := tri_tr _ _ _
  area _ hp := area hp
  gram _ hp := gram_jet hp
  Ujet _ hp := Ujet hp
  Vjet _ hp := Vjet hp
  regular _ hp := rates_cont hp

theorem bounded_currents (n : Vec) : field.PolarBounds n 0 := by
  exact ⟨continuous_const,fun _ => by simp,fun _ =>
    ⟨4,fun q _ _ _ => by simpa using! unit_bound q⟩⟩

end Tangherlini

end

end TruthMines.Results.WeylBlackLens
