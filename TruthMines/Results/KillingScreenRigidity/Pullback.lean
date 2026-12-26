module

public import TruthMines.Results.KillingScreenRigidity.Killing
public import TruthMines.Results.StationaryPrehorizonClosure.Pullback
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.KillingScreenRigidity

open TruthMines.Results.StationaryPrehorizonClosure (along ex ey along_smooth along_comm along_eq along_zero)

/-! # Pullback of a one-form to polar coordinates, smooth at signed radius zero -/

abbrev Field := Plane → ℝ

section Directions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : Plane → E} {q : Plane}

theorem has_x (hf : ContDiffAt ℝ ∞ f q) :
    HasDerivAt (fun x => f (x,q.2)) (along ex f q) q.1 :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))

theorem has_y (hf : ContDiffAt ℝ ∞ f q) :
    HasDerivAt (fun y => f (q.1,y)) (along ey f q) q.2 :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))

end Directions

def arg (q : Plane) := q.1 • ray q.2
def curve (d : Surface) (q : Plane) := point d q.1 q.2
def V (d : Surface) (q : Plane) := radial d q.1 q.2
def W (d : Surface) (q : Plane) := angular d q.1 q.2

theorem smooth_arg : ContDiff ℝ ∞ arg := by
  unfold arg ray
  fun_prop

theorem deriv_ray (θ : ℝ) : HasDerivAt ray (tangent θ) θ := by
  have he := (hasDerivAt_id' θ).sub_const π
  have hc : HasDerivAt (fun x => cos (x - π)) (-sin (θ - π)) θ := by simpa using he.cos
  have hs : HasDerivAt (fun x => sin (x - π)) (cos (θ - π)) θ := by simpa using he.sin
  exact hc.prodMk hs

theorem smooth_ray : ContDiff ℝ ∞ ray := by unfold ray; fun_prop

theorem smooth_tangent : ContDiff ℝ ∞ tangent := by unfold tangent; fun_prop

variable {q : Plane} {d : Surface} {a : VecField4}

theorem smooth_curve (hd : ContDiffAt ℝ ∞ d (arg q)) :
    ContDiffAt ℝ ∞ (curve d) q :=
  hd.comp q smooth_arg.contDiffAt

theorem smooth_V (hd : ContDiffAt ℝ ∞ d (arg q)) :
    ContDiffAt ℝ ∞ (V d) q := by
  have hr : ContDiffAt ℝ ∞ (fun y : Plane => ray y.2) q := smooth_ray.contDiffAt.comp q contDiffAt_snd
  exact ((hd.fderiv_right (m := ∞) (by simp)).comp q smooth_arg.contDiffAt).clm_apply hr

theorem smooth_W (hd : ContDiffAt ℝ ∞ d (arg q)) :
    ContDiffAt ℝ ∞ (W d) q := by
  have hr : ContDiffAt ℝ ∞ (fun y : Plane => tangent y.2) q := smooth_tangent.contDiffAt.comp q contDiffAt_snd
  exact ((hd.fderiv_right (m := ∞) (by simp)).comp q smooth_arg.contDiffAt).clm_apply hr

theorem dx_curve (hd : ContDiffAt ℝ ∞ d (arg q)) :
    along ex (curve d) q = V d q := by
  have hA : HasDerivAt (fun t : ℝ => t • ray q.2) (ray q.2) q.1 := by
    simpa using (hasDerivAt_id' q.1).smul_const (ray q.2)
  exact (has_x (smooth_curve hd)).unique
    ((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1 hA)

theorem dy_curve (hd : ContDiffAt ℝ ∞ d (arg q)) :
    along ey (curve d) q = q.1 • W d q := by
  have hA := (deriv_ray q.2).const_smul q.1
  have he := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2 hA
  rw [map_smul] at he
  exact (has_y (smooth_curve hd)).unique he

theorem coord {u : Surface} (hu : ContDiffAt ℝ ∞ u q) (i : Idx) :
    ContDiffAt ℝ ∞ (fun x => u x i) q := contDiffAt_pi.mp hu i

theorem along_coord {u : Surface} (hu : ContDiffAt ℝ ∞ u q) (i : Idx) (v : Plane) :
    along v (fun x => u x i) q = along v u q i := by
  let L : Vec4 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change fderiv ℝ (L ∘ u) q v = _
  rw [(L.hasFDerivAt.comp q (hu.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem along_eval {u b : Surface} (hu : ContDiffAt ℝ ∞ u q)
    (hb : ContDiffAt ℝ ∞ b q) (v : Plane) :
    along v (fun x => evaluate (b x) (u x)) q =
      evaluate (b q) (along v u q) + evaluate (along v b q) (u q) := by
  let f := fun i (x : Plane) => u x i * b x i
  have h₁ := fun i => (coord hu i).differentiableAt (by simp)
  have h₂ := fun i => (coord hb i).differentiableAt (by simp)
  have he : HasFDerivAt (fun x => ∑ i, f i x) (∑ i, fderiv ℝ (f i) q) q :=
    HasFDerivAt.fun_sum fun i _ => ((h₁ i).mul (h₂ i)).hasFDerivAt
  change fderiv ℝ (fun x => ∑ i, f i x) q v = _
  rw [he.fderiv, _root_.sum_apply, evaluate, evaluate, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← along_coord hu i, ← along_coord hb i]
  unfold f along
  rw [fderiv_fun_mul (h₁ i) (h₂ i)]
  simp
  ring

theorem along_pull {u : Surface} (hu : ContDiffAt ℝ ∞ u q)
    (ha : ContDiffAt ℝ ∞ a (u q)) (v : Plane) (Y : Vec4) :
    evaluate (along v (a ∘ u) q) Y = bilinForm4 (jacobian a (u q)) (along v u q) Y := by
  unfold evaluate bilinForm4
  rw [Finset.sum_comm (f := fun i j => along v u q i * jacobian a (u q) i j * Y j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← along_coord (ha.comp q hu)]
  change Y j * (fderiv ℝ ((fun x => a x j) ∘ u) q v) = _
  rw [fderiv_comp q ((contDiffAt_pi.mp ha j).differentiableAt (by simp))
    (hu.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, expand_deriv,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  rfl

def pull (u : Surface) (a : VecField4) (v q : Plane) :=
  evaluate ((a ∘ u) q) (along v u q)

theorem pull_curl {u : Surface} (hu : ContDiffAt ℝ ∞ u q)
    (ha : ContDiffAt ℝ ∞ a (u q)) (v w : Plane) :
    along v (pull u a w) q - along w (pull u a v) q =
    wedge (jacobian a (u q)) (along v u q) (along w u q) := by
  unfold pull
  rw [along_eval (along_smooth hu w) (ha.comp q hu),
    along_eval (along_smooth hu v) (ha.comp q hu),
    along_pull hu ha, along_pull hu ha, along_comm hu v w, add_sub_add_left_eq_sub]
  rfl

theorem smooth_eval {u b : Surface} (hu : ContDiffAt ℝ ∞ u q)
    (hb : ContDiffAt ℝ ∞ b q) :
    ContDiffAt ℝ ∞ (fun x => evaluate (b x) (u x)) q := by
  unfold evaluate
  exact ContDiffAt.sum fun i _ => (coord hu i).mul (coord hb i)

theorem eval_smul (a v : Vec4) (r : ℝ) : evaluate a (r • v) = r * evaluate a v := by
  simp only [evaluate, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem wedge_smul (A : Mat) (v w : Vec4) (r : ℝ) :
    wedge A v (r • w) = r * wedge A v w := by
  simp only [wedge, bilinForm4, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def compV (d : Surface) (a : VecField4) (q : Plane) :=
  evaluate (a (curve d q)) (V d q)

def compW (d : Surface) (a : VecField4) (q : Plane) :=
  evaluate (a (curve d q)) (W d q)

theorem smooth_compV (hd : ContDiffAt ℝ ∞ d (arg q))
    (ha : ContDiffAt ℝ ∞ a (curve d q)) : ContDiffAt ℝ ∞ (compV d a) q :=
  smooth_eval (smooth_V hd) (ha.comp q (smooth_curve hd))

theorem smooth_compW (hd : ContDiffAt ℝ ∞ d (arg q))
    (ha : ContDiffAt ℝ ∞ a (curve d q)) : ContDiffAt ℝ ∞ (compW d a) q :=
  smooth_eval (smooth_W hd) (ha.comp q (smooth_curve hd))

theorem polar_curl (hd : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ d (arg y))
    (ha : ContDiffAt ℝ ∞ a (curve d q)) :
    along ex (fun y => y.1 * compW d a y) q - along ey (compV d a) q =
      q.1 * wedge (jacobian a (curve d q)) (V d q) (W d q) := by
  have hv : pull (curve d) a ex =ᶠ[𝓝 q] compV d a := by
    filter_upwards [hd] with y hy
    rw [pull, dx_curve hy]
    rfl
  have hw : pull (curve d) a ey =ᶠ[𝓝 q] (fun y => y.1 * compW d a y) := by
    filter_upwards [hd] with y hy
    rw [pull, dy_curve hy, eval_smul]
    rfl
  rw [← along_eq hw, ← along_eq hv, pull_curl (smooth_curve hd.self_of_nhds) ha,
    dx_curve hd.self_of_nhds, dy_curve hd.self_of_nhds, wedge_smul]

theorem radial_product {f : Field} (hf : ContDiffAt ℝ ∞ f q) :
    along ex (fun y => y.1 * f y) q = f q + q.1 * along ex f q := by
  have hp : ContDiffAt ℝ ∞ (fun y : Plane => y.1 * f y) q :=
    contDiffAt_fst.mul hf
  simpa only [one_mul] using (has_x hp).unique ((hasDerivAt_id' q.1).mul (has_x hf))

theorem ray_period : ray (2 * π) = ray 0 := by
  rw [ray, ray, show 2 * π - π = π by ring]
  simp

theorem tangent_eq (θ : ℝ) : tangent θ = ray (θ + π / 2) := by
  rw [tangent, ray, show θ + π / 2 - π = θ - π + π / 2 by ring,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

theorem seam (d : Surface) (a : VecField4) (r : ℝ) : compV d a (r,2*π) = compV d a (r,0) := by
  simp only [compV, curve, point, V, radial, ray_period]

end TruthMines.Results.KillingScreenRigidity
end
