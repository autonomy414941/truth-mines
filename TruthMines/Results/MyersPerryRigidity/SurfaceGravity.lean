module
public import TruthMines.Results.MyersPerryRigidity.SpatialDrift
public import TruthMines.Results.MyersPerryRigidity.TransportInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive stationary normalization of the radial generator to surface gravity one. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
open LC
namespace Surface
variable {g : MetricField} {G : Set E} {x : Vec5}

def rate (m : Sym2Field5) (x : Vec5) := -(lapse m (ray x) * (speed m (ray x) / 2))

def factor (m : Sym2Field5) := Discount.inverse (Cylinder.action (drift m)) (rate m) (lapse m ∘ ray)

def generator (m : Sym2Field5) (x : Vec5) := factor m x • normal m x

theorem data (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords)) :
    let m := g ∘ coords
    Discount.Data Ref.domain (Cylinder.metric m) (Cylinder.extend (drift m))
      (Cylinder.action (drift m)) (rate m) (lapse m ∘ ray) := by
  have d := drift_field h hi
  have ha := (smooth_lapse h hi).comp smooth_ray (fun _ hx => ray_radius hx)
  have hb := (cd_speed h).comp smooth_ray (fun _ hx => covers h (ray_radius hx))
  refine ⟨d.complete,Cylinder.regular h,fun _ hz => Cylinder.positive h hz,
    d.preserves h (spatial hi) (isometric h hi),fun _ hy => d.invariant_compact (spatial hi) hy,
    (ha.mul (hb.div_const 2)).neg,ha,fun y hy => ?_,fun _ hy => lapse_pos hi (ray_radius hy)⟩
  exact neg_lt_zero.mpr (mul_pos (lapse_pos hi (ray_radius hy))
    (half_pos (speed_pos h hi (ray_radius hy))))

theorem factor_stationary (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords))
    (hx : x ∈ Ref.domain) (t : ℝ) : factor (g ∘ coords) (translate t x) = factor (g ∘ coords) x :=
  (data h hi).natural (G := translate t) (fun _ _ => by rw [rate,ray_shift]; rfl)
    (fun _ _ => by simp only [Function.comp_apply,ray_shift])
    (fun s _ hy => (drift_field h hi).commutes s t hy) hx

theorem equation (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords))
    (hx : x ∈ horizon) :
    let m := g ∘ coords
    fderiv ℝ (factor m) x (normal m x) + (speed m x / 2) * factor m x = 1 := by
  have hm := Cylinder.sphere_mem hx
  have he := (data h hi).equation hm
  have hr : ray x = translate (-(x 0)) x := by
    rw [ray,show radius x = 1 from hx,inv_one,one_smul]
    rfl
  have hs (t : ℝ) : speed (g ∘ coords) (translate t x) = speed (g ∘ coords) x := by
    have hg := covers h hx
    have hf := invariant_deriv h (cd_norm h) t (fun _ hy => invariant_norm h hy t) hg
    simp only [speed,radial,dotProduct,cov,invariant_dr h hg t,hf]
  have ha : lapse (g ∘ coords) (ray x) = lapse (g ∘ coords) x := by
    rw [hr,lapse,normal_stationary h _ (covers h hx)]
    rfl
  have hd : DifferentiableAt ℝ (factor (g ∘ coords)) x :=
    ((data h hi).smooth.contDiffAt (Ref.open_ref.mem_nhds hm)).differentiableAt (by simp)
  have ht : fderiv ℝ (factor (g ∘ coords)) x (basisVec5 0) = 0 :=
    time_deriv hd (factor_stationary h hi hm)
  let m := g ∘ coords
  change lapse m (ray x) + rate m x * factor m x +
    fderiv ℝ (factor m) x (Cylinder.extend (drift m) x) = 0 at he
  change fderiv ℝ (factor m) x (normal m x) + _ * _ = 1
  have hh : speed m (ray x) = speed m x := by rw [hr]; exact hs _
  dsimp only [m] at he hh ⊢
  rw [rate,ha,hh,(drift_field h hi).agrees hx,drift,map_sub,map_smul,smul_eq_mul,ht] at he
  apply mul_left_cancel₀ (lapse_pos hi hx).ne'
  linarith only [he]

theorem smooth_generator (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords)) :
    ContDiffOn ℝ ∞ (generator (g ∘ coords)) (region G) :=
  ((data h hi).smooth.mono inter_subset_right).smul (smooth_normal h)

theorem generator_stationary (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords)) :
    stationaryOn (generator (g ∘ coords)) (region G) := by
  intro y hy t
  rw [generator,factor_stationary h hi hy.2,normal_stationary h _ hy]
  rfl

theorem field (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords)) :
    Cylinder.Field (generator (g ∘ coords)) := by
  refine ⟨(smooth_generator h hi).mono (covers h),fun _ hy => generator_stationary h hi _ (covers h hy),
    fun y hy => ?_⟩
  have hn : fderiv ℝ radius y (normal (g ∘ coords) y) = 0 :=
    (pair_vector radius radius _ _).trans (null h hy)
  rw [generator,map_smul,hn,smul_zero]

theorem factor_pos (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords))
    (hx : x ∈ horizon) : 0 < factor (g ∘ coords) x :=
  (data h hi).positive_inverse (Cylinder.sphere_mem hx)

theorem unit (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords))
    (hx : x ∈ horizon) :
    let m := g ∘ coords
    nabla m (generator m) x (generator m x) = generator m x := by
  have hd := ((smooth_normal h).contDiffAt
    ((region_patch h).ho.mem_nhds (covers h hx))).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ (factor (g ∘ coords)) x :=
    ((data h hi).smooth.contDiffAt (Ref.open_ref.mem_nhds
      (Cylinder.sphere_mem hx))).differentiableAt (by simp)
  dsimp only
  unfold generator
  rw [map_smul,LC.scale _ ha hd,normal_action h hx,smul_smul,← add_smul,
    mul_comm (factor _ x),add_comm,equation h hi hx,one_smul]

end Surface

end TruthMines.Results.MyersPerryRigidity
