module
public import TruthMines.Results.MyersPerryRigidity.NormalConnection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The stationary tangent field whose spatial action is isometric on the horizon. -/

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
open Congruence
open LC
namespace Surface
variable {g : MetricField} {G : Set E} {x : Vec5}

def lapse (m : Sym2Field5) (y : Vec5) := (normal m y 0)⁻¹

def drift (m : Sym2Field5) (y : Vec5) := basisVec5 0 - lapse m y • normal m y

theorem normal_stationary (h : StationaryVacuum g G) : stationaryOn (normal (g ∘ coords)) (region G) := by
  intro y hy s
  ext i
  change grad (g ∘ coords) radius (translate s y) i = grad (g ∘ coords) radius y i
  simp only [grad,invariant_metric h hy s,invariant_dr h hy s]

theorem lapse_pos (hi : Comparison.horizonInput (g ∘ coords)) (hx : x ∈ horizon) :
    0 < lapse (g ∘ coords) x := inv_pos.mpr (hi _ hx).1

theorem smooth_lapse (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords)) :
    ContDiffOn ℝ ∞ (lapse (g ∘ coords)) horizon :=
  ((smoothComponent5 (smooth_normal h) 0).mono (covers h)).inv (fun _ hy => (hi _ hy).1.ne')

theorem diff_lapse (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords))
    (hx : x ∈ horizon) : DifferentiableAt ℝ (lapse (g ∘ coords)) x :=
  (Multiplier.diff (region_patch h) (covers h hx) (smoothComponent5 (smooth_normal h) 0)).inv
    (hi x hx).1.ne'

theorem drift_field (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords)) :
    Cylinder.Field (drift (g ∘ coords)) := by
  refine ⟨contDiffOn_const.sub ((smooth_lapse h hi).smul ((smooth_normal h).mono (covers h))),
    fun y hy s => ?_,fun y hy => ?_⟩
  · simp only [drift,lapse,normal_stationary h _ (covers h hy) s]
  · have ht : fderiv ℝ radius y (basisVec5 0) = 0 :=
      time_deriv (radius_diff (Cylinder.sphere_mem hy)) (fun t => radius_translate t _)
    have hn : fderiv ℝ radius y (normal (g ∘ coords) y) = 0 :=
      (pair_vector radius radius _ _).trans (null h hy)
    rw [drift,map_sub,ht,map_smul,hn,smul_zero,sub_zero]

theorem spatial (hi : Comparison.horizonInput (g ∘ coords)) :
    ∀ p ∈ horizon, drift (g ∘ coords) p 0 = 0 := by
  intro p hp
  rw [drift,PiLp.sub_apply,PiLp.smul_apply,lapse,smul_eq_mul,inv_mul_cancel₀ (hi _ hp).1.ne']
  simp [basisVec5]

theorem time_killing (h : StationaryVacuum g G) (hx : x ∈ region G) (u v : Vec5) :
    bilinForm5 ((g ∘ coords) x) (nabla (g ∘ coords) (fun _ => basisVec5 0) x u) v +
    bilinForm5 ((g ∘ coords) x) (nabla (g ∘ coords) (fun _ => basisVec5 0) x v) u = 0 := by
  have he (i j) : fderiv ℝ (fun y => (g ∘ coords) y i j) x (basisVec5 0) = 0 :=
    time_deriv (Multiplier.diff (region_patch h) hx ((region_patch h).hg i j))
      (fun t => congrFun (congrFun (invariant_metric h hx t) i) j)
  rw [← deformation (region_patch h) hx (differentiableAt_const (basisVec5 0)),Flow.contract _
    (differentiableAt_const _)]
  simp only [he,fderiv_const_apply,_root_.zero_apply,PiLp.zero_apply,mul_zero,zero_mul,
    add_zero,Finset.sum_const_zero]

theorem drift_pair (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords))
    (hx : x ∈ horizon) {u v : Vec5}
    (hu : fderiv ℝ radius x u = 0) (hv : fderiv ℝ radius x v = 0) :
    bilinForm5 ((g ∘ coords) x)
      (nabla (g ∘ coords) (Cylinder.extend (drift (g ∘ coords))) x u) v =
    bilinForm5 ((g ∘ coords) x) (nabla (g ∘ coords) (fun _ => basisVec5 0) x u) v := by
  have d := drift_field h hi
  have hg := covers h hx
  have hd := ((smooth_normal h).contDiffAt ((region_patch h).ho.mem_nhds hg)).differentiableAt
    (by simp)
  have ha := diff_lapse h hi hx
  have ht : DifferentiableAt ℝ (fun _ : Vec5 => basisVec5 0) x := differentiableAt_const _
  have he := (d.smooth_extension.contDiffAt
    (Ref.open_ref.mem_nhds (Cylinder.sphere_mem hx))).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (drift (g ∘ coords)) x := ht.sub (ha.smul hd)
  have hr : bilinForm5 ((g ∘ coords) x) (normal (g ∘ coords) x) v = 0 :=
    (recover (region_patch h) hg radius v).trans hv
  have hb (M : Matrix I I ℝ) (p q : Vec5) :
      bilinForm5 M (p-q) v = bilinForm5 M p v - bilinForm5 M q v := by
    simp only [bilinForm5,PiLp.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [LC.congr _ hx he hs d.agrees hu]
  unfold drift
  rw [LC.sub (Z := fun y => lapse (g ∘ coords) y • normal (g ∘ coords) y) _ ht (ha.smul hd),scale _ ha hd,hb,bilinForm5_add_left,bilinForm5_smul_left,
    bilinForm5_smul_left,hr,normal_pair h hi hx hu hv,mul_zero,mul_zero,add_zero,sub_zero]

theorem isometric (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords)) :
    Cylinder.tangential (g ∘ coords) (Cylinder.extend (drift (g ∘ coords))) := by
  intro y hy u v hu hv
  have he := ((drift_field h hi).smooth_extension.contDiffAt
    (Ref.open_ref.mem_nhds (Cylinder.sphere_mem hy))).differentiableAt (by simp)
  rw [deformation (region_patch h) (covers h hy) he,drift_pair h hi hy hu hv,
    drift_pair h hi hy hv hu]
  exact time_killing h (covers h hy) u v

end Surface

end TruthMines.Results.MyersPerryRigidity
