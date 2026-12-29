module
public import TruthMines.Results.MyersPerryRigidity.CylinderFlow
public import TruthMines.Results.MyersPerryRigidity.ProductMetric
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Auxiliary Riemannian metric from the time-zero horizon section, radial variable and time coordinate. -/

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
namespace Cylinder

variable {g : MetricField} {G : Set E} {x : Vec5}

def pairing (m : Sym2Field5) (x u v : Vec5) : ℝ :=
  fderiv ℝ radius x u * fderiv ℝ radius x v + u 0 * v 0 +
  bilinForm5 (m (ray x)) (fderiv ℝ ray x u) (fderiv ℝ ray x v)

private def bilinear (m : Sym2Field5) (x : Vec5) : Vec5 →ₗ[ℝ] Vec5 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (pairing m x)
    (by intros; simp only [pairing,map_add,PiLp.add_apply,bilinForm5_add_left]; ring)
    (by intros; simp only [pairing,map_smul,PiLp.smul_apply,bilinForm5_smul_left,smul_eq_mul]; ring)
    (by intros; simp only [pairing,map_add,PiLp.add_apply,bilinForm5_add_right]; ring)
    (by intros; simp only [pairing,map_smul,PiLp.smul_apply,bilinForm5_smul_right,smul_eq_mul]; ring)

def metric (m : Sym2Field5) : Sym2Field5 :=
  fun x i j => pairing m x (basisVec5 i) (basisVec5 j)

theorem pair_metric (m : Sym2Field5) (x u v : Vec5) :
    bilinForm5 (metric m x) u v = pairing m x u v := Form.represent (bilinear m x) u v

theorem positive (h : StationaryVacuum g G) (hx : x ∈ Ref.domain) (v : Vec5) (hv : v ≠ 0) :
    0 < bilinForm5 (metric (g ∘ coords) x) v v := by
  rw [pair_metric,pairing]
  by_cases hz : fderiv ℝ ray x v = 0
  · have hp : 0 < fderiv ℝ radius x v * fderiv ℝ radius x v + v 0 * v 0 := by
      by_cases hr : fderiv ℝ radius x v = 0
      · have ht : v 0 ≠ 0 := by
          intro h₀
          have he := ray_split hx v
          rw [hz,hr,h₀,smul_zero,zero_smul,zero_smul,add_zero,add_zero] at he
          exact hv he.symm
        exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr ht)
      exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hr) (mul_self_nonneg _)
    simpa [hz,bilinForm5] using hp
  apply add_pos_of_nonneg_of_pos (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  exact h.spatial _ (h.covers _ (ray_radius hx).ge) (coords (fderiv ℝ ray x v))
    (time_slot hx v) (fun he => hz (coords.injective (he.trans (map_zero _).symm)))

theorem regular (h : StationaryVacuum g G) : Patch (metric (g ∘ coords)) Ref.domain := by
  refine ⟨Ref.open_ref,?_,?_,fun x hx => Form.nonsingular (positive h hx)⟩
  · intro i j
    have hd (v : Vec5) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ ray x v) Ref.domain :=
      (smooth_ray.fderiv_of_isOpen Ref.open_ref (by simp)).clm_apply contDiffOn_const
    have hr (v : Vec5) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ radius x v) Ref.domain :=
      (smooth_radius.fderiv_of_isOpen Ref.open_ref (by simp)).clm_apply contDiffOn_const
    have hm (k l) := (h.toIK.smooth k l).comp smooth_ray
      (fun _ hx => h.covers _ (ray_radius hx).ge)
    change ContDiffOn ℝ ∞ (fun x => pairing (g ∘ coords) x (basisVec5 i) (basisVec5 j)) _
    exact (((hr _).mul (hr _)).add contDiffOn_const).add
      (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
        ((hm k l).mul (smoothComponent5 (hd _) k)).mul (smoothComponent5 (hd _) l))
  · intro y hy
    have hs : ((g ∘ coords) (ray y)).IsSymm := h.symmetric _ (h.covers _ (ray_radius hy).ge)
    ext i j
    change pairing (g ∘ coords) y (basisVec5 j) (basisVec5 i) = pairing (g ∘ coords) y (basisVec5 i) (basisVec5 j)
    unfold pairing
    rw [bilinForm5_symm hs (fderiv ℝ ray y (basisVec5 j)) (fderiv ℝ ray y (basisVec5 i))]
    ring

end Cylinder

end TruthMines.Results.MyersPerryRigidity
