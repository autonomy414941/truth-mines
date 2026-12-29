module
public import TruthMines.Results.MyersPerryRigidity.MetricDerivative
public import TruthMines.Results.MyersPerryRigidity.RadialGeometry
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radial null gradient, its second fundamental form and acceleration. -/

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
variable {m : Sym2Field5} {W : Set Vec5} {x : Vec5}
  {g : MetricField} {G : Set E} {a : Scalar}

theorem smooth_vector (h : Patch m W) (ha : ContDiffOn ℝ ∞ a W) :
    ContDiffOn ℝ ∞ (vector m a) W :=
  coords.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr (cd_grad h ha))

theorem vector_action (h : Patch m W) (hx : x ∈ W) (ha : ContDiffOn ℝ ∞ a W)
    (u : Vec5) :
    coords (nabla m (vector m a) x u) = shape m a x *ᵥ coords u := by
  rw [along m ((smooth_vector h ha).contDiffAt (h.ho.mem_nhds hx) |>.differentiableAt (by simp)),
    ← deriv_grad h hx ha]
  ext i
  rw [mulVec,dotProduct]
  change (∑ j, u j * Optics.deriv m (grad m a) x i j) =
    ∑ j, Optics.deriv m (grad m a) x i j * u j
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem hessian (h : Patch m W) (hx : x ∈ W) (ha : ContDiffOn ℝ ∞ a W) (u v : Vec5) :
    bilinForm5 (m x) (nabla m (vector m a) x u) v =
      bilinForm5 (of (Hess m a x)) u v := by
  rw [bilinForm5_symm (h.hs x hx),bilinForm5_symm (symm_Hess h hx ha)]
  change form (m x) (coords v) (coords (nabla m (vector m a) x u)) =
    form (of (Hess m a x)) (coords v) (coords u)
  rw [Ref.form_dot,Ref.form_dot,vector_action h hx ha,shape,mulVec_mulVec,← mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.hd x hx)),one_mul]

theorem smooth_normal (h : StationaryVacuum g G) :
    ContDiffOn ℝ ∞ (normal (g ∘ coords)) (region G) :=
  smooth_vector (region_patch h) (region_radius G)

theorem normal_action (h : StationaryVacuum g G) (hx : x ∈ horizon) :
    nabla (g ∘ coords) (normal (g ∘ coords)) x (normal (g ∘ coords) x) =
      (speed (g ∘ coords) x/2) • normal (g ∘ coords) x := by
  apply coords.injective
  refine (vector_action (region_patch h) (covers h hx) (region_radius _) _).trans ?_
  change shape (g ∘ coords) radius x *ᵥ grad (g ∘ coords) radius x = _
  rw [shape,← mulVec_mulVec,gradient_slot h hx,mulVec_smul,map_smul]
  rfl

theorem normal_pair (h : StationaryVacuum g G) (hi : Comparison.horizonInput (g ∘ coords))
    (hx : x ∈ horizon) {u v : Vec5}
    (hu : fderiv ℝ radius x u = 0) (hv : fderiv ℝ radius x v = 0) :
    bilinForm5 ((g ∘ coords) x) (nabla (g ∘ coords) (normal (g ∘ coords)) x u) v = 0 := by
  refine (hessian (region_patch h) (covers h hx) (region_radius _) u v).trans ?_
  have he := critical h hx (fun z hz => by rw [expansion_zero h hi hx,expansion_zero h hi hz])
  rw [expansion_zero h hi hx,mul_zero] at he
  have hh (w : Vec5) (hw : fderiv ℝ radius x w = 0) :
      bilinForm5 (of (Hess (g ∘ coords) radius x)) w w = 0 := by
    apply (optical_bound h hx).2 he.symm (coords w)
    rw [dotProduct_comm]
    exact (evaluate radius x w).symm.trans hw
  have hs := hh (u+v) (by rw [map_add,hu,hv,add_zero])
  rw [bilinForm5_add_left,bilinForm5_add_right,bilinForm5_add_right,hh u hu,hh v hv,
    bilinForm5_symm (symm_Hess (region_patch h) (covers h hx) (region_radius _)) v u] at hs
  linarith only [hs]

end LC

end TruthMines.Results.MyersPerryRigidity
