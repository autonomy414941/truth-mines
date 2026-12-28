module

public import TruthMines.Results.VacuumCurvatureContinuation.RadialFrame
import Mathlib.Tactic.Abel

/-! # Structure equation for the coframe on the closed cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Radial

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem co_smooth (h : Data g E R Λ) (hp : p ∈ cone R) :
    ContDiffAt ℝ ∞ (co g E) p :=
  (h.project_smooth hp).clm_comp contDiffAt_const

theorem push_smooth (h : Data g E R Λ) (hp : p ∈ cone R) :
    ContDiffAt ℝ ∞ (push E) p :=
  contDiffAt_const.clm_comp (h.legs_smooth hp)

theorem legs_rate (h : Data g E R Λ) (hp : p ∈ cone R) (v : V) (y : Col) :
    legs E p (gauge g E p v y) = fderiv ℝ (legs E) p v y +
      symbol g p v (legs E p y) := by
  rw [← decompose v]
  simp only [map_sum,sum_apply,map_smul,
    smul_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← smul_add]
    exact congrArg (fun x : Col => v i • x) (DFunLike.congr_fun (h.transform hp i) y)

theorem co_rate (h : Data g E R Λ) (hp : p ∈ cone R) (v u : V) :
    fderiv ℝ (co g E) p v u + gauge g E p v (co g E p u) =
      project g E p (symbol g p v (flat u)) := by
  have hl := (h.legs_smooth hp).differentiableAt (by simp)
  have hc := (co_smooth h hp).differentiableAt (by simp)
  have he := cone_deriv h.pos hp (hl.clm_apply (hc.clm_apply (differentiableAt_const u)))
    (differentiableAt_const (flat u)) (fun _ hq => h.restore hq _)
  have hd := congrArg (fun L : V →L[ℝ] Col => L v) he
  rw [apply_deriv hl (hc.clm_apply (differentiableAt_const u)),eval_deriv hc,
    fderiv_const_apply,zero_apply] at hd
  conv_lhs => rw [← h.inverse hp (_+_)]
  rw [map_add,legs_rate h hp,← add_assoc,hd,zero_add]
  exact congrArg (fun x => project g E p (symbol g p v x)) (h.restore hp _)

theorem symbol_symm (h : Data g E R Λ) (hp : p ∈ cone R) (v u : V) :
    symbol g p v (flat u) = symbol g p u (flat v) := by
  rw [← decompose v,← decompose u]
  simp only [map_sum,sum_apply,map_smul,
    smul_apply,flat_d,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [smul_comm]
  have he : symbol g p (d j) (e i) = symbol g p (d i) (e j) := by
    ext k
    rw [symbol_coord,symbol_coord]
    exact Coordinate.christoffel_symm d h.reg.domain h.reg.vacuum.lorentzian.symm (h.sub hp) k j i
  rw [he]

theorem torsion (h : Data g E R Λ) (hp : p ∈ cone R) (v u : V) :
    fderiv ℝ (co g E) p v u + gauge g E p v (co g E p u) =
      fderiv ℝ (co g E) p u v + gauge g E p u (co g E p v) := by
  rw [co_rate h hp,co_rate h hp,symbol_symm h hp]

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
