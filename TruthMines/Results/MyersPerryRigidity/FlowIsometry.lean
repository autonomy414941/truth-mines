module
public import TruthMines.Results.MyersPerryRigidity.FlowDifferential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrate Killing on an invariant set. The flow and its derivative
are defined on the open ambient region, including at a boundary orbit. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open TruthMines.Core.Analysis.ODE
namespace Flow

variable {Z : VecField5} {m : Sym2Field5} {U : Set Vec5} {F : ℝ → VecField5}

theorem component {x : Vec5} (hz : DifferentiableAt ℝ Z x) (u : Vec5) (i : I) :
    fderiv ℝ Z x u i = ∑ j, u j * pderiv5 j (fun y => Z y i) x := by
  rw [← evaluate]
  change _ = fderiv ℝ (proj5CLM i ∘ Z) x u
  rw [fderiv_comp x (proj5CLM i).differentiableAt hz,ContinuousLinearMap.fderiv]
  rfl

theorem Solves.column (d : Solves Z U F) {x : Vec5} (hx : x ∈ U)
    (t : ℝ) (u : Vec5) (i : I) :
    HasDerivAt (fun s => fderiv ℝ (F s) x u i)
      (fderiv ℝ Z (F t x) (fderiv ℝ (F t) x u) i) t := by
  have hv := (d.variational hx t).2.clm_apply (hasDerivAt_const t u)
  simp only [map_zero,add_zero,ContinuousLinearMap.comp_apply] at hv
  exact (proj5CLM i).hasFDerivAt.comp_hasDerivAt t hv

theorem contract (m : Sym2Field5) {x : Vec5}
    (hz : DifferentiableAt ℝ Z x) (u v : Vec5) :
    (∑ i, ∑ j, u i * v j * lieDerivMetric5 Z m x i j) =
    ∑ i, ∑ j, ((fderiv ℝ (fun y => m y i j) x (Z x) * u i +
      m x i j * (fderiv ℝ Z x u) i) * v j + m x i j * u i * (fderiv ℝ Z x v) j) := by
  simp only [lieDerivMetric5,component hz,evaluate,mul_add,add_mul,Finset.sum_add_distrib,
    Finset.mul_sum,Finset.sum_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.sum_comm,Finset.sum_comm (f := fun i j =>
      ∑ k, m x i j * (u k * pderiv5 k (fun y => Z y i) x) * v j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem Solves.rate_at {W : Set Vec5} (d : Solves Z U F) (h : Patch m W) {x : Vec5}
    (hx : x ∈ U) (t : ℝ) (hm : F t x ∈ W) (u v : Vec5) :
    HasDerivAt (fun s => bilinForm5 (m (F s x)) (fderiv ℝ (F s) x u) (fderiv ℝ (F s) x v))
      (∑ i, ∑ j, fderiv ℝ (F t) x u i * fderiv ℝ (F t) x v j * lieDerivMetric5 Z m (F t x) i j)
      t := by
  have ht := d.maps t hx
  rw [contract m ((d.smooth.contDiffAt (d.openSet.mem_nhds ht)).differentiableAt (by simp))]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have hg := (Multiplier.diff h hm (h.hg i j)).hasFDerivAt.comp_hasDerivAt t (d.ode x hx t)
  exact (hg.mul (d.column hx t u i)).mul (d.column hx t v j)

theorem Solves.rate (d : Solves Z U F) (h : Patch m U) {x : Vec5}
    (hx : x ∈ U) (t : ℝ) (u v : Vec5) :
    HasDerivAt (fun s => bilinForm5 (m (F s x)) (fderiv ℝ (F s) x u) (fderiv ℝ (F s) x v))
      (∑ i, ∑ j, fderiv ℝ (F t) x u i * fderiv ℝ (F t) x v j * lieDerivMetric5 Z m (F t x) i j)
      t :=
  d.rate_at h hx t (d.maps t hx) u v

/-- It suffices to control the metric along the orbit and on the transported pair. -/
theorem Solves.isometry_pair {W : Set Vec5} (d : Solves Z U F) (h : Patch m W)
    {x : Vec5} (hx : x ∈ U) (hm : ∀ s, F s x ∈ W)
    (t : ℝ) (u v : Vec5)
    (hk : ∀ s, (∑ i, ∑ j, fderiv ℝ (F s) x u i * fderiv ℝ (F s) x v j *
      lieDerivMetric5 Z m (F s x) i j) = 0) :
    bilinForm5 (m (F t x)) (fderiv ℝ (F t) x u) (fderiv ℝ (F t) x v) =
      bilinForm5 (m x) u v := by
  let f := fun s => bilinForm5 (m (F s x)) (fderiv ℝ (F s) x u) (fderiv ℝ (F s) x v)
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    exact (d.rate_at h hx s (hm s) u v).congr_deriv (hk s)
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have hi : fderiv ℝ (F 0) x = ContinuousLinearMap.id ℝ Vec5 := (d.variational hx t).1
  simpa only [f,d.initial x hx,hi,ContinuousLinearMap.id_apply] using he

/-- Killing on the orbit suffices, including for an orbit on the horizon. -/
theorem Solves.isometry (d : Solves Z U F) (h : Patch m U)
    {x : Vec5} (hx : x ∈ U) (hk : ∀ t, ∀ i j, lieDerivMetric5 Z m (F t x) i j = 0)
    (t : ℝ) (u v : Vec5) :
    bilinForm5 (m (F t x)) (fderiv ℝ (F t) x u) (fderiv ℝ (F t) x v) =
      bilinForm5 (m x) u v := by
  apply d.isometry_pair h hx (fun s => d.maps s hx) t u v
  intro s
  simp only [hk,mul_zero,Finset.sum_const_zero]

end Flow

end TruthMines.Results.MyersPerryRigidity
