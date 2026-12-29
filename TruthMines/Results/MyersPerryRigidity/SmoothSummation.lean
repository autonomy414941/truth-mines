module
public import TruthMines.Results.MyersPerryRigidity.ModerateJets
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Local smooth summation with summable bounds for all directional derivatives. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
namespace Discount

structure NormalSum (U : Set Vec5) (f : ℕ → Scalar) : Prop where
  smooth : ∀ n, ContDiffOn ℝ ∞ (f n) U
  bounded : ∀ l, majorant U (fun n => jets l (f n))

variable {U : Set Vec5} {f g : ℕ → Scalar}

theorem discount_normal (ho : IsOpen U) (hf : Moderate U f) (hg : Moderate U g)
    {c : ℝ} (hc : 0 < c) (h : ∀ n x, x ∈ U → g n x ≤ -c * n) :
    NormalSum U (fun n x => Real.exp (g n x) * f n x) := by
  refine ⟨fun n => (hg.smooth n).exp.mul (hf.smooth n),fun l => ?_⟩
  induction l generalizing f with
  | nil => exact discounted (hf.growth []) hc h
  | cons v l ih =>
    have hm := ((hg.derivative ho v).mul hf ho).add (hf.derivative ho v) ho
    refine (ih hm).congr fun n => ?_
    rw [jets]
    apply jets_congr ho
    intro x hx
    have hd := (diffAt ho (hg.smooth n) hx).hasFDerivAt.exp.fun_mul
      (diffAt ho (hf.smooth n) hx).hasFDerivAt
    simp only [diffV,hd.fderiv,_root_.add_apply,_root_.smul_apply,
      smul_eq_mul]
    ring

namespace NormalSum

theorem derivative (h : NormalSum U f) (ho : IsOpen U) (v : Vec5) :
    NormalSum U (fun n => diffV v (f n)) :=
  ⟨fun n => smooth_diffV ho (h.smooth n) v,fun l => h.bounded (v::l)⟩

theorem summable (h : NormalSum U f) {x} (hx : x ∈ U) :
    Summable fun n => f n x := by
  obtain ⟨u,hu,hb⟩ := h.bounded []
  exact .of_norm_bounded hu fun n => by rw [Real.norm_eq_abs]; exact hb n x hx

theorem derivative_bound (h : NormalSum U f) : ∃ u : ℕ → ℝ, Summable u ∧
    ∀ n x, x ∈ U → ‖fderiv ℝ (f n) x‖ ≤ u n := by
  choose a ha hb using (fun i => h.bounded [basisVec5 i])
  refine ⟨fun n => ∑ i, a i n,by simpa using (summable_sum (s := Finset.univ) (f := a) (fun i _ => ha i)),fun n x hx => ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
  · exact Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (hb i n x hx)
  intro v hv
  rw [Real.norm_eq_abs,evaluate]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((PiLp.norm_apply_le v i).trans hv.le)).trans
    (hb i n x hx)

theorem rate (h : NormalSum U f) (ho : IsOpen U) {x} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∑' n, f n y) (∑' n, fderiv ℝ (f n) x) x ∧
      Summable fun n => fderiv ℝ (f n) x := by
  obtain ⟨u,hu,hb⟩ := h.derivative_bound
  obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp ho x hx
  have hx' := Metric.mem_ball_self (x := x) hr
  refine ⟨?_,Summable.of_norm_bounded hu (fun n => hb n x hx)⟩
  exact hasFDerivAt_tsum_of_isPreconnected (f := f) (f' := fun n => fderiv ℝ (f n)) hu
    Metric.isOpen_ball (convex_ball x r).isPreconnected
    (fun n y hy => (diffAt ho (h.smooth n) (hi hy)).hasFDerivAt)
    (fun n y hy => hb n _ (hi hy)) hx' (h.summable hx) hx'

theorem smooth_tsum (h : NormalSum U f) (ho : IsOpen U) :
    ContDiffOn ℝ ∞ (fun x => ∑' n, f n x) U := by
  refine contDiffOn_infty.mpr fun k => ?_
  induction k generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (h.rate ho hx).1.continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_fderiv_apply
      (fun _ hx => (h.rate ho hx).1.differentiableAt.differentiableWithinAt)
      (by simp) fun v => ?_
    refine (ih (h.derivative ho v)).congr fun x hx => ?_
    obtain ⟨hd,hs⟩ := h.rate ho hx
    rw [fderivWithin_of_isOpen ho hx,hd.fderiv]
    exact (ContinuousLinearMap.apply ℝ ℝ v).map_tsum hs

end NormalSum

end Discount

end TruthMines.Results.MyersPerryRigidity
