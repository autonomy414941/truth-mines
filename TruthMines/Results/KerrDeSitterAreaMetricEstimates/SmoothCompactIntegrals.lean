module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.CompactIntervalDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! # Smooth dependence of compact-interval integrals

Iterating the existing dominated Fréchet derivative theorem on the
same compact parameter interval proves all finite derivative orders.
The zeroth order is the native continuity theorem for a compact
parametric integral. This supports the Hadamard factorization and
the singular geodesic endpoint bootstrap. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory
open scoped Topology ContDiff Interval
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
universe u
variable {X:Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]

theorem compactIntegral_contDiff_nat (n:ℕ) {a b:ℝ} (hab:a≤b) :
    ∀ {Y:Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      {F:X×ℝ→Y},ContDiff ℝ n F→ContDiff ℝ n (fun x=>∫ t in a..b,F (x,t)) := by
  induction n with
  | zero =>
    intro Y _ _ _ F hF
    apply contDiff_zero.2
    have C:Continuous (fun x:X=>∫ t in Icc a b,F (x,t)) :=
      continuous_parametric_integral_of_continuous (f:=fun x t=>F (x,t)) hF.continuous isCompact_Icc
    convert C using 1
    funext x
    rw [intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]
  | succ n ih =>
    intro Y _ _ _ F hF
    have hf:ContDiff ℝ ((n:ℕ∞ω)+1) F:=by simpa only [Nat.cast_succ] using hF
    have d:=contDiff_succ_iff_fderiv.1 hf
    let H:=fun q:X×ℝ=>(fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ X ℝ)
    have hH:ContDiff ℝ n H := d.2.2.clm_comp contDiff_const
    have dir (x:X):HasFDerivAt (fun z=>∫ t in a..b,F (z,t)) (∫ t in a..b,H (x,t)) x := by
      apply compactInterval_fderiv (U:=univ) isOpen_univ (mem_univ x) hab
        hF.continuous.continuousOn hH.continuous.continuousOn
      intro y hy t ht
      have A:HasFDerivAt (fun z:X=>(z,t)) (ContinuousLinearMap.inl ℝ X ℝ) y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
      exact (d.1 (y,t)).hasFDerivAt.comp y A
    have e:fderiv ℝ (fun z=>∫t in a..b,F (z,t))=(fun z=>∫ t in a..b,H (z,t)) :=
      funext fun x=>(dir x).fderiv
    have HH:=ih hH
    apply (show ContDiff ℝ ((n:ℕ∞ω)+1) (fun x=>∫t in a..b,F (x,t))→_ by simpa only [Nat.cast_succ])
    apply contDiff_succ_iff_fderiv.2
    refine ⟨fun x=>(dir x).differentiableAt,by simp,?_⟩
    rw [e]
    exact HH

theorem compactIntegral_contDiff_infty {Y:Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {a b:ℝ} (hab:a≤b) {F:X×ℝ→Y} (hF:ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x=>∫ t in a..b,F (x,t)) :=
  contDiff_infty.2 fun n=>compactIntegral_contDiff_nat n hab (contDiff_infty.1 hF n)

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
