module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.PlaneNormalChart
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaDistanceCalculus
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ArcSubdivision
import Mathlib.Tactic

/-! # Actual radial geodesic realizes the upper area length

The native Gauss chart preserves the radial kinetic metric along each
of its realized smooth geodesics. The resulting constant-speed arc is
an admissible curve for the original orbit area distance whenever
it lies in the regular region where the local conformal extension agrees. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped Interval ENNReal Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

namespace ConformalNormalChart
variable {μ : ℝ} {a : Plane→ℝ} {p : Plane} {hm : μ≠0} {ha : ContDiff ℝ ∞ a}
variable (N : ConformalNormalChart hm a ha p)

/-- The native radial geodesic has a smooth coordinate arc of constant
energy, by the exact Gauss radial pairing. -/
theorem radial_arc_regular_energy {v:Plane} (hv:v∈N.exp.source) :
    let γ:=fun t:ℝ=>N.exp (t•v)
    (∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ t) ∧
    (∀t∈Icc (0:ℝ) 1,conformalAreaPair μ a (γ t) (deriv γ t) (deriv γ t)=conformalAreaPair μ a p v v) := by
  let γ:=fun t:ℝ=>N.exp (t•v)
  have img(t:ℝ) (ht:t∈Icc (0:ℝ) 1) : t•v∈N.exp.source := by
    rw [N.source] at hv ⊢
    have H:‖v‖<N.r := by simpa [mem_ball,dist_zero_right] using hv
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg v)]) H
  have reg (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : ContDiffAt ℝ 1 γ t :=
    ((N.smooth.contDiffAt (N.exp.open_source.mem_nhds (img t ht))).of_le (by simp)).comp t
      (contDiffAt_id.smul contDiffAt_const)
  have der (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : deriv γ t=fderiv ℝ N.exp (t•v) v :=
    (((N.smooth.contDiffAt (N.exp.open_source.mem_nhds (img t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const v)).deriv
  have energy (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      conformalAreaPair μ a (γ t) (deriv γ t) (deriv γ t)=conformalAreaPair μ a p v v := by
    rw [der t ht]
    by_cases z:t=0
    · subst t
      simp only [γ,zero_smul,N.base,N.derivative,ContinuousLinearMap.id_apply]
    · have G:=N.gauss (t•v) (img t ht) v
      change conformalAreaPair μ a (γ t) (fderiv ℝ N.exp (t•v) (t•v))
        (fderiv ℝ N.exp (t•v) v)=conformalAreaPair μ a p (t•v) v at G
      simp only [map_smul,smul_apply,smul_eq_mul] at G
      exact mul_left_cancel₀ z G
  exact ⟨reg,energy⟩

theorem radial_upper_distance {F : Fields} {D : Set Plane}
    (hF : ContinuousOn (completionDensity F) D)
    {v : Plane} (hv : v∈N.exp.source)
    (inside : ∀ t∈Icc (0:ℝ) 1, N.exp (t•v)∈D)
    (positive : ∀ t∈Icc (0:ℝ) 1, 0<F.axial (N.exp (t•v)))
    (same : ∀t∈Icc (0:ℝ) 1, a (N.exp (t•v))=F.k (N.exp (t•v))) :
    areaDistance μ F D p (N.exp v) ≤ ENNReal.ofReal (Real.sqrt (conformalAreaPair μ a p v v)) := by
  let γ:=fun t:ℝ=>N.exp (t•v)
  obtain ⟨reg,energy⟩:=N.radial_arc_regular_energy hv
  have speed (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      areaSpeed μ F (γ t) (deriv γ t)=Real.sqrt (conformalAreaPair μ a p v v) := by
    have E:=energy t ht
    rw [pair_eval,same t ht] at E
    change areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=_ at E
    rw [←E,←areaSpeed_sq μ F (positive t ht),Real.sqrt_sq (areaSpeed_nonneg μ F _ _)]
  have arc:HasAreaChain μ F D (γ 0) (γ 1) (areaArcLength μ F γ) :=
    .arc γ reg (fun _ ht=>inside _ ht)
  have L:=areaDistance_le arc
  have S:∀ t∈uIcc (0:ℝ) 1,areaSpeed μ F (γ t) (deriv γ t)=Real.sqrt (conformalAreaPair μ a p v v) := by
    rw [uIcc_of_le zero_le_one];exact speed
  rw [areaArcLength_eq_integral μ F hF reg (fun _ ht=>inside _ ht),intervalIntegral.integral_congr S,intervalIntegral.integral_const] at L
  simpa [γ,N.base] using L

end ConformalNormalChart
end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
