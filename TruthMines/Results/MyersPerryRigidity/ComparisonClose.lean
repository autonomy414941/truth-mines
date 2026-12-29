module
public import TruthMines.Results.MyersPerryRigidity.ComparisonData
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.Statement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! Convert the exact ranges in Close to finite-dimensional jet bounds. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open TruthMines.Core.Geometry.Lorentzian Filter Topology Matrix
namespace Comparison

variable {g g₀ : MetricField} {U U₀ : Set E} {x : E} {R ε : ℝ}

theorem diff (ho : IsOpen U) (hx : x ∈ U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    DifferentiableAt ℝ f x := (hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)

private theorem diff_sub (h : StationaryVacuum g U) (h₀ : StationaryVacuum g₀ U₀)
    (hx : x ∈ U) (hx₀ : x ∈ U₀) (i j k : I) :
    D k (fun y => g y i j - g₀ y i j) x =
      D k (fun y => g y i j) x - D k (fun y => g₀ y i j) x :=
  Coordinate.partialAlong_sub e (diff h.domain hx (h.smooth i j)) (diff h₀.domain hx₀ (h₀.smooth i j)) k

private theorem second_sub (h : StationaryVacuum g U) (h₀ : StationaryVacuum g₀ U₀)
    (hx : x ∈ U) (hx₀ : x ∈ U₀) (i j k l : I) :
    D l (D k (fun y => g y i j - g₀ y i j)) x =
      D l (D k (fun y => g y i j)) x - D l (D k (fun y => g₀ y i j)) x := by
  have he : D k (fun y => g y i j - g₀ y i j) =ᶠ[𝓝 x]
      fun y => D k (fun w => g w i j) y - D k (fun w => g₀ w i j) y := by
    filter_upwards [h.domain.mem_nhds hx,h₀.domain.mem_nhds hx₀] with y hy hy₀
    exact diff_sub h h₀ hy hy₀ i j k
  exact (Coordinate.partialAlong_congr_nhds e he l).trans (Coordinate.partialAlong_sub e
    (diff h.domain hx (smooth_D h.domain (h.smooth i j) k))
    (diff h₀.domain hx₀ (smooth_D h₀.domain (h₀.smooth i j) k)) _)

theorem close_jet (h : StationaryVacuum g U) (h₀ : StationaryVacuum g₀ U₀)
    (he : 0 < ε) (hc : Close g g₀ R ε) (hx : 1 ≤ r x) (hr : r x ≤ R) :
    ‖jet g x - jet g₀ x‖ < ε := by
  rw [Prod.norm_def,max_lt_iff]
  constructor
  · refine (pi_norm_lt_iff he).mpr fun i => (pi_norm_lt_iff he).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact (hc x hx i j).1
  · refine (pi_norm_lt_iff he).mpr fun k => (pi_norm_lt_iff he).mpr fun i =>
      (pi_norm_lt_iff he).mpr fun j => ?_
    have hb := (hc x hx i j).2.1 hr k
    rw [diff_sub h h₀ (h.covers x hx) (h₀.covers x hx)] at hb
    rw [Real.norm_eq_abs]
    exact hb

theorem close_full (h : StationaryVacuum g U) (h₀ : StationaryVacuum g₀ U₀)
    (he : 0 < ε) (hc : Close g g₀ R ε) (hx : 1 ≤ r x) (hr : r x ≤ R) (hr₂ : r x ≤ 2) :
    ‖full g x - full g₀ x‖ < ε := by
  rw [Prod.norm_def,max_lt_iff]
  refine ⟨close_jet h h₀ he hc hx hr, (pi_norm_lt_iff he).mpr fun l => ?_⟩
  rw [Prod.norm_def,max_lt_iff]
  constructor
  · refine (pi_norm_lt_iff he).mpr fun i => (pi_norm_lt_iff he).mpr fun j => ?_
    have hb := (hc x hx i j).2.1 hr l
    rw [diff_sub h h₀ (h.covers x hx) (h₀.covers x hx)] at hb
    rw [Real.norm_eq_abs]
    exact hb
  · refine (pi_norm_lt_iff he).mpr fun k => (pi_norm_lt_iff he).mpr fun i =>
      (pi_norm_lt_iff he).mpr fun j => ?_
    have hb := (hc x hx i j).2.2 hr₂ l k
    rw [second_sub h h₀ (h.covers x hx) (h₀.covers x hx)] at hb
    rw [Real.norm_eq_abs]
    exact hb

theorem shift_derivative {f : E → ℝ} {s : ℝ} (hd : DifferentiableAt ℝ f (shift s x))
    (he : (f ∘ shift s) =ᶠ[𝓝 x] f) :
    fderiv ℝ f (shift s x) = fderiv ℝ f x := by
  have hs := (hasFDerivAt_id (𝕜 := ℝ) x).add_const (s • e 0)
  have h := hd.hasFDerivAt.comp x hs
  exact (h.congr_of_eventuallyEq he.symm).fderiv.symm

theorem shift_D {f : E → ℝ} {s : ℝ} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hi : MapsTo (shift s) U U)
    (he : ∀ y ∈ U, f (shift s y) = f y) (hx : x ∈ U) (i : I) :
    D i f (shift s x) = D i f x := by
  have ht : (f ∘ shift s) =ᶠ[𝓝 x] f := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact he y hy
  unfold D Coordinate.partialAlong
  rw [shift_derivative (diff ho (hi hx) hf) ht]

theorem shift_jet (h : StationaryVacuum g U) (hx : x ∈ U) (s : ℝ) :
    jet g (shift s x) = jet g x := by
  apply Prod.ext
  · exact congrArg (fun m : Matrix I I ℝ => fun i j => m i j) (h.stationary s x hx)
  · funext k i j
    exact shift_D h.domain (h.smooth i j) (h.invariant s)
      (fun y hy => congrFun (congrFun (h.stationary s y hy) i) j) hx k

theorem shift_n (x : E) (s : ℝ) : Ref.n (shift s x) = Ref.n x := by
  ext i
  by_cases hi : i = 0
  · simp [hi]
  · simp only [Ref.n,Ref.r_shift]
    simp [shift,e,hi]

theorem shift_H (h : StationaryVacuum g U) (hx : 1 ≤ r x) (s : ℝ) (X : E) :
    H g (shift s x) X = H g x X := by
  have hm : MapsTo (shift s) {y | 0 < r y} {y | 0 < r y} := by
    intro y hy
    change 0 < r (shift s y)
    rw [Ref.r_shift]; exact hy
  have hs (i) (y : E) (hy : 0 < r y) : D i r (shift s y) = D i r y :=
    shift_D Ref.open_domain Ref.smooth_r hm (fun z _ => Ref.r_shift s z) hy i
  have hr := zero_lt_one.trans_le hx
  have h₂ (i j) : D i (D j r) (shift s x) = D i (D j r) x :=
    shift_D Ref.open_domain (smooth_D Ref.open_domain Ref.smooth_r j) hm
      (fun z hz => hs j z hz) hr i
  simp only [H,hess,state,gamma,mat,h₂,hs _ x hr,shift_jet h (h.covers x hx)]

theorem shift_F (h : StationaryVacuum g U) (hx : x ∈ U) (s : ℝ) :
    F g (shift s x) = F g x := by
  simp only [F,normSq,state,mat,shift_jet h hx,shift_n]

theorem shift_time (h : StationaryVacuum g U) (hx : x ∈ U) (s : ℝ) (X : E) :
    time (state g (shift s x) X) = time (state g x X) := by
  simp only [time,state,mat,shift_jet h hx,shift_n]

theorem shift_rate (h : StationaryVacuum g U) (hx : 1 ≤ r x) (s : ℝ) :
    fderiv ℝ (F g) (shift s x) = fderiv ℝ (F g) x := by
  apply shift_derivative
  · exact open_value h cd_normSq (by rwa [Ref.r_shift]) 0
  · filter_upwards [h.domain.mem_nhds (h.covers x hx)] with y hy
    exact shift_F h hy s

end Comparison

end TruthMines.Results.MyersPerryRigidity
