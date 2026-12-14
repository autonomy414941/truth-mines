module

public import TruthMines.LacunarySeries.Tail
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Differentiating lacunary series on the unit disc

Sublinear height bounds give absolute convergence on the open unit disc
and uniform summable bounds for the differentiated terms on smaller discs.
Consequently the weighted sums are obtained by applying the Euler operator.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K]

variable {u : ℕ → ℕ} {ρ : ℝ} {s : Scale} {c : ℕ → K} {α : K} {σ : K →+* ℂ}

variable {z : ℂ}

/-- Lacunary power series at a complex argument in the chosen embedding. -/
def series (σ : K →+* ℂ) (u : ℕ → ℕ) (c : ℕ → K) (z : ℂ) : ℂ :=
  ∑' n, σ (c n) * z ^ u n

theorem Small.summable (hc : Small u c) (hu : Hadamard u ρ) (σ : K →+* ℂ) (hz : ‖z‖ < 1) :
    Summable fun n => σ (c n) * z ^ u n := by
  by_cases h : z = 0
  · subst z
    simp [zero_pow (hu.pos _).ne']
  obtain ⟨_,hb⟩ := hc.geometric_at σ hu (norm_pos_iff.mpr h) hz
  exact hb.summable hu

private theorem summable_majorant (hc : Small u c) (hu : Hadamard u ρ) (σ : K →+* ℂ)
    {R : ℝ} (hR : 0 < R) (hR' : R < 1) :
    Summable (fun n => ‖σ (c n)‖ * ((u n : ℝ) * R ^ (u n - 1))) := by
  have hn : ‖(R : ℂ)‖ < 1 := by simpa [abs_of_pos hR] using hR'
  have ht := ((hc.weight hu 1).summable hu σ hn).norm.mul_left R⁻¹
  refine ht.congr fun n => ?_
  simp only [weight, pow_one, map_mul, map_natCast, norm_mul, norm_pow,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [pow_sub₀ _ hR.ne' (hu.pos n), pow_one]
  field_simp

/-- A radius bound for differentiating a series of monomials.
The exponents may vanish or repeat. -/
theorem hasDerivAt_gapSeries {a : ℕ → ℂ} {R : ℝ} (hr : ‖z‖ < R)
    (hs : Summable (fun n => a n * z ^ u n))
    (hm : Summable (fun n => ‖a n‖ * ((u n : ℝ) * R ^ (u n - 1)))) :
    HasDerivAt (fun x => ∑' n, a n * x ^ u n)
      (∑' n, a n * ((u n : ℂ) * z ^ (u n - 1))) z := by
  have ht : z ∈ Metric.ball (0 : ℂ) R := by simpa using hr
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n x => a n * x ^ u n)
    (g' := fun n x => a n * ((u n : ℂ) * x ^ (u n - 1)))
    hm Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun n y _ => (hasDerivAt_pow (u n) y).const_mul _) ?_ ht hs ht
  intro n y hy
  have h : ‖y‖ ≤ R := (show ‖y‖ < R by simpa using hy).le
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h _) (Nat.cast_nonneg _)) (norm_nonneg _)

theorem Small.derivative (hc : Small u c) (hu : Hadamard u ρ) (σ : K →+* ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt (series σ u c)
      (∑' n, σ (c n) * ((u n : ℂ) * z ^ (u n - 1))) z := by
  obtain ⟨R,hr,hR⟩ := exists_between hz
  have hm := summable_majorant hc hu σ ((norm_nonneg _).trans_lt hr) hR
  exact hasDerivAt_gapSeries hr (hc.summable hu σ hz) hm

theorem Small.analytic (hc : Small u c) (hu : Hadamard u ρ) (σ : K →+* ℂ) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (series σ u c) z := by
  have hd : DifferentiableOn ℂ (series σ u c) {w | ‖w‖ < 1} :=
    fun _ h => (hc.derivative hu σ h).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (isOpen_lt continuous_norm continuous_const |>.mem_nhds hz)

theorem series_euler (hc : Small u c) (hu : Hadamard u ρ) (σ : K →+* ℂ) (hz : ‖z‖ < 1)
    (l : ℕ) : series σ u (weight u c (l+1)) =ᶠ[𝓝 z] id * deriv (series σ u (weight u c l)) := by
  filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hz] with w hw
  rw [Pi.mul_apply, id_eq, ((hc.weight hu l).derivative hu σ hw).deriv, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [weight, map_mul, map_pow, map_natCast, pow_succ]
  conv_lhs => rhs; rw [← Nat.sub_add_cancel (hu.pos n), pow_succ]
  ring

omit [NumberField K] in
theorem moment_eq_series (σ : K →+* ℂ) (α : K) (u : ℕ → ℕ) (c : ℕ → K) (l : ℕ) :
    moment σ α u c l = series σ u (weight u c l) (σ α) := by
  simp only [moment, series, map_mul, map_pow]

end TruthMines.LacunarySeries
