import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences
import TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity.Defs

/-!
# Infinite-Shell Dynamical Obukhov Blow-Up Construction (`1 < b < α / 2`)

Pure-kernel Lean 4 construction of genuine `C¹` infinite-shell (`K = ∞`) dynamical blow-up
trajectories for the viscous lacunary Obukhov shell model of the 3D incompressible Navier–Stokes
equations (formalizing the dynamical ODE cascade of Stan Palasek, *Finite-time blow-up in an
elementary model of the 3D Navier–Stokes equations*, `arXiv:2605.13827v1`, May 2026, Theorems 1.3 &
1.8 and Propositions 3.3 & 3.4):

1. **Backward Nagumo–Grönwall Trapping-Rectangle Invariance & `C¹` Viscous Cutoff Splines**
   (`backward_trapping_rectangle_invariance`, `smoothCutoffRamp`, `smoothCutoffSpline`,
   `hasDerivAt_smoothCutoffSpline`, `smoothCutoffSpline_le_max`, `max_le_smoothCutoffSpline`).
2. **Clamped Picard–Lindelöf Existence of Trapped Finite-Cutoff Galerkin Solutions**
   (`galerkin_rescaled_obukhov_trapped_solution_of_barriers`): solves the finite-dimensional
   Galerkin ODE backward from `t = 0` to `t = -T₀` via `IsPicardLindelof` on the box-clamped vector
   field and removes the clamp globally on `[-T₀, 0]` via backward Nagumo invariance.
3. **Countable-Product Tychonoff–Arzelà–Ascoli `K → ∞` Limit Theorem**
   (`infinite_shell_rescaled_obukhov_solution_of_barriers`): extracts a uniformly convergent
   infinite-shell subsequence across all `k ∈ ℕ` via `BoundedContinuousFunction.arzela_ascoli₂` and
   `CompactSpace.tendsto_subseq`, passes the integral equation to the `K = ∞` limit, and upgrades it
   via the Fundamental Theorem of Calculus to a full two-sided `HasDerivAt` solution of
   `obukhovInfiniteRescaledRHS` on `[-T₀, 0]`.
4. **Solution-Level Double-Exponential Viscous Blow-Up (`1 < b < α / 2`)**
   (`doubleExp_infinite_shell_dynamical_blowup_of_b_lt_half_alpha`): constructs explicit uniform
   low-shell and high-shell barriers `(η_k, ζ_k, ρ_k)` and proves the existence of an actual `C¹`
   infinite-shell physical solution `(X(t), f(t))` on `[-T₀, 0]` from `𝒞^∞` initial data with
   uniformly bounded kinetic energy and smooth forcing vanishing in every `𝒞^σ` norm as `t → 0⁻`
   (and strictly unforced near `t = 0` on every individual mode) that blows up out of `𝒞^s` and
   `H^s` at `t = 0`.
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators BoundedContinuousFunction NNReal Topology

/-! ## Section 1: Backward Nagumo–Grönwall trapping invariance and `C¹` cutoff splines -/

/-- Exact everywhere differentiability of `u ↦ (max 0 u)²` on `ℝ` with derivative `2 max 0 u`. -/
theorem hasDerivAt_sq_max_zero (u : ℝ) :
    HasDerivAt (fun y : ℝ => (max (0 : ℝ) y) ^ 2) (2 * max (0 : ℝ) u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hzero : 2 * max (0 : ℝ) u = 0 := by rw [max_eq_left hu.le, mul_zero]
    rw [hzero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with y hy
    show (max (0 : ℝ) y) ^ 2 = 0
    rw [max_eq_left hy.le, zero_pow (by decide)]
  · have hzero : 2 * max (0 : ℝ) 0 = 0 := by simp
    rw [hzero, hasDerivAt_iff_tendsto]
    refine squeeze_zero (g := fun y : ℝ => |y|)
      (fun y => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
      (fun y => ?_) ?_
    · simp only [sub_zero, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        smul_zero, Real.norm_eq_abs]
      by_cases hy : y = 0
      · simp [hy]
      · have habs_pos : 0 < |y| := abs_pos.mpr hy
        have hle_sq : |(max (0 : ℝ) y) ^ 2| ≤ |y| ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _), sq_abs]
          rcases le_total y 0 with hyn | hyp
          · rw [max_eq_left hyn, zero_pow (by decide)]; exact sq_nonneg y
          · rw [max_eq_right hyp]
        calc |y|⁻¹ * |(max (0 : ℝ) y) ^ 2|
            ≤ |y|⁻¹ * |y| ^ 2 := mul_le_mul_of_nonneg_left hle_sq (inv_nonneg.mpr habs_pos.le)
          _ = |y| := by field_simp [habs_pos.ne']
    · simpa using (continuous_abs.tendsto (0 : ℝ))
  · have hpos : 2 * max (0 : ℝ) u = 2 * u := by rw [max_eq_right hu.le]
    rw [hpos]
    have hid : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    refine hid.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with y hy
    show (max (0 : ℝ) y) ^ 2 = y ^ 2
    rw [max_eq_right hy.le]

/-- Coordinatewise clamping projection `π(η, ζ, x)_k = min ζ_k (max η_k x_k)` onto `[η_k, ζ_k]`. -/
def clampToBox (η ζ x : ℕ → ℝ) (k : ℕ) : ℝ :=
  min (ζ k) (max (η k) (x k))

theorem clampToBox_mem {η ζ x : ℕ → ℝ} {k : ℕ} (hηζ : η k ≤ ζ k) :
    η k ≤ clampToBox η ζ x k ∧ clampToBox η ζ x k ≤ ζ k := by
  unfold clampToBox
  exact ⟨le_min hηζ (le_max_left _ _), min_le_left _ _⟩

theorem clampToBox_eq_of_mem {η ζ x : ℕ → ℝ} {k : ℕ} (h1 : η k ≤ x k) (h2 : x k ≤ ζ k) :
    clampToBox η ζ x k = x k := by
  unfold clampToBox
  rw [max_eq_right h1, min_eq_right h2]

theorem clampToBox_idem (η ζ x : ℕ → ℝ) (k : ℕ) (hηζ : η k ≤ ζ k) :
    clampToBox η ζ (clampToBox η ζ x) k = clampToBox η ζ x k :=
  clampToBox_eq_of_mem (clampToBox_mem hηζ).1 (clampToBox_mem hηζ).2

theorem abs_clampToBox_sub_le (η ζ x y : ℕ → ℝ) (k : ℕ) :
    |clampToBox η ζ x k - clampToBox η ζ y k| ≤ |x k - y k| := by
  unfold clampToBox
  have hmax : |max (η k) (x k) - max (η k) (y k)| ≤ |x k - y k| := by
    rcases le_total (η k) (x k) with hx | hx <;> rcases le_total (η k) (y k) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  set u := max (η k) (x k)
  set v := max (η k) (y k)
  have hmin : |min (ζ k) u - min (ζ k) v| ≤ |u - v| := by
    rcases le_total (ζ k) u with hu | hu <;> rcases le_total (ζ k) v with hv | hv
    · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right hu, min_eq_right hv]
  exact le_trans hmin hmax

theorem sq_sub_clampToBox_eq {η ζ x : ℕ → ℝ} {k : ℕ} (hηζ : η k ≤ ζ k) :
    (x k - clampToBox η ζ x k) ^ 2 =
      (max (0 : ℝ) (x k - ζ k)) ^ 2 + (max (0 : ℝ) (η k - x k)) ^ 2 := by
  unfold clampToBox
  rcases lt_trichotomy (x k) (η k) with hlt | heq | hgt
  · have h1 : max (η k) (x k) = η k := max_eq_left hlt.le
    have h2 : min (ζ k) (η k) = η k := min_eq_right hηζ
    have h3 : max (0 : ℝ) (x k - ζ k) = 0 := max_eq_left (by linarith)
    have h4 : max (0 : ℝ) (η k - x k) = η k - x k := max_eq_right (by linarith)
    rw [h1, h2, h3, h4]; ring
  · rw [heq]
    have h1 : max (η k) (η k) = η k := max_self _
    have h2 : min (ζ k) (η k) = η k := min_eq_right hηζ
    have h3 : max (0 : ℝ) (η k - ζ k) = 0 := max_eq_left (by linarith)
    rw [h1, h2, h3]; simp
  · rcases le_or_gt (x k) (ζ k) with hle | hgt2
    · have h1 : max (η k) (x k) = x k := max_eq_right hgt.le
      have h2 : min (ζ k) (x k) = x k := min_eq_right hle
      have h3 : max (0 : ℝ) (x k - ζ k) = 0 := max_eq_left (by linarith)
      have h4 : max (0 : ℝ) (η k - x k) = 0 := max_eq_left (by linarith)
      rw [h1, h2, h3, h4]; ring
    · have h1 : max (η k) (x k) = x k := max_eq_right hgt.le
      have h2 : min (ζ k) (x k) = ζ k := min_eq_left hgt2.le
      have h3 : max (0 : ℝ) (x k - ζ k) = x k - ζ k := max_eq_right (by linarith)
      have h4 : max (0 : ℝ) (η k - x k) = 0 := max_eq_left (by linarith)
      rw [h1, h2, h3, h4]; ring

/-- **Backward Nagumo–Grönwall Trapping-Rectangle Invariance Theorem**
(`arXiv:2605.13827v1` Propositions 3.3 & 3.4):
if `x` solves `x_k'(t) = F_k(t, x(t))` on `[-T, 0]` with `η_k(0) ≤ x_k(0) ≤ ζ_k(0)` (`0 ≤ k ≤ K`),
weak backward boundary inequalities on the faces of `[η(t), ζ(t)]`, and Lipschitz control against
`clampToBox (η t) (ζ t)`, then `η_k(t) ≤ x_k(t) ≤ ζ_k(t)` for all `t ∈ [-T, 0]` and `k ≤ K`. -/
theorem backward_trapping_rectangle_invariance {T L : ℝ} (hT : 0 ≤ T) (_hL : 0 ≤ L)
    (K : ℕ) (F : ℝ → (ℕ → ℝ) → ℕ → ℝ) (η ζ η' ζ' x : ℝ → ℕ → ℝ)
    (hbox : ∀ t ∈ Set.Icc (-T) 0, ∀ k ≤ K, η t k ≤ ζ t k)
    (hterm : ∀ k ≤ K, η 0 k ≤ x 0 k ∧ x 0 k ≤ ζ 0 k)
    (hx_deriv : ∀ t ∈ Set.Icc (-T) 0, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun s => x s k) (F t (x t) k) t)
    (hη_deriv : ∀ t ∈ Set.Icc (-T) 0, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun s => η s k) (η' t k) t)
    (hζ_deriv : ∀ t ∈ Set.Icc (-T) 0, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun s => ζ s k) (ζ' t k) t)
    (hupper_bdy : ∀ t ∈ Set.Icc (-T) 0, ∀ y : ℕ → ℝ,
      (∀ j ≤ K, η t j ≤ y j ∧ y j ≤ ζ t j) →
      ∀ k ≤ K, y k = ζ t k → ζ' t k ≤ F t y k)
    (hlower_bdy : ∀ t ∈ Set.Icc (-T) 0, ∀ y : ℕ → ℝ,
      (∀ j ≤ K, η t j ≤ y j ∧ y j ≤ ζ t j) →
      ∀ k ≤ K, y k = η t k → F t y k ≤ η' t k)
    (hlip : ∀ t ∈ Set.Icc (-T) 0,
      (∑ k ∈ Finset.range (K + 1),
        (F t (x t) k - F t (clampToBox (η t) (ζ t) (x t)) k) ^ 2) ≤
      L ^ 2 * ∑ k ∈ Finset.range (K + 1),
        (x t k - clampToBox (η t) (ζ t) (x t) k) ^ 2) :
    ∀ t ∈ Set.Icc (-T) 0, ∀ k ≤ K, η t k ≤ x t k ∧ x t k ≤ ζ t k := by
  let V : ℝ → ℝ := fun t =>
    ∑ k ∈ Finset.range (K + 1),
      ((max (0 : ℝ) (x t k - ζ t k)) ^ 2 + (max (0 : ℝ) (η t k - x t k)) ^ 2)
  let M : ℝ := L ^ 2 + 1
  let W : ℝ → ℝ := fun t => Real.exp (M * t) * V t
  have hW_deriv : ∀ t ∈ Set.Icc (-T) 0, ∃ d : ℝ, HasDerivAt W d t ∧ 0 ≤ d := by
    intro t ht
    have hV_term : ∀ k ∈ Finset.range (K + 1),
        HasDerivAt
          (fun s => (max (0 : ℝ) (x s k - ζ s k)) ^ 2 + (max (0 : ℝ) (η s k - x s k)) ^ 2)
          (2 * max (0 : ℝ) (x t k - ζ t k) * (F t (x t) k - ζ' t k) +
            2 * max (0 : ℝ) (η t k - x t k) * (η' t k - F t (x t) k)) t := by
      intro k hk
      have hdiff1 := (hx_deriv t ht k hk).sub (hζ_deriv t ht k hk)
      have hdiff2 := (hη_deriv t ht k hk).sub (hx_deriv t ht k hk)
      have hc1 := (hasDerivAt_sq_max_zero (x t k - ζ t k)).comp t hdiff1
      have hc2 := (hasDerivAt_sq_max_zero (η t k - x t k)).comp t hdiff2
      exact hc1.add hc2
    have hV_d : HasDerivAt V
        (∑ k ∈ Finset.range (K + 1),
          (2 * max (0 : ℝ) (x t k - ζ t k) * (F t (x t) k - ζ' t k) +
            2 * max (0 : ℝ) (η t k - x t k) * (η' t k - F t (x t) k))) t := by
      dsimp [V]
      exact (HasDerivAt.sum hV_term).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp)
    have hexp_d : HasDerivAt (fun s => Real.exp (M * s)) (Real.exp (M * t) * M) t := by
      have hlin : HasDerivAt (fun s => M * s) M t := by
        simpa using (hasDerivAt_id t).const_mul M
      exact hlin.exp
    have hW_d := hexp_d.mul hV_d
    refine ⟨_, hW_d, ?_⟩
    let π := clampToBox (η t) (ζ t) (x t)
    have hπ_mem : ∀ j ≤ K, η t j ≤ π j ∧ π j ≤ ζ t j :=
      fun j hj => clampToBox_mem (hbox t ht j hj)
    have hV_eq_dist : V t = ∑ k ∈ Finset.range (K + 1), (x t k - π k) ^ 2 := by
      dsimp [V, π]
      refine Finset.sum_congr rfl fun k hk => ?_
      exact (sq_sub_clampToBox_eq (hbox t ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).symm
    have hcoord_ge : ∀ k ∈ Finset.range (K + 1),
        -(F t (x t) k - F t π k) ^ 2 - (x t k - π k) ^ 2 ≤
          2 * max (0 : ℝ) (x t k - ζ t k) * (F t (x t) k - ζ' t k) +
            2 * max (0 : ℝ) (η t k - x t k) * (η' t k - F t (x t) k) := by
      intro k hk
      have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hηζ := hbox t ht k hkK
      rcases lt_trichotomy (x t k) (η t k) with hlt | heq | hgt
      · have hπk : π k = η t k := by
          dsimp [π, clampToBox]
          rw [max_eq_left hlt.le, min_eq_right hηζ]
        have hm1 : max (0 : ℝ) (x t k - ζ t k) = 0 := max_eq_left (by linarith)
        have hm2 : max (0 : ℝ) (η t k - x t k) = η t k - x t k := max_eq_right (by linarith)
        have hbdy := hlower_bdy t ht π hπ_mem k hkK hπk
        rw [hm1, hm2, hπk]
        have h1 : 2 * (η t k - x t k) * (F t π k - F t (x t) k) ≤
            2 * (η t k - x t k) * (η' t k - F t (x t) k) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hsq : 0 ≤ ((F t (x t) k - F t π k) - (η t k - x t k)) ^ 2 := sq_nonneg _
        nlinarith
      · have hπk : π k = η t k := by
          dsimp [π, clampToBox]
          rw [heq, max_self, min_eq_right hηζ]
        have hm1 : max (0 : ℝ) (x t k - ζ t k) = 0 := max_eq_left (by linarith)
        have hm2 : max (0 : ℝ) (η t k - x t k) = 0 := by simp [heq]
        rw [hm1, hm2]
        have h1 : 0 ≤ (F t (x t) k - F t π k) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (x t k - π k) ^ 2 := sq_nonneg _
        linarith
      · rcases le_or_gt (x t k) (ζ t k) with hle | hgt2
        · have hm1 : max (0 : ℝ) (x t k - ζ t k) = 0 := max_eq_left (by linarith)
          have hm2 : max (0 : ℝ) (η t k - x t k) = 0 := max_eq_left (by linarith)
          rw [hm1, hm2]
          have h1 : 0 ≤ (F t (x t) k - F t π k) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ (x t k - π k) ^ 2 := sq_nonneg _
          linarith
        · have hπk : π k = ζ t k := by
            dsimp [π, clampToBox]
            rw [max_eq_right hgt.le, min_eq_left hgt2.le]
          have hm1 : max (0 : ℝ) (x t k - ζ t k) = x t k - ζ t k := max_eq_right (by linarith)
          have hm2 : max (0 : ℝ) (η t k - x t k) = 0 := max_eq_left (by linarith)
          have hbdy := hupper_bdy t ht π hπ_mem k hkK hπk
          rw [hm1, hm2, hπk]
          have h1 : 2 * (x t k - ζ t k) * (F t (x t) k - F t π k) ≤
              2 * (x t k - ζ t k) * (F t (x t) k - ζ' t k) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have hsq : 0 ≤ ((F t (x t) k - F t π k) + (x t k - ζ t k)) ^ 2 := sq_nonneg _
          nlinarith
    have hsum_ge := Finset.sum_le_sum hcoord_ge
    have hlip_t := hlip t ht
    change (∑ k ∈ Finset.range (K + 1), (F t (x t) k - F t π k) ^ 2) ≤
      L ^ 2 * ∑ k ∈ Finset.range (K + 1), (x t k - π k) ^ 2 at hlip_t
    rw [← hV_eq_dist] at hlip_t
    have hV'_ge :
        -M * V t ≤
          ∑ k ∈ Finset.range (K + 1),
            (2 * max (0 : ℝ) (x t k - ζ t k) * (F t (x t) k - ζ' t k) +
              2 * max (0 : ℝ) (η t k - x t k) * (η' t k - F t (x t) k)) := by
      have hsplit_lhs :
          (∑ k ∈ Finset.range (K + 1), (-(F t (x t) k - F t π k) ^ 2 - (x t k - π k) ^ 2)) =
          -(∑ k ∈ Finset.range (K + 1), (F t (x t) k - F t π k) ^ 2) - V t := by
        rw [hV_eq_dist, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      rw [hsplit_lhs] at hsum_ge
      dsimp [M]; linarith
    have hexp_pos : 0 < Real.exp (M * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hV'_ge hexp_pos.le
    linarith
  have hmono : MonotoneOn W (Set.Icc (-T) 0) := by
    have hcont : ContinuousOn W (Set.Icc (-T) 0) := by
      intro t ht; rcases hW_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ W (interior (Set.Icc (-T) 0)) := by
      intro t ht; rcases hW_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-T) 0) hcont hdiff ?_
    intro t ht; rcases hW_deriv t (interior_subset ht) with ⟨d, hd, hd_ge⟩; rw [hd.deriv]; exact hd_ge
  intro t ht k hk
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-T) 0 := ⟨by linarith, le_rfl⟩
  have hW_le : W t ≤ W 0 := hmono ht h0_mem ht.2
  have hV0 : V 0 = 0 := by
    dsimp [V]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases hterm j hjK with ⟨h1, h2⟩
    have hm1 : max (0 : ℝ) (x 0 j - ζ 0 j) = 0 := max_eq_left (by linarith)
    have hm2 : max (0 : ℝ) (η 0 j - x 0 j) = 0 := max_eq_left (by linarith)
    rw [hm1, hm2]; ring
  have hW0 : W 0 = 0 := by dsimp [W]; rw [hV0, mul_zero]
  rw [hW0] at hW_le
  have hVt_nonneg : 0 ≤ V t :=
    Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hWt_nonneg : 0 ≤ W t := mul_nonneg (Real.exp_pos _).le hVt_nonneg
  have hWt_zero : W t = 0 := le_antisymm hW_le hWt_nonneg
  have hVt_zero : V t = 0 := by
    dsimp [W] at hWt_zero
    exact (mul_eq_zero.mp hWt_zero).resolve_left (Real.exp_pos _).ne'
  have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hterm_le :
      (max (0 : ℝ) (x t k - ζ t k)) ^ 2 + (max (0 : ℝ) (η t k - x t k)) ^ 2 ≤ V t :=
    Finset.single_le_sum
      (f := fun j => (max (0 : ℝ) (x t j - ζ t j)) ^ 2 + (max (0 : ℝ) (η t j - x t j)) ^ 2)
      (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hk_mem
  rw [hVt_zero] at hterm_le
  have hsq1 : 0 ≤ (max (0 : ℝ) (x t k - ζ t k)) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (max (0 : ℝ) (η t k - x t k)) ^ 2 := sq_nonneg _
  have hm1_zero : max (0 : ℝ) (x t k - ζ t k) = 0 := sq_eq_zero_iff.mp (by linarith)
  have hm2_zero : max (0 : ℝ) (η t k - x t k) = 0 := sq_eq_zero_iff.mp (by linarith)
  have h1 : x t k - ζ t k ≤ 0 := by
    have : x t k - ζ t k ≤ max (0 : ℝ) (x t k - ζ t k) := le_max_right _ _
    linarith
  have h2 : η t k - x t k ≤ 0 := by
    have : η t k - x t k ≤ max (0 : ℝ) (η t k - x t k) := le_max_right _ _
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Continuous viscous activation ramp `ρ_a(t) = max 0 (min 1 (2 (t + a) / a))` (`0` on `(-∞, -a]`,
`1` on `[-a / 2, ∞)`). -/
noncomputable def smoothCutoffRamp (a t : ℝ) : ℝ :=
  max 0 (min 1 (2 * (t + a) / a))

theorem continuous_smoothCutoffRamp (a : ℝ) : Continuous (smoothCutoffRamp a) := by
  unfold smoothCutoffRamp
  fun_prop

theorem smoothCutoffRamp_bounds (a t : ℝ) :
    0 ≤ smoothCutoffRamp a t ∧ smoothCutoffRamp a t ≤ 1 := by
  unfold smoothCutoffRamp
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem smoothCutoffRamp_eq_zero_of_le {a t : ℝ} (ha : 0 < a) (ht : t ≤ -a) :
    smoothCutoffRamp a t = 0 := by
  unfold smoothCutoffRamp
  have hdiv : 2 * (t + a) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  exact max_eq_left (le_trans (min_le_right _ _) hdiv)

theorem smoothCutoffRamp_eq_one_of_ge {a t : ℝ} (ha : 0 < a) (ht : -a / 2 ≤ t) :
    smoothCutoffRamp a t = 1 := by
  unfold smoothCutoffRamp
  have hdiv : 1 ≤ 2 * (t + a) / a := by
    rw [le_div_iff₀ ha]
    linarith
  rw [min_eq_left hdiv, max_eq_right zero_le_one]

/-- Everywhere-`C¹` cutoff spline `ψ_a(t) = ∫₀^t ρ_a(τ) dτ` whose derivative is `smoothCutoffRamp a`. -/
noncomputable def smoothCutoffSpline (a t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, smoothCutoffRamp a τ

theorem hasDerivAt_smoothCutoffSpline (a t : ℝ) :
    HasDerivAt (smoothCutoffSpline a) (smoothCutoffRamp a t) t := by
  unfold smoothCutoffSpline
  have hc := continuous_smoothCutoffRamp a
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

theorem continuous_smoothCutoffSpline (a : ℝ) : Continuous (smoothCutoffSpline a) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_smoothCutoffSpline a t).continuousAt

theorem smoothCutoffSpline_zero (a : ℝ) : smoothCutoffSpline a 0 = 0 := by
  unfold smoothCutoffSpline
  exact intervalIntegral.integral_same

theorem monotone_smoothCutoffSpline (a : ℝ) : Monotone (smoothCutoffSpline a) := by
  refine monotone_of_deriv_nonneg (fun t => (hasDerivAt_smoothCutoffSpline a t).differentiableAt) ?_
  intro t
  rw [(hasDerivAt_smoothCutoffSpline a t).deriv]
  exact (smoothCutoffRamp_bounds a t).1

theorem smoothCutoffSpline_nonpos_of_nonpos (a : ℝ) {t : ℝ} (ht : t ≤ 0) :
    smoothCutoffSpline a t ≤ 0 := by
  calc smoothCutoffSpline a t
      ≤ smoothCutoffSpline a 0 := monotone_smoothCutoffSpline a ht
    _ = 0 := smoothCutoffSpline_zero a

theorem smoothCutoffSpline_eq_id_on_upper {a t : ℝ} (ha : 0 < a) (ht1 : -a / 2 ≤ t) (ht2 : t ≤ 0) :
    smoothCutoffSpline a t = t := by
  let D : ℝ → ℝ := fun s => smoothCutoffSpline a s - s
  have hD_deriv : ∀ s ∈ Set.Icc (-a / 2) 0, HasDerivAt D 0 s := by
    intro s hs
    have hd := (hasDerivAt_smoothCutoffSpline a s).sub (hasDerivAt_id s)
    rw [smoothCutoffRamp_eq_one_of_ge ha hs.1, sub_self] at hd
    exact hd
  have hcont : ContinuousOn D (Set.Icc (-a / 2) 0) :=
    fun s hs => (hD_deriv s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ D (interior (Set.Icc (-a / 2) 0)) :=
    fun s hs => (hD_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn D (Set.Icc (-a / 2) 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont hdiff fun s hs => ?_
    rw [(hD_deriv s (interior_subset hs)).deriv]
  have hanti : AntitoneOn D (Set.Icc (-a / 2) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont hdiff fun s hs => ?_
    rw [(hD_deriv s (interior_subset hs)).deriv]
  have ht_mem : t ∈ Set.Icc (-a / 2) 0 := ⟨ht1, ht2⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-a / 2) 0 := ⟨by linarith, le_rfl⟩
  have h1 : D t ≤ D 0 := hmono ht_mem h0_mem ht2
  have h2 : D 0 ≤ D t := hanti ht_mem h0_mem ht2
  have hD0 : D 0 = 0 := by dsimp [D]; rw [smoothCutoffSpline_zero, sub_zero]
  have hDt : D t = 0 := by linarith
  dsimp [D] at hDt
  linarith

theorem smoothCutoffSpline_le_max {a t : ℝ} (ha : 0 < a) (ht : t ≤ 0) :
    smoothCutoffSpline a t ≤ max t (-a / 2) := by
  rcases le_or_gt (-a / 2) t with hge | hlt
  · rw [smoothCutoffSpline_eq_id_on_upper ha hge ht]
    exact le_max_left _ _
  · calc smoothCutoffSpline a t
        ≤ smoothCutoffSpline a (-a / 2) := monotone_smoothCutoffSpline a hlt.le
      _ = -a / 2 := smoothCutoffSpline_eq_id_on_upper ha le_rfl (by linarith)
      _ ≤ max t (-a / 2) := le_max_right _ _

theorem max_le_smoothCutoffSpline {a t : ℝ} (ha : 0 < a) (ht : t ≤ 0) :
    max t (-a) ≤ smoothCutoffSpline a t := by
  let D : ℝ → ℝ := fun s => smoothCutoffSpline a s - s
  have hD_deriv : ∀ s : ℝ, HasDerivAt D (smoothCutoffRamp a s - 1) s :=
    fun s => (hasDerivAt_smoothCutoffSpline a s).sub (hasDerivAt_id s)
  have hanti : Antitone D := by
    refine antitone_of_deriv_nonpos (fun s => (hD_deriv s).differentiableAt) fun s => ?_
    rw [(hD_deriv s).deriv]
    linarith [(smoothCutoffRamp_bounds a s).2]
  have h_id_le : ∀ s ≤ 0, s ≤ smoothCutoffSpline a s := by
    intro s hs
    have hle := hanti hs
    have hD0 : D 0 = 0 := by dsimp [D]; rw [smoothCutoffSpline_zero, sub_zero]
    rw [hD0] at hle
    dsimp [D] at hle
    linarith
  refine max_le (h_id_le t ht) ?_
  rcases le_or_gt (-a) t with hge | hlt
  · exact le_trans hge (h_id_le t ht)
  · have hconst_anti : AntitoneOn (smoothCutoffSpline a) (Set.Icc t (-a)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t (-a))
        (continuous_smoothCutoffSpline a).continuousOn
        (fun s _ => (hasDerivAt_smoothCutoffSpline a s).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hs_le : s ≤ -a := (interior_subset hs).2
      rw [(hasDerivAt_smoothCutoffSpline a s).deriv, smoothCutoffRamp_eq_zero_of_le ha hs_le]
    have h1 : smoothCutoffSpline a (-a) ≤ smoothCutoffSpline a t :=
      hconst_anti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    exact le_trans (h_id_le (-a) (by linarith)) h1

/-! ## Section 2: Clamped Picard–Lindelöf existence for finite-cutoff Galerkin truncations -/

/-- Clamping time `t ∈ ℝ` into the compact interval `[-T₀, 0]`. -/
def timeClamp (T₀ t : ℝ) : ℝ :=
  max (-T₀) (min 0 t)

theorem continuous_timeClamp (T₀ : ℝ) : Continuous (timeClamp T₀) := by
  unfold timeClamp
  fun_prop

theorem timeClamp_mem_Icc {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (t : ℝ) :
    timeClamp T₀ t ∈ Set.Icc (-T₀) 0 := by
  unfold timeClamp
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem timeClamp_eq_of_mem {T₀ t : ℝ} (ht : t ∈ Set.Icc (-T₀) 0) :
    timeClamp T₀ t = t := by
  unfold timeClamp
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Zero-extended sequence `ℕ → ℝ` associated with `u : Fin (K + 1) → ℝ`. -/
def finVecToSeq {K : ℕ} (u : Fin (K + 1) → ℝ) (j : ℕ) : ℝ :=
  if hj : j < K + 1 then u ⟨j, hj⟩ else 0

theorem abs_finVecToSeq_sub_le {K : ℕ} (u v : Fin (K + 1) → ℝ) (j : ℕ) :
    |finVecToSeq u j - finVecToSeq v j| ≤ ‖u - v‖ := by
  unfold finVecToSeq
  split_ifs with hj
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) ⟨j, hj⟩
  · simp

/-- **Clamped Picard–Lindelöf + Backward Nagumo Existence for Finite-Cutoff Galerkin Systems**:
given barriers `(η, ζ)` satisfying the weak backward boundary inequalities on `[-T₀, 0]`, there
exists a `C¹` trajectory `x : ℝ → ℕ → ℝ` solving the unclamped `K`-cutoff Galerkin ODE
`x_k'(t) = obukhovRescaledRHS S ν α K (ρ t) (x t) 0 k` on `[-T₀, 0]` with `x_k(0) = x_term k`,
`x_k(t) = 0` for `k > K`, and `η_k(t) ≤ x_k(t) ≤ ζ_k(t)` for all `t ∈ [-T₀, 0]` and `k ≤ K`. -/
theorem galerkin_rescaled_obukhov_trapped_solution_of_barriers
    (S : ScaleSequence) (ν α : ℝ) {T₀ : ℝ} (hT₀ : 0 < T₀) (K : ℕ)
    (ρ η ζ η' ζ' : ℝ → ℕ → ℝ) (x_term : ℕ → ℝ)
    (hρ_cont : ∀ k ≤ K, Continuous (fun t => ρ t k))
    (hρ_bdd : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k ≤ K, 0 ≤ ρ t k ∧ ρ t k ≤ 1)
    (hη_deriv : ∀ t : ℝ, ∀ k ≤ K, HasDerivAt (fun s => η s k) (η' t k) t)
    (hζ_deriv : ∀ t : ℝ, ∀ k ≤ K, HasDerivAt (fun s => ζ s k) (ζ' t k) t)
    (hbox : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k ≤ K, 0 ≤ η t k ∧ η t k ≤ ζ t k)
    (hterm : ∀ k ≤ K, η 0 k ≤ x_term k ∧ x_term k ≤ ζ 0 k)
    (hupper_bdy : ∀ t ∈ Set.Icc (-T₀) 0, ∀ y : ℕ → ℝ,
      (∀ j ≤ K, η t j ≤ y j ∧ y j ≤ ζ t j) →
      ∀ k ≤ K, y k = ζ t k →
        ζ' t k ≤ obukhovRescaledRHS S ν α K (ρ t) y (fun _ => 0) k)
    (hlower_bdy : ∀ t ∈ Set.Icc (-T₀) 0, ∀ y : ℕ → ℝ,
      (∀ j ≤ K, η t j ≤ y j ∧ y j ≤ ζ t j) →
      ∀ k ≤ K, y k = η t k →
        obukhovRescaledRHS S ν α K (ρ t) y (fun _ => 0) k ≤ η' t k) :
    ∃ x : ℝ → ℕ → ℝ,
      (∀ k ≤ K, x 0 k = x_term k) ∧
      (∀ t : ℝ, ∀ k : ℕ, K < k → x t k = 0) ∧
      (∀ t ∈ Set.Icc (-T₀) 0, ∀ k ≤ K, η t k ≤ x t k ∧ x t k ≤ ζ t k) ∧
      (∀ t ∈ Set.Icc (-T₀) 0, ∀ k ∈ Finset.range (K + 1),
        HasDerivAt (fun s => x s k)
          (obukhovRescaledRHS S ν α K (ρ t) (x t) (fun _ => 0) k) t) := by
  -- Uniform bound R_max on ζ t k across t ∈ [-T₀, 0] and k ≤ K via compactness of [-T₀, 0]
  have hζ_cont : ∀ k ≤ K, Continuous (fun t => ζ t k) := fun k hk =>
    continuous_iff_continuousAt.mpr fun t => (hζ_deriv t k hk).continuousAt
  have hη_cont : ∀ k ≤ K, Continuous (fun t => η t k) := fun k hk =>
    continuous_iff_continuousAt.mpr fun t => (hη_deriv t k hk).continuousAt
  have hζ_bdd_each : ∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧
      ∀ t ∈ Set.Icc (-T₀) 0, (if k ≤ K then ζ t k else 0) ≤ M_k := by
    intro k
    by_cases hk : k ≤ K
    · obtain ⟨M_k, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn (hζ_cont k hk).continuousOn
      refine ⟨max M_k 0, le_max_right _ _, fun t ht => ?_⟩
      simp only [hk, ↓reduceIte]
      have h1 : ζ t k ≤ ‖ζ t k‖ := le_abs_self _
      exact le_trans (le_trans h1 (hMk t ht)) (le_max_left _ _)
    · refine ⟨0, le_rfl, fun t _ => by simp [hk]⟩
  choose M_seq hM_seq using hζ_bdd_each
  let R_max : ℝ := ∑ k ∈ Finset.range (K + 1), M_seq k
  have hR_nonneg : 0 ≤ R_max := Finset.sum_nonneg fun k _ => (hM_seq k).1
  have hζ_le_R : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k ≤ K, ζ t k ≤ R_max := by
    intro t ht k hk
    have h1 := (hM_seq k).2 t ht
    simp only [hk, ↓reduceIte] at h1
    have h2 : M_seq k ≤ R_max := Finset.single_le_sum (fun j _ => (hM_seq j).1)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact le_trans h1 h2
  -- Define the time-clamped and box-clamped vector field G on E := Fin (K + 1) → ℝ
  let cSeq : ℝ → (Fin (K + 1) → ℝ) → ℕ → ℝ := fun t u j =>
    if j ≤ K then clampToBox (η (timeClamp T₀ t)) (ζ (timeClamp T₀ t)) (finVecToSeq u) j else 0
  have hcSeq_bdd : ∀ (t : ℝ) (u : Fin (K + 1) → ℝ) (j : ℕ),
      0 ≤ cSeq t u j ∧ cSeq t u j ≤ R_max := by
    intro t u j
    dsimp [cSeq]
    split_ifs with hj
    · have htc := timeClamp_mem_Icc hT₀.le t
      have hb := hbox (timeClamp T₀ t) htc j hj
      have hcm := clampToBox_mem hb.2 (x := finVecToSeq u)
      exact ⟨le_trans hb.1 hcm.1, le_trans hcm.2 (hζ_le_R (timeClamp T₀ t) htc j hj)⟩
    · exact ⟨le_rfl, hR_nonneg⟩
  have hcSeq_abs : ∀ (t : ℝ) (u : Fin (K + 1) → ℝ) (j : ℕ), |cSeq t u j| ≤ R_max := by
    intro t u j
    rw [abs_of_nonneg (hcSeq_bdd t u j).1]
    exact (hcSeq_bdd t u j).2
  have hcSeq_lip : ∀ (t : ℝ) (u v : Fin (K + 1) → ℝ) (j : ℕ),
      |cSeq t u j - cSeq t v j| ≤ ‖u - v‖ := by
    intro t u v j
    dsimp [cSeq]
    split_ifs with hj
    · exact le_trans (abs_clampToBox_sub_le _ _ _ _ j) (abs_finVecToSeq_sub_le u v j)
    · simp
  have hcSeq_cont : ∀ (u : Fin (K + 1) → ℝ) (j : ℕ), Continuous (fun t => cSeq t u j) := by
    intro u j
    dsimp [cSeq]
    by_cases hj : j ≤ K
    · simp only [hj, ↓reduceIte]
      unfold clampToBox
      exact ((hζ_cont j hj).comp (continuous_timeClamp T₀)).min
        (((hη_cont j hj).comp (continuous_timeClamp T₀)).max continuous_const)
    · simp only [hj, ↓reduceIte]; exact continuous_const
  let G : ℝ → (Fin (K + 1) → ℝ) → (Fin (K + 1) → ℝ) := fun t u i =>
    obukhovRescaledRHS S ν α K (ρ (timeClamp T₀ t)) (cSeq t u) (fun _ => 0) i.1
  let N_max : ℝ := S.N (K + 1)
  have hN_le : ∀ i : Fin (K + 1), (S.N i.1) ^ 2 ≤ N_max ^ 2 := by
    intro i
    have hlt : i.1 < K + 1 := i.2
    exact pow_le_pow_left₀ (S.pos i.1).le (S.strictMono hlt).le 2
  let Δ_max : ℝ := ∑ j ∈ Finset.range (K + 1), obukhovDelta S α j
  have hΔ_nonneg : 0 ≤ Δ_max := Finset.sum_nonneg fun j _ => (obukhovDelta_pos S α j).le
  have hΔ_le : ∀ i : Fin (K + 1), obukhovDelta S α i.1 ≤ Δ_max := fun i =>
    Finset.single_le_sum (fun j _ => (obukhovDelta_pos S α j).le) (Finset.mem_range.mpr i.2)
  let L_val : ℝ := |ν| * N_max ^ 2 * R_max + R_max ^ 2 + Δ_max * R_max ^ 2
  have hL_nonneg : 0 ≤ L_val := by positivity
  let Lip_val : ℝ := |ν| * N_max ^ 2 + 2 * R_max + 2 * Δ_max * R_max
  have hLip_nonneg : 0 ≤ Lip_val := by positivity
  let L_nn : ℝ≥0 := ⟨L_val, hL_nonneg⟩
  let Lip_nn : ℝ≥0 := ⟨Lip_val, hLip_nonneg⟩
  let a_nn : ℝ≥0 := L_nn * ⟨T₀ + 2, by positivity⟩
  let tmin : ℝ := -T₀ - 1
  let tmax : ℝ := 1
  have ht0_mem : (0 : ℝ) ∈ Set.Icc tmin tmax := ⟨by dsimp [tmin]; linarith, by dsimp [tmax]; norm_num⟩
  let t₀ : Set.Icc tmin tmax := ⟨0, ht0_mem⟩
  let u₀ : Fin (K + 1) → ℝ := fun i => x_term i.1
  have hPL : IsPicardLindelof G t₀ u₀ a_nn 0 L_nn Lip_nn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Lipschitz in u
      intro t _
      refine (LipschitzWith.of_dist_le_mul fun u v => ?_).lipschitzOnWith
      rw [dist_eq_norm, dist_eq_norm]
      refine pi_norm_le_iff_of_nonneg (mul_nonneg hLip_nonneg (norm_nonneg _)) |>.mpr fun i => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      dsimp [G, obukhovRescaledRHS]
      have htc := timeClamp_mem_Icc hT₀.le t
      have hi_le : i.1 ≤ K := Nat.lt_succ_iff.mp i.2
      have hρi := hρ_bdd (timeClamp T₀ t) htc i.1 hi_le
      have hρ_abs : |ρ (timeClamp T₀ t) i.1| ≤ 1 := by
        rw [abs_of_nonneg hρi.1]; exact hρi.2
      have h1 :
          |(-ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * cSeq t u i.1) -
            (-ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * cSeq t v i.1)| ≤
          (|ν| * N_max ^ 2) * ‖u - v‖ := by
        have hrew :
            (-ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * cSeq t u i.1) -
              (-ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * cSeq t v i.1) =
            -(ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * (cSeq t u i.1 - cSeq t v i.1)) := by ring
        rw [hrew, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (S.N i.1))]
        have hcoef : |ν| * |ρ (timeClamp T₀ t) i.1| * (S.N i.1) ^ 2 ≤ |ν| * N_max ^ 2 := by
          calc |ν| * |ρ (timeClamp T₀ t) i.1| * (S.N i.1) ^ 2
              ≤ |ν| * 1 * (S.N i.1) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hρ_abs (abs_nonneg _)) (sq_nonneg _)
            _ = |ν| * (S.N i.1) ^ 2 := by ring
            _ ≤ |ν| * N_max ^ 2 := mul_le_mul_of_nonneg_left (hN_le i) (abs_nonneg _)
        exact mul_le_mul hcoef (hcSeq_lip t u v i.1) (abs_nonneg _) (by positivity)
      have h2 :
          |(if i.1 = 0 then 0 else cSeq t u (i.1 - 1) * cSeq t u i.1) -
            (if i.1 = 0 then 0 else cSeq t v (i.1 - 1) * cSeq t v i.1)| ≤
          (2 * R_max) * ‖u - v‖ := by
        split_ifs with hi0
        · simp; positivity
        · have hrew :
              cSeq t u (i.1 - 1) * cSeq t u i.1 - cSeq t v (i.1 - 1) * cSeq t v i.1 =
              (cSeq t u (i.1 - 1) - cSeq t v (i.1 - 1)) * cSeq t u i.1 +
                cSeq t v (i.1 - 1) * (cSeq t u i.1 - cSeq t v i.1) := by ring
          rw [hrew]
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_mul]
          have ha := mul_le_mul (hcSeq_lip t u v (i.1 - 1)) (hcSeq_abs t u i.1)
            (abs_nonneg _) (norm_nonneg _)
          have hb := mul_le_mul (hcSeq_abs t v (i.1 - 1)) (hcSeq_lip t u v i.1)
            (abs_nonneg _) hR_nonneg
          linarith
      have h3 :
          |(if i.1 < K then obukhovDelta S α i.1 * (cSeq t u (i.1 + 1)) ^ 2 else 0) -
            (if i.1 < K then obukhovDelta S α i.1 * (cSeq t v (i.1 + 1)) ^ 2 else 0)| ≤
          (2 * Δ_max * R_max) * ‖u - v‖ := by
        split_ifs with hiK
        · have hrew :
              obukhovDelta S α i.1 * (cSeq t u (i.1 + 1)) ^ 2 -
                obukhovDelta S α i.1 * (cSeq t v (i.1 + 1)) ^ 2 =
              obukhovDelta S α i.1 * (cSeq t u (i.1 + 1) + cSeq t v (i.1 + 1)) *
                (cSeq t u (i.1 + 1) - cSeq t v (i.1 + 1)) := by ring
          rw [hrew, abs_mul, abs_mul, abs_of_pos (obukhovDelta_pos S α i.1)]
          have hsum_le : |cSeq t u (i.1 + 1) + cSeq t v (i.1 + 1)| ≤ 2 * R_max := by
            refine le_trans (abs_add_le _ _) ?_
            linarith [hcSeq_abs t u (i.1 + 1), hcSeq_abs t v (i.1 + 1)]
          have hcoef : obukhovDelta S α i.1 * |cSeq t u (i.1 + 1) + cSeq t v (i.1 + 1)| ≤
              2 * Δ_max * R_max := by
            calc obukhovDelta S α i.1 * |cSeq t u (i.1 + 1) + cSeq t v (i.1 + 1)|
                ≤ Δ_max * (2 * R_max) :=
                  mul_le_mul (hΔ_le i) hsum_le (abs_nonneg _) hΔ_nonneg
              _ = 2 * Δ_max * R_max := by ring
          exact mul_le_mul hcoef (hcSeq_lip t u v (i.1 + 1)) (abs_nonneg _) (by positivity)
        · simp; positivity
      have htotal :
          |(-ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * cSeq t u i.1 +
              (if i.1 = 0 then 0 else cSeq t u (i.1 - 1) * cSeq t u i.1) -
              (if i.1 < K then obukhovDelta S α i.1 * (cSeq t u (i.1 + 1)) ^ 2 else 0) + 0) -
            (-ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * cSeq t v i.1 +
              (if i.1 = 0 then 0 else cSeq t v (i.1 - 1) * cSeq t v i.1) -
              (if i.1 < K then obukhovDelta S α i.1 * (cSeq t v (i.1 + 1)) ^ 2 else 0) + 0)| ≤
          (|ν| * N_max ^ 2) * ‖u - v‖ + (2 * R_max) * ‖u - v‖ + (2 * Δ_max * R_max) * ‖u - v‖ := by
        set A1 := -ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * cSeq t u i.1
        set A2 := if i.1 = 0 then 0 else cSeq t u (i.1 - 1) * cSeq t u i.1
        set A3 := if i.1 < K then obukhovDelta S α i.1 * (cSeq t u (i.1 + 1)) ^ 2 else 0
        set B1 := -ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * cSeq t v i.1
        set B2 := if i.1 = 0 then 0 else cSeq t v (i.1 - 1) * cSeq t v i.1
        set B3 := if i.1 < K then obukhovDelta S α i.1 * (cSeq t v (i.1 + 1)) ^ 2 else 0
        have hrew : (A1 + A2 - A3 + 0) - (B1 + B2 - B3 + 0) =
            (A1 - B1) + (A2 - B2) - (A3 - B3) := by ring
        rw [hrew]
        have hab12 := abs_add_le (A1 - B1) (A2 - B2)
        have hab123 := abs_sub (A1 - B1 + (A2 - B2)) (A3 - B3)
        linarith
      calc |(-ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * cSeq t u i.1 +
              (if i.1 = 0 then 0 else cSeq t u (i.1 - 1) * cSeq t u i.1) -
              (if i.1 < K then obukhovDelta S α i.1 * (cSeq t u (i.1 + 1)) ^ 2 else 0) + 0) -
            (-ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * cSeq t v i.1 +
              (if i.1 = 0 then 0 else cSeq t v (i.1 - 1) * cSeq t v i.1) -
              (if i.1 < K then obukhovDelta S α i.1 * (cSeq t v (i.1 + 1)) ^ 2 else 0) + 0)|
          ≤ (|ν| * N_max ^ 2) * ‖u - v‖ + (2 * R_max) * ‖u - v‖ +
              (2 * Δ_max * R_max) * ‖u - v‖ := htotal
        _ = (Lip_nn : ℝ) * ‖u - v‖ := by
              change _ = Lip_val * ‖u - v‖
              dsimp [Lip_val]; ring
    · -- Continuous in t
      intro u _
      refine (continuous_pi fun i => ?_).continuousOn
      dsimp [G, obukhovRescaledRHS]
      have hi_le : i.1 ≤ K := Nat.lt_succ_iff.mp i.2
      have hc1 : Continuous (fun t =>
          -ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * cSeq t u i.1) := by
        have hρc : Continuous (fun t => ρ (timeClamp T₀ t) i.1) :=
          (hρ_cont i.1 hi_le).comp (continuous_timeClamp T₀)
        have hcc := hcSeq_cont u i.1
        exact (((continuous_const.mul hρc).mul continuous_const).mul hcc)
      have hc2 : Continuous (fun t =>
          if i.1 = 0 then (0 : ℝ) else cSeq t u (i.1 - 1) * cSeq t u i.1) := by
        by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceIte]; exact continuous_const
        · simp only [hi0, ↓reduceIte]; exact (hcSeq_cont u (i.1 - 1)).mul (hcSeq_cont u i.1)
      have hc3 : Continuous (fun t =>
          if i.1 < K then obukhovDelta S α i.1 * (cSeq t u (i.1 + 1)) ^ 2 else 0) := by
        by_cases hiK : i.1 < K
        · simp only [hiK, ↓reduceIte]
          exact continuous_const.mul ((hcSeq_cont u (i.1 + 1)).pow 2)
        · simp only [hiK, ↓reduceIte]; exact continuous_const
      exact ((hc1.add hc2).sub hc3).add continuous_const
    · -- Bounded by L_nn
      intro t _ u _
      refine pi_norm_le_iff_of_nonneg hL_nonneg |>.mpr fun i => ?_
      rw [Real.norm_eq_abs]
      dsimp [G, obukhovRescaledRHS]
      have htc := timeClamp_mem_Icc hT₀.le t
      have hi_le : i.1 ≤ K := Nat.lt_succ_iff.mp i.2
      have hρi := hρ_bdd (timeClamp T₀ t) htc i.1 hi_le
      have hρ_abs : |ρ (timeClamp T₀ t) i.1| ≤ 1 := by
        rw [abs_of_nonneg hρi.1]; exact hρi.2
      have h1 : |-ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * cSeq t u i.1| ≤
          |ν| * N_max ^ 2 * R_max := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (S.N i.1))]
        have hcoef : |ν| * |ρ (timeClamp T₀ t) i.1| * (S.N i.1) ^ 2 ≤ |ν| * N_max ^ 2 := by
          calc |ν| * |ρ (timeClamp T₀ t) i.1| * (S.N i.1) ^ 2
              ≤ |ν| * 1 * (S.N i.1) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hρ_abs (abs_nonneg _)) (sq_nonneg _)
            _ = |ν| * (S.N i.1) ^ 2 := by ring
            _ ≤ |ν| * N_max ^ 2 := mul_le_mul_of_nonneg_left (hN_le i) (abs_nonneg _)
        exact mul_le_mul hcoef (hcSeq_abs t u i.1) (abs_nonneg _) (by positivity)
      have h2 : |(if i.1 = 0 then 0 else cSeq t u (i.1 - 1) * cSeq t u i.1)| ≤ R_max ^ 2 := by
        split_ifs with hi0
        · simp; positivity
        · rw [abs_mul, sq]
          exact mul_le_mul (hcSeq_abs t u (i.1 - 1)) (hcSeq_abs t u i.1) (abs_nonneg _) hR_nonneg
      have h3 : |(if i.1 < K then obukhovDelta S α i.1 * (cSeq t u (i.1 + 1)) ^ 2 else 0)| ≤
          Δ_max * R_max ^ 2 := by
        split_ifs with hiK
        · rw [abs_mul, abs_of_pos (obukhovDelta_pos S α i.1), abs_pow]
          exact mul_le_mul (hΔ_le i) (pow_le_pow_left₀ (abs_nonneg _) (hcSeq_abs t u (i.1 + 1)) 2)
            (pow_nonneg (abs_nonneg _) 2) hΔ_nonneg
        · simp; positivity
      set A1 := -ν * ρ (timeClamp T₀ t) i.1 * (S.N i.1) ^ 2 * cSeq t u i.1
      set A2 := if i.1 = 0 then 0 else cSeq t u (i.1 - 1) * cSeq t u i.1
      set A3 := if i.1 < K then obukhovDelta S α i.1 * (cSeq t u (i.1 + 1)) ^ 2 else 0
      rw [add_zero]
      have hab1 := abs_sub (A1 + A2) A3
      have hab2 := abs_add_le A1 A2
      change |A1 + A2 - A3| ≤ L_val
      dsimp [L_val]; linarith
    · -- Interval validity L_nn * max (tmax - t₀) (t₀ - tmin) ≤ a_nn - 0
      dsimp [a_nn, L_nn, tmax, tmin, t₀]
      rw [sub_zero, sub_zero, max_eq_right (by linarith)]
      change L_val * (0 - (-T₀ - 1)) ≤ L_val * (T₀ + 2)
      exact mul_le_mul_of_nonneg_left (by linarith) hL_nonneg
  obtain ⟨u, hu0, hu_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let x : ℝ → ℕ → ℝ := fun t k => finVecToSeq (u t) k
  have hx0 : ∀ k ≤ K, x 0 k = x_term k := by
    intro k hk
    have hk' : k < K + 1 := Nat.lt_succ_of_le hk
    dsimp [x, finVecToSeq]
    simp only [hk', ↓reduceDIte]
    exact congr_fun hu0 ⟨k, hk'⟩
  have hx_gt : ∀ t : ℝ, ∀ k : ℕ, K < k → x t k = 0 := by
    intro t k hk
    have hnot : ¬ k < K + 1 := by omega
    dsimp [x, finVecToSeq]
    simp [hnot]
  -- Two-sided HasDerivAt on [-T₀, 0] for the clamped system F_clamp
  let F_clamp : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun t z k =>
    obukhovRescaledRHS S ν α K (ρ t)
      (fun j => if j ≤ K then clampToBox (η t) (ζ t) z j else 0) (fun _ => 0) k
  have hx_clamp_deriv : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun s => x s k) (F_clamp t (x t) k) t := by
    intro t ht k hk
    have hk_lt : k < K + 1 := Finset.mem_range.mp hk
    have ht_big : t ∈ Set.Icc tmin tmax := ⟨by dsimp [tmin]; linarith [ht.1], by dsimp [tmax]; linarith [ht.2]⟩
    have hnhds : Set.Icc tmin tmax ∈ 𝓝 t :=
      Icc_mem_nhds (by dsimp [tmin]; linarith [ht.1]) (by dsimp [tmax]; linarith [ht.2])
    have hu_hd : HasDerivAt u (G t (u t)) t := (hu_deriv t ht_big).hasDerivAt hnhds
    have hcoord : HasDerivAt (fun s => u s ⟨k, hk_lt⟩) (G t (u t) ⟨k, hk_lt⟩) t :=
      (hasDerivAt_pi.mp hu_hd) ⟨k, hk_lt⟩
    have hfn_eq : (fun s => x s k) = (fun s => u s ⟨k, hk_lt⟩) := by
      funext s; dsimp [x, finVecToSeq]; simp [hk_lt]
    rw [hfn_eq]
    have hval_eq : F_clamp t (x t) k = G t (u t) ⟨k, hk_lt⟩ := by
      dsimp [F_clamp, G, cSeq, x]
      rw [timeClamp_eq_of_mem ht]
    rw [hval_eq]
    exact hcoord
  -- Apply backward Nagumo trapping invariance to F_clamp on [-T₀, 0] (with L = 0!)
  have hF_clamp_eq_on_box : ∀ t ∈ Set.Icc (-T₀) 0, ∀ y : ℕ → ℝ,
      (∀ j ≤ K, η t j ≤ y j ∧ y j ≤ ζ t j) →
      ∀ k ≤ K, F_clamp t y k = obukhovRescaledRHS S ν α K (ρ t) y (fun _ => 0) k := by
    intro t _ y hy k hk
    dsimp [F_clamp]
    unfold obukhovRescaledRHS
    have hc : ∀ j ≤ K, (if j ≤ K then clampToBox (η t) (ζ t) y j else 0) = y j := by
      intro j hj
      simp only [hj, ↓reduceIte]
      exact clampToBox_eq_of_mem (hy j hj).1 (hy j hj).2
    dsimp only
    rw [hc k hk]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · by_cases hkK : 0 < K
      · simp only [hkK, ↓reduceIte]
        rw [hc (0 + 1) hkK]
      · simp only [hkK, ↓reduceIte]
    · have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
      have hkm : k - 1 ≤ K := by omega
      by_cases hkK : k < K
      · simp only [hk0, hkK, ↓reduceIte]
        rw [hc (k - 1) hkm, hc (k + 1) hkK]
      · simp only [hk0, hkK, ↓reduceIte]
        rw [hc (k - 1) hkm]
  have htrapped : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k ≤ K, η t k ≤ x t k ∧ x t k ≤ ζ t k := by
    refine backward_trapping_rectangle_invariance hT₀.le (L := 0) le_rfl K F_clamp η ζ η' ζ' x
      (fun t ht k hk => (hbox t ht k hk).2)
      (fun k hk => by rw [hx0 k hk]; exact hterm k hk)
      hx_clamp_deriv
      (fun t _ k hk => hη_deriv t k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (fun t _ k hk => hζ_deriv t k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (fun t ht y hy k hk hyk => ?_)
      (fun t ht y hy k hk hyk => ?_)
      (fun t ht => ?_)
    · rw [hF_clamp_eq_on_box t ht y hy k hk]
      exact hupper_bdy t ht y hy k hk hyk
    · rw [hF_clamp_eq_on_box t ht y hy k hk]
      exact hlower_bdy t ht y hy k hk hyk
    · have hzero : ∑ k ∈ Finset.range (K + 1),
          (F_clamp t (x t) k - F_clamp t (clampToBox (η t) (ζ t) (x t)) k) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hceq : (fun j => if j ≤ K then clampToBox (η t) (ζ t) (x t) j else 0) =
            (fun j => if j ≤ K then
              clampToBox (η t) (ζ t) (clampToBox (η t) (ζ t) (x t)) j else 0) := by
          funext j
          split_ifs with hj
          · exact (clampToBox_idem (η t) (ζ t) (x t) j (hbox t ht j hj).2).symm
          · rfl
        dsimp [F_clamp]
        rw [← hceq, sub_self, zero_pow (by decide)]
      rw [hzero]; positivity
  refine ⟨x, hx0, hx_gt, htrapped, fun t ht k hk => ?_⟩
  have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hd := hx_clamp_deriv t ht k hk
  rwa [hF_clamp_eq_on_box t ht (x t) (htrapped t ht) k hkK] at hd

/-! ## Section 3: Countable-product Tychonoff–Arzelà–Ascoli `K → ∞` infinite-shell limit -/

/-- **Infinite-Shell (`K = ∞`) Rescaled Obukhov ODE Existence From Uniform Trapping Barriers**:
if a `K`-independent family of smooth barriers `(η_k, ζ_k)` satisfies the backward Nagumo boundary
conditions for every finite Galerkin cutoff `K ≥ K_min`, then a subsequential limit of the trapped
Galerkin solutions via `BoundedContinuousFunction.arzela_ascoli₂` and
`CompactSpace.tendsto_subseq` yields a genuine `C¹` infinite-shell trajectory `x : ℝ → ℕ → ℝ`
solving `x_k'(t) = obukhovInfiniteRescaledRHS S ν α (ρ t) (x t) 0 k` two-sidedly at every
`t ∈ [-T₀, 0]` and every `k ∈ ℕ`, trapped inside `η_k(t) ≤ x_k(t) ≤ ζ_k(t)`. -/
theorem infinite_shell_rescaled_obukhov_solution_of_barriers
    (S : ScaleSequence) (ν α : ℝ) {T₀ : ℝ} (hT₀ : 0 < T₀) (K_min : ℕ)
    (ρ η ζ η' ζ' : ℝ → ℕ → ℝ) (x_term : ℕ → ℝ)
    (hρ_cont : ∀ k : ℕ, Continuous (fun t => ρ t k))
    (hρ_bdd : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ, 0 ≤ ρ t k ∧ ρ t k ≤ 1)
    (hη_deriv : ∀ t : ℝ, ∀ k : ℕ, HasDerivAt (fun s => η s k) (η' t k) t)
    (hζ_deriv : ∀ t : ℝ, ∀ k : ℕ, HasDerivAt (fun s => ζ s k) (ζ' t k) t)
    (hbox : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ, 0 ≤ η t k ∧ η t k ≤ ζ t k)
    (hterm : ∀ k : ℕ, η 0 k ≤ x_term k ∧ x_term k ≤ ζ 0 k)
    (hupper_bdy : ∀ K ≥ K_min, ∀ t ∈ Set.Icc (-T₀) 0, ∀ y : ℕ → ℝ,
      (∀ j ≤ K, η t j ≤ y j ∧ y j ≤ ζ t j) →
      ∀ k ≤ K, y k = ζ t k →
        ζ' t k ≤ obukhovRescaledRHS S ν α K (ρ t) y (fun _ => 0) k)
    (hlower_bdy : ∀ K ≥ K_min, ∀ t ∈ Set.Icc (-T₀) 0, ∀ y : ℕ → ℝ,
      (∀ j ≤ K, η t j ≤ y j ∧ y j ≤ ζ t j) →
      ∀ k ≤ K, y k = η t k →
        obukhovRescaledRHS S ν α K (ρ t) y (fun _ => 0) k ≤ η' t k) :
    ∃ x : ℝ → ℕ → ℝ,
      (∀ k : ℕ, x 0 k = x_term k) ∧
      (∀ k : ℕ, Continuous (fun t => x t k)) ∧
      (∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ, η t k ≤ x t k ∧ x t k ≤ ζ t k) ∧
      (∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ,
        HasDerivAt (fun s => x s k)
          (obukhovInfiniteRescaledRHS S ν α (ρ t) (x t) (fun _ => 0) k) t) := by
  -- Step 1: For each n : ℕ, build the trapped Galerkin solution x_seq n at cutoff K_n := K_min + n
  let K_n : ℕ → ℕ := fun n => K_min + n
  have hgal : ∀ n : ℕ, ∃ x : ℝ → ℕ → ℝ,
      (∀ k ≤ K_n n, x 0 k = x_term k) ∧
      (∀ t : ℝ, ∀ k : ℕ, K_n n < k → x t k = 0) ∧
      (∀ t ∈ Set.Icc (-T₀) 0, ∀ k ≤ K_n n, η t k ≤ x t k ∧ x t k ≤ ζ t k) ∧
      (∀ t ∈ Set.Icc (-T₀) 0, ∀ k ∈ Finset.range (K_n n + 1),
        HasDerivAt (fun s => x s k)
          (obukhovRescaledRHS S ν α (K_n n) (ρ t) (x t) (fun _ => 0) k) t) := by
    intro n
    exact galerkin_rescaled_obukhov_trapped_solution_of_barriers S ν α hT₀ (K_n n)
      ρ η ζ η' ζ' x_term
      (fun k _ => hρ_cont k)
      (fun t ht k _ => hρ_bdd t ht k)
      (fun t k _ => hη_deriv t k)
      (fun t k _ => hζ_deriv t k)
      (fun t ht k _ => hbox t ht k)
      (fun k _ => hterm k)
      (hupper_bdy (K_n n) (Nat.le_add_right K_min n))
      (hlower_bdy (K_n n) (Nat.le_add_right K_min n))
  choose x_seq hx0 hx_gt hx_trap hx_deriv using hgal
  -- Step 2: Uniform coordinatewise range [0, R k] and Lipschitz constant Lip k on I := Icc (-T₀) 0
  let I := Set.Icc (-T₀) 0
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hζ_cont : ∀ k : ℕ, Continuous (fun t => ζ t k) := fun k =>
    continuous_iff_continuousAt.mpr fun t => (hζ_deriv t k).continuousAt
  have hR_exists : ∀ k : ℕ, ∃ R_k : ℝ, 0 ≤ R_k ∧ ∀ t ∈ I, ζ t k ≤ R_k := by
    intro k
    obtain ⟨M_k, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn (hζ_cont k).continuousOn
    refine ⟨max M_k 0, le_max_right _ _, fun t ht => ?_⟩
    exact le_trans (le_trans (le_abs_self _) (hMk t ht)) (le_max_left _ _)
  choose R hR_nonneg hR_bound using hR_exists
  have hx_seq_range : ∀ (n : ℕ) (t : ℝ), t ∈ I → ∀ k : ℕ, 0 ≤ x_seq n t k ∧ x_seq n t k ≤ R k := by
    intro n t ht k
    by_cases hk : k ≤ K_n n
    · have htr := hx_trap n t ht k hk
      exact ⟨le_trans (hbox t ht k).1 htr.1, le_trans htr.2 (hR_bound k t ht)⟩
    · rw [hx_gt n t k (Nat.lt_of_not_ge hk)]
      exact ⟨le_rfl, hR_nonneg k⟩
  let Lip : ℕ → ℝ := fun k =>
    |ν| * (S.N k) ^ 2 * R k + R (k - 1) * R k + obukhovDelta S α k * (R (k + 1)) ^ 2
  have hLip_nn : ∀ k : ℕ, 0 ≤ Lip k := fun k => by
    dsimp [Lip]
    have h1 := hR_nonneg k
    have h2 := hR_nonneg (k - 1)
    have h3 := hR_nonneg (k + 1)
    have h4 := (obukhovDelta_pos S α k).le
    positivity
  let LipNN : ℕ → ℝ≥0 := fun k => ⟨Lip k, hLip_nn k⟩
  have hx_seq_deriv_le : ∀ (n : ℕ) (t : ℝ), t ∈ I → ∀ k : ℕ,
      ∃ d : ℝ, HasDerivAt (fun s => x_seq n s k) d t ∧ |d| ≤ Lip k := by
    intro n t ht k
    by_cases hk : k ≤ K_n n
    · have hk_mem : k ∈ Finset.range (K_n n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      refine ⟨_, hx_deriv n t ht k hk_mem, ?_⟩
      unfold obukhovRescaledRHS
      rw [add_zero]
      have hρk := hρ_bdd t ht k
      have hρ_abs : |ρ t k| ≤ 1 := by rw [abs_of_nonneg hρk.1]; exact hρk.2
      have hxk : |x_seq n t k| ≤ R k := by
        rw [abs_of_nonneg (hx_seq_range n t ht k).1]; exact (hx_seq_range n t ht k).2
      have hxkm : |x_seq n t (k - 1)| ≤ R (k - 1) := by
        rw [abs_of_nonneg (hx_seq_range n t ht (k - 1)).1]; exact (hx_seq_range n t ht (k - 1)).2
      have hxkp : |x_seq n t (k + 1)| ≤ R (k + 1) := by
        rw [abs_of_nonneg (hx_seq_range n t ht (k + 1)).1]; exact (hx_seq_range n t ht (k + 1)).2
      have h1 : |-ν * ρ t k * (S.N k) ^ 2 * x_seq n t k| ≤ |ν| * (S.N k) ^ 2 * R k := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (S.N k))]
        have hc : |ν| * |ρ t k| * (S.N k) ^ 2 ≤ |ν| * (S.N k) ^ 2 := by
          calc |ν| * |ρ t k| * (S.N k) ^ 2
              ≤ |ν| * 1 * (S.N k) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hρ_abs (abs_nonneg _)) (sq_nonneg _)
            _ = |ν| * (S.N k) ^ 2 := by ring
        exact mul_le_mul hc hxk (abs_nonneg _) (by positivity)
      have h2 : |(if k = 0 then 0 else x_seq n t (k - 1) * x_seq n t k)| ≤ R (k - 1) * R k := by
        split_ifs
        · simp; exact mul_nonneg (hR_nonneg _) (hR_nonneg _)
        · rw [abs_mul]; exact mul_le_mul hxkm hxk (abs_nonneg _) (hR_nonneg _)
      have h3 : |(if k < K_n n then obukhovDelta S α k * (x_seq n t (k + 1)) ^ 2 else 0)| ≤
          obukhovDelta S α k * (R (k + 1)) ^ 2 := by
        split_ifs
        · rw [abs_mul, abs_of_pos (obukhovDelta_pos S α k), abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxkp 2)
            (obukhovDelta_pos S α k).le
        · simp; exact mul_nonneg (obukhovDelta_pos S α k).le (sq_nonneg _)
      set A1 := -ν * ρ t k * (S.N k) ^ 2 * x_seq n t k
      set A2 := if k = 0 then 0 else x_seq n t (k - 1) * x_seq n t k
      set A3 := if k < K_n n then obukhovDelta S α k * (x_seq n t (k + 1)) ^ 2 else 0
      have hab1 := abs_sub (A1 + A2) A3
      have hab2 := abs_add_le A1 A2
      dsimp [Lip]; linarith
    · have hgt : K_n n < k := Nat.lt_of_not_ge hk
      refine ⟨0, ?_, by simpa using hLip_nn k⟩
      have hfn : (fun s => x_seq n s k) = fun _ => 0 := by
        funext s; exact hx_gt n s k hgt
      rw [hfn]; exact hasDerivAt_const t 0
  -- Build bounded continuous functions f_{n, k} : I →ᵇ ℝ in the compact Arzelà–Ascoli set A k
  have hcont_eval : ∀ x : I, Continuous (fun f : I →ᵇ ℝ => f x) := fun x =>
    (LipschitzWith.mk_one fun _ _ => BoundedContinuousFunction.dist_coe_le_dist x).continuous
  let A : ℕ → Set (I →ᵇ ℝ) := fun k =>
    { f : I →ᵇ ℝ | (∀ x : I, f x ∈ Set.Icc 0 (R k)) ∧ LipschitzWith (LipNN k) f }
  have hA_compact : ∀ k : ℕ, IsCompact (A k) := by
    intro k
    refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc 0 (R k)) isCompact_Icc (A k) ?_ ?_ ?_
    · -- IsClosed (A k)
      have hcl1 : IsClosed { f : I →ᵇ ℝ | ∀ x : I, f x ∈ Set.Icc 0 (R k) } := by
        have heq : { f : I →ᵇ ℝ | ∀ x : I, f x ∈ Set.Icc 0 (R k) } =
            ⋂ x : I, (fun f : I →ᵇ ℝ => f x) ⁻¹' Set.Icc 0 (R k) := by
          ext f; simp
        rw [heq]
        exact isClosed_iInter fun x => isClosed_Icc.preimage (hcont_eval x)
      have hcl2 : IsClosed { f : I →ᵇ ℝ | LipschitzWith (LipNN k) f } := by
        have heq : { f : I →ᵇ ℝ | LipschitzWith (LipNN k) f } =
            ⋂ (x : I) (y : I),
              { f : I →ᵇ ℝ | dist (f x) (f y) ≤ (LipNN k : ℝ) * dist x y } := by
          ext f
          simp only [Set.mem_iInter]
          exact ⟨fun hf x y => hf.dist_le_mul x y, fun hf => LipschitzWith.of_dist_le_mul hf⟩
        rw [heq]
        refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
        exact isClosed_le ((hcont_eval x).dist (hcont_eval y)) continuous_const
      exact hcl1.inter hcl2
    · intro f x hf; exact hf.1 x
    · -- Equicontinuity from uniform Lipschitz constant LipNN k
      intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε / (Lip k + 1), div_pos hε (by linarith [hLip_nn k]), fun y hy ⟨f, hf⟩ => ?_⟩
      have hlip := hf.2.dist_le_mul x y
      rw [dist_comm y x] at hy
      have hlt : Lip k * dist x y < ε := by
        have h1 : Lip k * dist x y ≤ Lip k * (ε / (Lip k + 1)) :=
          mul_le_mul_of_nonneg_left hy.le (hLip_nn k)
        have h2 : Lip k * (ε / (Lip k + 1)) < (Lip k + 1) * (ε / (Lip k + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith [hLip_nn k]))
        have h3 : (Lip k + 1) * (ε / (Lip k + 1)) = ε :=
          mul_div_cancel₀ ε (by linarith [hLip_nn k])
        linarith
      exact lt_of_le_of_lt hlip hlt
  have hA_cs : ∀ k : ℕ, CompactSpace (A k) := fun k => isCompact_iff_compactSpace.mp (hA_compact k)
  -- Construct Φ : ℕ → ∀ k : ℕ, A k
  have hx_seq_lip : ∀ (n k : ℕ),
      LipschitzOnWith (LipNN k) (fun t => x_seq n t k) I := by
    intro n k
    refine (convex_Icc (-T₀) 0).lipschitzOnWith_of_nnnorm_deriv_le (𝕜 := ℝ)
      (fun t ht => by
        rcases hx_seq_deriv_le n t ht k with ⟨d, hd, _⟩
        exact hd.differentiableAt)
      (fun t ht => ?_)
    rcases hx_seq_deriv_le n t ht k with ⟨d, hd, hd_le⟩
    rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact hd_le
  let Φ : ℕ → ∀ k : ℕ, A k := fun n k =>
    ⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun t : I => x_seq n t.1 k,
        (hx_seq_lip n k).continuousOn.domRestrict⟩,
      ⟨fun t => hx_seq_range n t.1 t.2 k,
        LipschitzWith.of_dist_le_mul fun t₁ t₂ =>
          (hx_seq_lip n k).dist_le_mul t₁.1 t₁.2 t₂.1 t₂.2⟩⟩
  -- Extract convergent subsequence via Tychonoff + sequential compactness on ∀ k : ℕ, A k
  obtain ⟨Φ_lim, φ, hφ_mono, hφ_tendsto⟩ := CompactSpace.tendsto_subseq Φ
  have hcoord_unif : ∀ k : ℕ,
      Tendsto (fun m : ℕ => ((Φ (φ m) k : A k) : I →ᵇ ℝ)) atTop (𝓝 ((Φ_lim k : A k) : I →ᵇ ℝ)) := by
    intro k
    have hk := (tendsto_pi_nhds.mp hφ_tendsto) k
    exact continuous_subtype_val.tendsto _ |>.comp hk
  have hpt_tendsto : ∀ (k : ℕ) (t : ℝ) (ht : t ∈ I),
      Tendsto (fun m : ℕ => x_seq (φ m) t k) atTop (𝓝 (((Φ_lim k : A k) : I →ᵇ ℝ) ⟨t, ht⟩)) := by
    intro k t ht
    exact (hcont_eval ⟨t, ht⟩).tendsto _ |>.comp (hcoord_unif k)
  -- Extend Φ_lim globally to ℝ via timeClamp T₀ and integrate from 0 to t
  let x_lim_ext : ℝ → ℕ → ℝ := fun t k =>
    ((Φ_lim k : A k) : I →ᵇ ℝ) ⟨timeClamp T₀ t, timeClamp_mem_Icc hT₀.le t⟩
  have hx_lim_ext_cont : ∀ k : ℕ, Continuous (fun t => x_lim_ext t k) := by
    intro k
    dsimp [x_lim_ext]
    have hc_sub : Continuous (fun t : ℝ => (⟨timeClamp T₀ t, timeClamp_mem_Icc hT₀.le t⟩ : I)) :=
      (continuous_timeClamp T₀).subtype_mk _
    exact ((Φ_lim k : A k) : I →ᵇ ℝ).continuous.comp hc_sub
  let g_lim : ℝ → ℕ → ℝ := fun τ k =>
    obukhovInfiniteRescaledRHS S ν α (ρ τ) (x_lim_ext τ) (fun _ => 0) k
  have hg_lim_cont : ∀ k : ℕ, Continuous (fun τ => g_lim τ k) := by
    intro k
    dsimp [g_lim, obukhovInfiniteRescaledRHS]
    have hc1 : Continuous (fun τ => -ν * ρ τ k * (S.N k) ^ 2 * x_lim_ext τ k) := by
      have h1 := hρ_cont k
      have h2 := hx_lim_ext_cont k
      fun_prop
    have hc2 : Continuous (fun τ => if k = 0 then (0 : ℝ) else x_lim_ext τ (k - 1) * x_lim_ext τ k) := by
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]; exact continuous_const
      · simp only [hk0, ↓reduceIte]; exact (hx_lim_ext_cont (k - 1)).mul (hx_lim_ext_cont k)
    have hc3 : Continuous (fun τ => obukhovDelta S α k * (x_lim_ext τ (k + 1)) ^ 2) :=
      continuous_const.mul ((hx_lim_ext_cont (k + 1)).pow 2)
    exact ((hc1.add hc2).sub hc3).add continuous_const
  let x_sol : ℝ → ℕ → ℝ := fun t k => x_term k + ∫ τ in (0 : ℝ)..t, g_lim τ k
  -- Show x_sol agrees with x_lim_ext on I = Set.Icc (-T₀) 0 by passing the integral ODE to the limit
  have h0_I : (0 : ℝ) ∈ I := ⟨by linarith, le_rfl⟩
  have hx_lim_at_zero : ∀ k : ℕ, x_lim_ext 0 k = x_term k := by
    intro k
    have hpt := hpt_tendsto k 0 h0_I
    have hev : ∀ᶠ m : ℕ in atTop, x_seq (φ m) 0 k = x_term k := by
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      have hk_le : k ≤ K_n (φ m) := le_trans hm ( le_trans (hφ_mono.id_le m) (Nat.le_add_left _ _) )
      exact hx0 (φ m) k hk_le
    have hconst : Tendsto (fun m : ℕ => x_seq (φ m) 0 k) atTop (𝓝 (x_term k)) :=
      tendsto_const_nhds.congr' (hev.mono fun _ hm => hm.symm)
    have heq := tendsto_nhds_unique hpt hconst
    dsimp [x_lim_ext]
    have htc0 : (⟨timeClamp T₀ 0, timeClamp_mem_Icc hT₀.le 0⟩ : I) = ⟨0, h0_I⟩ := by
      ext; exact timeClamp_eq_of_mem h0_I
    rw [htc0, heq]
  have hx_lim_trap : ∀ t ∈ I, ∀ k : ℕ, η t k ≤ x_lim_ext t k ∧ x_lim_ext t k ≤ ζ t k := by
    intro t ht k
    have hpt := hpt_tendsto k t ht
    have htc : (⟨timeClamp T₀ t, timeClamp_mem_Icc hT₀.le t⟩ : I) = ⟨t, ht⟩ := by
      ext; exact timeClamp_eq_of_mem ht
    dsimp [x_lim_ext]; rw [htc]
    have hev_lo : ∀ᶠ m : ℕ in atTop, η t k ≤ x_seq (φ m) t k := by
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      have hk_le : k ≤ K_n (φ m) := le_trans hm (le_trans (hφ_mono.id_le m) (Nat.le_add_left _ _))
      exact (hx_trap (φ m) t ht k hk_le).1
    have hev_hi : ∀ᶠ m : ℕ in atTop, x_seq (φ m) t k ≤ ζ t k := by
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      have hk_le : k ≤ K_n (φ m) := le_trans hm (le_trans (hφ_mono.id_le m) (Nat.le_add_left _ _))
      exact (hx_trap (φ m) t ht k hk_le).2
    exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hpt hev_lo,
      le_of_tendsto_of_tendsto hpt tendsto_const_nhds hev_hi⟩
  have hx_sol_eq_lim : ∀ t ∈ I, ∀ k : ℕ, x_sol t k = x_lim_ext t k := by
    intro t ht k
    -- Uniform convergence of RHS on I implies convergence of ∫_0^t RHS
    have huIcc_sub : Set.uIcc 0 t ⊆ I := by
      rw [Set.uIcc_of_ge ht.2]
      exact fun τ hτ => ⟨le_trans ht.1 hτ.1, hτ.2⟩
    -- Show ∫_0^t obukhovInfiniteRescaledRHS ... (x_seq (φ m) τ) → ∫_0^t g_lim τ k
    have hint_tendsto :
        Tendsto (fun m : ℕ =>
          ∫ τ in (0 : ℝ)..t,
            obukhovRescaledRHS S ν α (K_n (φ m)) (ρ τ) (x_seq (φ m) τ) (fun _ => 0) k)
          atTop (𝓝 (∫ τ in (0 : ℝ)..t, g_lim τ k)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      -- Use uniform convergence of coordinates k - 1, k, k + 1 in I →ᵇ ℝ
      let C_lip : ℝ :=
        |ν| * (S.N k) ^ 2 + (R (k - 1) + R k) + 2 * obukhovDelta S α k * R (k + 1) + 1
      have hClip_pos : 0 < C_lip := by
        dsimp [C_lip]
        have := hR_nonneg (k - 1); have := hR_nonneg k; have := hR_nonneg (k + 1)
        have := (obukhovDelta_pos S α k).le
        positivity
      let δ : ℝ := ε / (C_lip * (T₀ + 1))
      have hδ_pos : 0 < δ := div_pos hε (mul_pos hClip_pos (by linarith))
      have hu_k := (Metric.tendsto_atTop.mp (hcoord_unif k)) δ hδ_pos
      have hu_km := (Metric.tendsto_atTop.mp (hcoord_unif (k - 1))) δ hδ_pos
      have hu_kp := (Metric.tendsto_atTop.mp (hcoord_unif (k + 1))) δ hδ_pos
      rcases hu_k with ⟨M1, hM1⟩
      rcases hu_km with ⟨M2, hM2⟩
      rcases hu_kp with ⟨M3, hM3⟩
      refine ⟨max (k + 1) (max M1 (max M2 M3)), fun m hm => ?_⟩
      have hm_k1 : k + 1 ≤ m := le_trans (le_max_left _ _) hm
      have hm1 : M1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
      have hm2 : M2 ≤ m :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
      have hm3 : M3 ≤ m :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
      have hk_lt_Kn : k < K_n (φ m) := by
        have h1 : k + 1 ≤ φ m := le_trans hm_k1 (hφ_mono.id_le m)
        have h2 : φ m ≤ K_n (φ m) := Nat.le_add_left _ _
        omega
      -- Pointwise difference bound on uIcc 0 t ⊆ I
      have hdiff_le : ∀ τ ∈ Set.uIcc 0 t,
          ‖obukhovRescaledRHS S ν α (K_n (φ m)) (ρ τ) (x_seq (φ m) τ) (fun _ => 0) k -
            g_lim τ k‖ ≤ C_lip * δ := by
        intro τ hτ
        have hτI : τ ∈ I := huIcc_sub hτ
        rw [obukhovRescaledRHS_eq_infinite_of_lt S ν α hk_lt_Kn]
        have htcτ : (⟨timeClamp T₀ τ, timeClamp_mem_Icc hT₀.le τ⟩ : I) = ⟨τ, hτI⟩ := by
          ext; exact timeClamp_eq_of_mem hτI
        have hdk : |x_seq (φ m) τ k - x_lim_ext τ k| ≤ δ := by
          dsimp [x_lim_ext]; rw [htcτ]
          have hd := BoundedContinuousFunction.dist_coe_le_dist (⟨τ, hτI⟩ : I)
            (f := ((Φ (φ m) k : A k) : I →ᵇ ℝ)) (g := ((Φ_lim k : A k) : I →ᵇ ℝ))
          rw [Real.dist_eq] at hd
          exact le_trans hd (hM1 m hm1).le
        have hdkm : |x_seq (φ m) τ (k - 1) - x_lim_ext τ (k - 1)| ≤ δ := by
          dsimp [x_lim_ext]; rw [htcτ]
          have hd := BoundedContinuousFunction.dist_coe_le_dist (⟨τ, hτI⟩ : I)
            (f := ((Φ (φ m) (k - 1) : A (k - 1)) : I →ᵇ ℝ))
            (g := ((Φ_lim (k - 1) : A (k - 1)) : I →ᵇ ℝ))
          rw [Real.dist_eq] at hd
          exact le_trans hd (hM2 m hm2).le
        have hdkp : |x_seq (φ m) τ (k + 1) - x_lim_ext τ (k + 1)| ≤ δ := by
          dsimp [x_lim_ext]; rw [htcτ]
          have hd := BoundedContinuousFunction.dist_coe_le_dist (⟨τ, hτI⟩ : I)
            (f := ((Φ (φ m) (k + 1) : A (k + 1)) : I →ᵇ ℝ))
            (g := ((Φ_lim (k + 1) : A (k + 1)) : I →ᵇ ℝ))
          rw [Real.dist_eq] at hd
          exact le_trans hd (hM3 m hm3).le
        have hlim_range : ∀ j : ℕ, 0 ≤ x_lim_ext τ j ∧ x_lim_ext τ j ≤ R j := by
          intro j
          dsimp [x_lim_ext]; rw [htcτ]
          exact (Φ_lim j).2.1 ⟨τ, hτI⟩
        have hρ_abs : |ρ τ k| ≤ 1 := by
          rw [abs_of_nonneg (hρ_bdd τ hτI k).1]; exact (hρ_bdd τ hτI k).2
        rw [Real.norm_eq_abs]
        dsimp [g_lim, obukhovInfiniteRescaledRHS]
        have h1 :
            |(-ν * ρ τ k * (S.N k) ^ 2 * x_seq (φ m) τ k) -
              (-ν * ρ τ k * (S.N k) ^ 2 * x_lim_ext τ k)| ≤
            (|ν| * (S.N k) ^ 2) * δ := by
          have hrew :
              (-ν * ρ τ k * (S.N k) ^ 2 * x_seq (φ m) τ k) -
                (-ν * ρ τ k * (S.N k) ^ 2 * x_lim_ext τ k) =
              -(ν * ρ τ k * (S.N k) ^ 2 * (x_seq (φ m) τ k - x_lim_ext τ k)) := by ring
          rw [hrew, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (S.N k))]
          have hc : |ν| * |ρ τ k| * (S.N k) ^ 2 ≤ |ν| * (S.N k) ^ 2 := by
            calc |ν| * |ρ τ k| * (S.N k) ^ 2
                ≤ |ν| * 1 * (S.N k) ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hρ_abs (abs_nonneg _)) (sq_nonneg _)
              _ = |ν| * (S.N k) ^ 2 := by ring
          exact mul_le_mul hc hdk (abs_nonneg _) (by positivity)
        have h2 :
            |(if k = 0 then 0 else x_seq (φ m) τ (k - 1) * x_seq (φ m) τ k) -
              (if k = 0 then 0 else x_lim_ext τ (k - 1) * x_lim_ext τ k)| ≤
            (R (k - 1) + R k) * δ := by
          split_ifs
          · simp; exact mul_nonneg (add_nonneg (hR_nonneg _) (hR_nonneg _)) hδ_pos.le
          · have hrew :
                x_seq (φ m) τ (k - 1) * x_seq (φ m) τ k -
                  x_lim_ext τ (k - 1) * x_lim_ext τ k =
                (x_seq (φ m) τ (k - 1) - x_lim_ext τ (k - 1)) * x_seq (φ m) τ k +
                  x_lim_ext τ (k - 1) * (x_seq (φ m) τ k - x_lim_ext τ k) := by ring
            rw [hrew]
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul, abs_mul]
            have hxk_abs : |x_seq (φ m) τ k| ≤ R k := by
              rw [abs_of_nonneg (hx_seq_range (φ m) τ hτI k).1]
              exact (hx_seq_range (φ m) τ hτI k).2
            have hxkm_abs : |x_lim_ext τ (k - 1)| ≤ R (k - 1) := by
              rw [abs_of_nonneg (hlim_range (k - 1)).1]
              exact (hlim_range (k - 1)).2
            have ha := mul_le_mul hdkm hxk_abs (abs_nonneg _) hδ_pos.le
            have hb := mul_le_mul hxkm_abs hdk (abs_nonneg _) (hR_nonneg _)
            linarith
        have h3 :
            |obukhovDelta S α k * (x_seq (φ m) τ (k + 1)) ^ 2 -
              obukhovDelta S α k * (x_lim_ext τ (k + 1)) ^ 2| ≤
            (2 * obukhovDelta S α k * R (k + 1)) * δ := by
          have hrew :
              obukhovDelta S α k * (x_seq (φ m) τ (k + 1)) ^ 2 -
                obukhovDelta S α k * (x_lim_ext τ (k + 1)) ^ 2 =
              obukhovDelta S α k * (x_seq (φ m) τ (k + 1) + x_lim_ext τ (k + 1)) *
                (x_seq (φ m) τ (k + 1) - x_lim_ext τ (k + 1)) := by ring
          rw [hrew, abs_mul, abs_mul, abs_of_pos (obukhovDelta_pos S α k)]
          have hsum_le : |x_seq (φ m) τ (k + 1) + x_lim_ext τ (k + 1)| ≤ 2 * R (k + 1) := by
            rw [abs_of_nonneg (add_nonneg (hx_seq_range (φ m) τ hτI (k + 1)).1 (hlim_range (k + 1)).1)]
            linarith [(hx_seq_range (φ m) τ hτI (k + 1)).2, (hlim_range (k + 1)).2]
          have hc : obukhovDelta S α k * |x_seq (φ m) τ (k + 1) + x_lim_ext τ (k + 1)| ≤
              2 * obukhovDelta S α k * R (k + 1) := by
            calc obukhovDelta S α k * |x_seq (φ m) τ (k + 1) + x_lim_ext τ (k + 1)|
                ≤ obukhovDelta S α k * (2 * R (k + 1)) :=
                  mul_le_mul_of_nonneg_left hsum_le (obukhovDelta_pos S α k).le
              _ = 2 * obukhovDelta S α k * R (k + 1) := by ring
          exact mul_le_mul hc hdkp (abs_nonneg _)
            (mul_nonneg (mul_nonneg two_pos.le (obukhovDelta_pos S α k).le) (hR_nonneg _))
        set A1 := -ν * ρ τ k * (S.N k) ^ 2 * x_seq (φ m) τ k
        set A2 := if k = 0 then 0 else x_seq (φ m) τ (k - 1) * x_seq (φ m) τ k
        set A3 := obukhovDelta S α k * (x_seq (φ m) τ (k + 1)) ^ 2
        set B1 := -ν * ρ τ k * (S.N k) ^ 2 * x_lim_ext τ k
        set B2 := if k = 0 then 0 else x_lim_ext τ (k - 1) * x_lim_ext τ k
        set B3 := obukhovDelta S α k * (x_lim_ext τ (k + 1)) ^ 2
        have hrew : (A1 + A2 - A3 + 0) - (B1 + B2 - B3 + 0) =
            (A1 - B1) + (A2 - B2) - (A3 - B3) := by ring
        rw [hrew]
        have hab12 := abs_add_le (A1 - B1) (A2 - B2)
        have hab123 := abs_sub (A1 - B1 + (A2 - B2)) (A3 - B3)
        dsimp [C_lip]; linarith
      -- Integrate the pointwise bound on 0..t
      have hint1 : IntervalIntegrable
          (fun τ => obukhovRescaledRHS S ν α (K_n (φ m)) (ρ τ) (x_seq (φ m) τ) (fun _ => 0) k)
          volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        refine ContinuousOn.mono ?_ huIcc_sub
        unfold obukhovRescaledRHS
        have hcx : ∀ j : ℕ, ContinuousOn (fun τ => x_seq (φ m) τ j) I :=
          fun j => (hx_seq_lip (φ m) j).continuousOn
        have hc1 : ContinuousOn (fun τ => -ν * ρ τ k * (S.N k) ^ 2 * x_seq (φ m) τ k) I :=
          (((continuousOn_const.mul (hρ_cont k).continuousOn).mul continuousOn_const).mul (hcx k))
        have hc2 : ContinuousOn
            (fun τ => if k = 0 then (0 : ℝ) else x_seq (φ m) τ (k - 1) * x_seq (φ m) τ k) I := by
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte]; exact continuousOn_const
          · simp only [hk0, ↓reduceIte]; exact (hcx (k - 1)).mul (hcx k)
        have hc3 : ContinuousOn
            (fun τ => if k < K_n (φ m) then obukhovDelta S α k * (x_seq (φ m) τ (k + 1)) ^ 2 else 0) I := by
          by_cases hkK : k < K_n (φ m)
          · simp only [hkK, ↓reduceIte]; exact continuousOn_const.mul ((hcx (k + 1)).pow 2)
          · simp only [hkK, ↓reduceIte]; exact continuousOn_const
        exact ((hc1.add hc2).sub hc3).add continuousOn_const
      have hint2 : IntervalIntegrable (fun τ => g_lim τ k) volume 0 t :=
        (hg_lim_cont k).intervalIntegrable 0 t
      rw [dist_eq_norm, ← intervalIntegral.integral_sub hint1 hint2]
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_lip * δ)
        (f := fun τ =>
          obukhovRescaledRHS S ν α (K_n (φ m)) (ρ τ) (x_seq (φ m) τ) (fun _ => 0) k - g_lim τ k)
        (a := 0) (b := t) (fun τ hτ => hdiff_le τ (Set.uIoc_subset_uIcc hτ))
      have habs_t : |t - 0| ≤ T₀ := by
        rw [sub_zero, abs_of_nonpos ht.2]; linarith [ht.1]
      have hprod_lt : C_lip * δ * |t - 0| < ε := by
        have h1 : C_lip * δ * |t - 0| ≤ C_lip * δ * T₀ :=
          mul_le_mul_of_nonneg_left habs_t (by positivity)
        have h2 : C_lip * δ * T₀ < C_lip * δ * (T₀ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (mul_pos hClip_pos hδ_pos)
        have h3 : C_lip * δ * (T₀ + 1) = ε := by
          dsimp [δ]; field_simp [hClip_pos.ne', (by linarith : T₀ + 1 ≠ 0)]
        linarith
      exact lt_of_le_of_lt hnorm_int hprod_lt
    -- Compare against FTC for x_seq (φ m)
    have hftc_ev : ∀ᶠ m : ℕ in atTop,
        x_term k + ∫ τ in (0 : ℝ)..t,
          obukhovRescaledRHS S ν α (K_n (φ m)) (ρ τ) (x_seq (φ m) τ) (fun _ => 0) k =
        x_seq (φ m) t k := by
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      have hk_le : k ≤ K_n (φ m) := le_trans hm (le_trans (hφ_mono.id_le m) (Nat.le_add_left _ _))
      have hk_mem : k ∈ Finset.range (K_n (φ m) + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
      have hint : IntervalIntegrable
          (fun τ => obukhovRescaledRHS S ν α (K_n (φ m)) (ρ τ) (x_seq (φ m) τ) (fun _ => 0) k)
          volume 0 t := by
        refine ContinuousOn.intervalIntegrable (ContinuousOn.mono ?_ huIcc_sub)
        unfold obukhovRescaledRHS
        have hcx : ∀ j : ℕ, ContinuousOn (fun τ => x_seq (φ m) τ j) I :=
          fun j => (hx_seq_lip (φ m) j).continuousOn
        have hc1 : ContinuousOn (fun τ => -ν * ρ τ k * (S.N k) ^ 2 * x_seq (φ m) τ k) I :=
          (((continuousOn_const.mul (hρ_cont k).continuousOn).mul continuousOn_const).mul (hcx k))
        have hc2 : ContinuousOn
            (fun τ => if k = 0 then (0 : ℝ) else x_seq (φ m) τ (k - 1) * x_seq (φ m) τ k) I := by
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte]; exact continuousOn_const
          · simp only [hk0, ↓reduceIte]; exact (hcx (k - 1)).mul (hcx k)
        have hc3 : ContinuousOn
            (fun τ => if k < K_n (φ m) then obukhovDelta S α k * (x_seq (φ m) τ (k + 1)) ^ 2 else 0) I := by
          by_cases hkK : k < K_n (φ m)
          · simp only [hkK, ↓reduceIte]; exact continuousOn_const.mul ((hcx (k + 1)).pow 2)
          · simp only [hkK, ↓reduceIte]; exact continuousOn_const
        exact ((hc1.add hc2).sub hc3).add continuousOn_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ => x_seq (φ m) τ k)
        (f' := fun τ => obukhovRescaledRHS S ν α (K_n (φ m)) (ρ τ) (x_seq (φ m) τ) (fun _ => 0) k)
        (a := 0) (b := t)
        (fun τ hτ => hx_deriv (φ m) τ (huIcc_sub hτ) k hk_mem) hint
      rw [hftc, hx0 (φ m) k hk_le]
      ring
    have hlhs : Tendsto (fun m : ℕ => x_seq (φ m) t k) atTop (𝓝 (x_sol t k)) :=
      (tendsto_const_nhds.add hint_tendsto).congr' hftc_ev
    have hrhs : Tendsto (fun m : ℕ => x_seq (φ m) t k) atTop (𝓝 (x_lim_ext t k)) := by
      have htc : (⟨timeClamp T₀ t, timeClamp_mem_Icc hT₀.le t⟩ : I) = ⟨t, ht⟩ := by
        ext; exact timeClamp_eq_of_mem ht
      dsimp [x_lim_ext]; rw [htc]
      exact hpt_tendsto k t ht
    exact tendsto_nhds_unique hlhs hrhs
  refine ⟨x_sol, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp [x_sol]
    rw [intervalIntegral.integral_same, add_zero]
  · intro k
    dsimp [x_sol]
    have hc := hg_lim_cont k
    have hdiff : ∀ t : ℝ, HasDerivAt (fun s => x_term k + ∫ τ in (0 : ℝ)..s, g_lim τ k) (g_lim t k) t := by
      intro t
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
      exact hd.const_add (x_term k)
    exact continuous_iff_continuousAt.mpr fun t => (hdiff t).continuousAt
  · intro t ht k
    rw [hx_sol_eq_lim t ht k]
    exact hx_lim_trap t ht k
  · intro t ht k
    have hc := hg_lim_cont k
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
    have hd_add : HasDerivAt (fun s => x_sol s k) (g_lim t k) t :=
      hd.const_add (x_term k)
    have hg_eq : g_lim t k = obukhovInfiniteRescaledRHS S ν α (ρ t) (x_sol t) (fun _ => 0) k := by
      dsimp [g_lim]
      have hfn : x_lim_ext t = x_sol t := by
        funext j; exact (hx_sol_eq_lim t ht j).symm
      rw [hfn]
    rwa [hg_eq] at hd_add

/-! ## Section 4: Double-exponential terminal profile, barrier family, and `K = ∞` blow-up -/

/-- Terminal singular blow-up profile `X_k(0) = N_k^(β - α)` (`arXiv:2605.13827v1` Theorems 1.3 & 1.8). -/
noncomputable def palasekTerminalProfile (S : ScaleSequence) (α β : ℝ) (k : ℕ) : ℝ :=
  (S.N k) ^ (β - α)

/-- Asymptotic growth of `(N₀^(b^k))^γ` beyond any real threshold `M` when `N₀ > 1`, `b > 1`, `γ > 0`. -/
theorem exists_doubleExp_pow_ge {N₀ b γ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hγ : 0 < γ) (M : ℝ) :
    ∃ m : ℕ, ∀ j ≥ m, M ≤ ((doubleExpScale N₀ b hN₀ hb).N j) ^ γ := by
  let S := doubleExpScale N₀ b hN₀ hb
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  have hlogN : 0 < Real.log N₀ := Real.log_pos hN₀
  have hb1 : 0 < b - 1 := by linarith
  set M_pos : ℝ := max M 1
  have hMp : 0 < M_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨m, hm⟩ := exists_nat_gt ((Real.log M_pos / (γ * Real.log N₀)) / (b - 1))
  refine ⟨m, fun j hj => ?_⟩
  have hbj_ge : 1 + (j : ℝ) * (b - 1) ≤ b ^ j :=
    one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ b) j
  have hjm : (m : ℝ) * (b - 1) ≤ (j : ℝ) * (b - 1) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hb1.le
  have hgt1 : Real.log M_pos / (γ * Real.log N₀) < (m : ℝ) * (b - 1) :=
    (div_lt_iff₀ hb1).mp hm
  have hgt2 : Real.log M_pos / (γ * Real.log N₀) < b ^ j := by linarith
  have hlog_lt : Real.log M_pos < b ^ j * (γ * Real.log N₀) :=
    (div_lt_iff₀ (mul_pos hγ hlogN)).mp hgt2
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rw [Real.exp_log hMp] at hexp
  have hNpow : (S.N j) ^ γ = Real.exp (b ^ j * (γ * Real.log N₀)) := by
    change (N₀ ^ (b ^ j)) ^ γ = _
    rw [← Real.rpow_mul hNpos.le, Real.rpow_def_of_pos hNpos]
    congr 1; ring
  rw [hNpow]
  exact le_trans (le_max_left M 1) hexp.le

/-- Double-exponential exponential damping beats any polynomial power of `N_{j+1}`:
for `N₀ > 1`, `b > 1`, `c > 0`, `γ > 0`, and any `p ∈ ℝ`, eventually
`N_{j+1}^p · exp(-c · N_j^γ) ≤ 1`. -/
theorem exists_doubleExp_poly_mul_exp_le_one {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b)
    (p : ℝ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ∃ m : ℕ, ∀ j ≥ m,
      ((doubleExpScale N₀ b hN₀ hb).N (j + 1)) ^ p *
        Real.exp (-c * ((doubleExpScale N₀ b hN₀ hb).N j) ^ γ) ≤ 1 := by
  let S := doubleExpScale N₀ b hN₀ hb
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  have hlogN : 0 < Real.log N₀ := Real.log_pos hN₀
  have hb1 : 0 < b - 1 := by linarith
  set p_pos : ℝ := max p 1
  have hpp : 0 < p_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set κ : ℝ := γ * Real.log N₀
  have hκ : 0 < κ := mul_pos hγ hlogN
  have hexp_quad : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 4 ≤ Real.exp x := by
    intro x hx
    have h1 : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
    have h2 : (x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (Real.exp (x / 2)) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h3] at h2; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (((4 * p_pos * b * Real.log N₀) / (c * κ ^ 2)) / (b - 1))
  refine ⟨m, fun j hj => ?_⟩
  have hbj_ge : 1 + (j : ℝ) * (b - 1) ≤ b ^ j :=
    one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ b) j
  have hjm : (m : ℝ) * (b - 1) ≤ (j : ℝ) * (b - 1) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hb1.le
  have hgt1 : (4 * p_pos * b * Real.log N₀) / (c * κ ^ 2) < (m : ℝ) * (b - 1) :=
    (div_lt_iff₀ hb1).mp hm
  have hbj_gt : (4 * p_pos * b * Real.log N₀) / (c * κ ^ 2) < b ^ j := by linarith
  have hbj_pos : 0 < b ^ j := pow_pos (lt_trans zero_lt_one hb) j
  have hNj_eq : (S.N j) ^ γ = Real.exp (κ * b ^ j) := by
    change (N₀ ^ (b ^ j)) ^ γ = _
    rw [← Real.rpow_mul hNpos.le, Real.rpow_def_of_pos hNpos]
    congr 1; dsimp [κ]; ring
  have hNj1_le : (S.N (j + 1)) ^ p ≤ Real.exp (p_pos * b * Real.log N₀ * b ^ j) := by
    have h1 : (S.N (j + 1)) ^ p ≤ (S.N (j + 1)) ^ p_pos :=
      Real.rpow_le_rpow_of_exponent_le (S.one_lt (j + 1)).le (le_max_left _ _)
    have h2 : (S.N (j + 1)) ^ p_pos = Real.exp (p_pos * b * Real.log N₀ * b ^ j) := by
      change (N₀ ^ (b ^ (j + 1))) ^ p_pos = _
      rw [← Real.rpow_mul hNpos.le, Real.rpow_def_of_pos hNpos, pow_succ]
      congr 1; ring
    rwa [h2] at h1
  have hquad := hexp_quad (κ * b ^ j) (by positivity)
  have hineq : p_pos * b * Real.log N₀ * b ^ j ≤ c * Real.exp (κ * b ^ j) := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < c * κ ^ 2)).mp hbj_gt
    have h2 := mul_le_mul_of_nonneg_right h1.le hbj_pos.le
    have h3 : p_pos * b * Real.log N₀ * b ^ j ≤ c * ((κ * b ^ j) ^ 2 / 4) := by linarith
    exact le_trans h3 (mul_le_mul_of_nonneg_left hquad hc.le)
  calc (S.N (j + 1)) ^ p * Real.exp (-c * (S.N j) ^ γ)
      ≤ Real.exp (p_pos * b * Real.log N₀ * b ^ j) * Real.exp (-c * Real.exp (κ * b ^ j)) := by
        rw [hNj_eq]
        exact mul_le_mul_of_nonneg_right hNj1_le (Real.exp_pos _).le
    _ = Real.exp (p_pos * b * Real.log N₀ * b ^ j + -c * Real.exp (κ * b ^ j)) := by
        rw [← Real.exp_add]
    _ ≤ 1 := by rw [Real.exp_le_one_iff]; linarith

/-- **Double-Exponential `𝒞^s` Blow-Up of the Terminal Profile** (`arXiv:2605.13827v1` Theorems 1.3 & 1.8). -/
theorem doubleExp_terminal_profile_not_inShellBesov {N₀ b α β s : ℝ}
    (hN₀ : 1 < N₀) (hb : 1 < b) (hβs : α - s < β) :
    ¬ InShellBesov (doubleExpScale N₀ b hN₀ hb) s
      (palasekTerminalProfile (doubleExpScale N₀ b hN₀ hb) α β) := by
  let S := doubleExpScale N₀ b hN₀ hb
  rintro ⟨M, _, hbound⟩
  have hγ : 0 < s + (β - α) := by linarith
  obtain ⟨m, hm⟩ := exists_doubleExp_pow_ge hN₀ hb hγ (M + 1)
  have h1 := hm m le_rfl
  have hterm : shellBesovTerm S s (palasekTerminalProfile S α β) m = (S.N m) ^ (s + (β - α)) := by
    unfold shellBesovTerm palasekTerminalProfile
    rw [abs_of_pos (Real.rpow_pos_of_pos (S.pos m) _), ← Real.rpow_add (S.pos m)]
  have h2 := hbound m
  rw [hterm] at h2
  linarith

/-- Unboundedness of truncated `H^s` Sobolev shell energies `ℰ_{s,K}(X)` whenever `X ∉ 𝒞^s`. -/
theorem shellSobolevEnergy_unbounded_of_not_inShellBesov {S : ScaleSequence} {s : ℝ}
    {X : ℕ → ℝ} (hnot : ¬ InShellBesov S s X) :
    ∀ M : ℝ, ∃ K : ℕ, M < shellSobolevEnergy S s K X := by
  intro M
  by_contra hbdd
  have hbdd' : ∀ K : ℕ, shellSobolevEnergy S s K X ≤ M :=
    fun K => not_lt.mp fun hlt => hbdd ⟨K, hlt⟩
  apply hnot
  let B : ℝ := Real.sqrt (2 * max M 0)
  refine ⟨B, Real.sqrt_nonneg _, fun k => ?_⟩
  have hk := shellBesovTerm_le_sqrt_two_mul_shellSobolevEnergy S s (le_rfl : k ≤ k) X
  have hle : shellSobolevEnergy S s k X ≤ max M 0 := le_trans (hbdd' k) (le_max_left _ _)
  exact le_trans hk (Real.sqrt_le_sqrt (by linarith))

/-- **Uniform Finite Infinite-Shell Kinetic Energy of the Singular Blow-Up Profile**
(`arXiv:2605.13827v1` Remark 1.7 & Proposition 3.3). -/
theorem doubleExp_terminal_profile_uniform_energy_bound {N₀ b α β : ℝ}
    (hN₀ : 1 < N₀) (hb : 1 < b) (hβα : β < α) (K : ℕ) :
    shellEnergy K (palasekTerminalProfile (doubleExpScale N₀ b hN₀ hb) α β) ≤
      ((1 : ℝ) / 2) / (1 - N₀ ^ (-2 * (α - β) * (b - 1))) := by
  let S := doubleExpScale N₀ b hN₀ hb
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  set r : ℝ := N₀ ^ (-2 * (α - β) * (b - 1))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hNpos _
  have hr_lt_one : r < 1 := by
    dsimp [r]
    refine Real.rpow_lt_one_of_one_lt_of_neg hN₀ ?_
    have h1 : 0 < α - β := by linarith
    have h2 : 0 < b - 1 := by linarith
    nlinarith
  have hbk_ge : ∀ k : ℕ, 1 + (k : ℝ) * (b - 1) ≤ b ^ k := fun k =>
    one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ b) k
  have hterm_le : ∀ k ∈ Finset.range (K + 1),
      (palasekTerminalProfile S α β k) ^ 2 ≤ r ^ k := by
    intro k _
    unfold palasekTerminalProfile
    rw [← Real.rpow_natCast ((S.N k) ^ (β - α)) 2, ← Real.rpow_mul (S.pos k).le]
    change (N₀ ^ (b ^ k)) ^ ((β - α) * (2 : ℕ)) ≤ (N₀ ^ (-2 * (α - β) * (b - 1))) ^ k
    have hlhs_pow : (N₀ ^ (b ^ k)) ^ ((β - α) * (2 : ℕ)) = N₀ ^ (b ^ k * ((β - α) * (2 : ℕ))) := by
      rw [← Real.rpow_mul hNpos.le]
    have hrhs_pow : (N₀ ^ (-2 * (α - β) * (b - 1))) ^ k =
        N₀ ^ ((-2 * (α - β) * (b - 1)) * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    rw [hlhs_pow, hrhs_pow]
    refine Real.rpow_le_rpow_of_exponent_le hN₀.le ?_
    have hk_pow := hbk_ge k
    have hαβ : 0 < α - β := by linarith
    have h2 : (β - α) * ((2 : ℕ) : ℝ) = -2 * (α - β) := by push_cast; ring
    rw [h2, mul_comm (b ^ k)]
    have hmul : -2 * (α - β) * b ^ k ≤ -2 * (α - β) * (1 + (k : ℝ) * (b - 1)) := by nlinarith
    have hdrop : -2 * (α - β) * (1 + (k : ℝ) * (b - 1)) ≤
        -2 * (α - β) * (b - 1) * (k : ℝ) := by
      have : 0 ≤ 2 * (α - β) := by positivity
      linarith
    exact le_trans hmul hdrop
  have hsum_le :
      (∑ k ∈ Finset.range (K + 1), (palasekTerminalProfile S α β k) ^ 2) ≤ 1 / (1 - r) := by
    have h1 := Finset.sum_le_sum hterm_le
    have hgeom : (∑ k ∈ Finset.range (K + 1), r ^ k) * (1 - r) = 1 - r ^ (K + 1) := by
      have h := geom_sum_mul r (K + 1)
      linarith
    have hgeom_le : ∑ k ∈ Finset.range (K + 1), r ^ k ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 - r), hgeom]
      have : 0 ≤ r ^ (K + 1) := pow_nonneg hr_pos.le _
      linarith
    exact le_trans h1 hgeom_le
  unfold shellEnergy
  exact (le_div_iff₀ (by linarith : 0 < 1 - r)).mpr (by
    have h := (le_div_iff₀ (by linarith : 0 < 1 - r)).mp hsum_le
    linarith)

/-- **Pre-Blowup `𝒞^∞` Smoothness of Trapped Double-Exponential Trajectories**
(`arXiv:2605.13827v1` Eq. (22) & Theorem 1.8). -/
theorem doubleExp_trapped_trajectory_inShellSmooth_before_blowup
    {N₀ b α β C_amp c_exp c_time t : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hβ : 0 < β)
    (hCamp : 0 < C_amp) (hcexp : 0 < c_exp) (hctime : 0 < c_time)
    {K_start : ℕ} (hKstart : 2 ≤ K_start) (ht_neg : t < 0) (X : ℕ → ℝ)
    (h0_nonneg : ∀ k : ℕ, 0 ≤ X k)
    (htrap : ∀ k ≥ K_start,
      X k ≤ C_amp * ((doubleExpScale N₀ b hN₀ hb).N k) ^ (β - α) *
        Real.exp (c_exp * ((doubleExpScale N₀ b hN₀ hb).N (k - 1)) ^ β *
          max t (-c_time * ((doubleExpScale N₀ b hN₀ hb).N (k - 2)) ^ (-β)))) :
    InShellSmooth (doubleExpScale N₀ b hN₀ hb) X := by
  let S := doubleExpScale N₀ b hN₀ hb
  intro σ hσ
  have h_abs_t : 0 < -t := by linarith
  obtain ⟨m₁, hm₁⟩ := exists_doubleExp_pow_ge hN₀ hb hβ (c_time / (-t))
  set q : ℝ := b * max (σ + (β - α)) 1
  obtain ⟨m₂, hm₂⟩ := exists_doubleExp_poly_mul_exp_le_one hN₀ hb q
    (c := c_exp * c_time) (γ := β * (b - 1)) (mul_pos hcexp hctime) (mul_pos hβ (by linarith))
  let K₀ : ℕ := max K_start (max m₁ m₂ + 2)
  let M_low : ℝ := ∑ j ∈ Finset.range K₀, shellBesovTerm S σ X j
  refine ⟨max M_low C_amp, by positivity, fun k => ?_⟩
  by_cases hk_lt : k < K₀
  · have hmem : k ∈ Finset.range K₀ := Finset.mem_range.mpr hk_lt
    have hnn : ∀ j ∈ Finset.range K₀, 0 ≤ shellBesovTerm S σ X j := fun j _ => by
      unfold shellBesovTerm
      exact mul_nonneg (Real.rpow_pos_of_pos (S.pos j) σ).le (abs_nonneg _)
    exact le_trans (Finset.single_le_sum hnn hmem) (le_max_left _ _)
  · have hk_ge : K₀ ≤ k := Nat.le_of_not_lt hk_lt
    have hk_start : K_start ≤ k := le_trans (le_max_left _ _) hk_ge
    have hk2 : 2 ≤ k := le_trans hKstart hk_start
    have hkm2_1 : m₁ ≤ k - 2 := by
      have : max m₁ m₂ + 2 ≤ k := le_trans (le_max_right _ _) hk_ge
      have : m₁ ≤ max m₁ m₂ := le_max_left _ _
      omega
    have hkm2_2 : m₂ ≤ k - 2 := by
      have : max m₁ m₂ + 2 ≤ k := le_trans (le_max_right _ _) hk_ge
      have : m₂ ≤ max m₁ m₂ := le_max_right _ _
      omega
    have hmax_eq : max t (-c_time * (S.N (k - 2)) ^ (-β)) = -c_time * (S.N (k - 2)) ^ (-β) := by
      refine max_eq_right ?_
      have h1 := hm₁ (k - 2) hkm2_1
      have hmul := (div_le_iff₀ h_abs_t).mp h1
      rw [Real.rpow_neg (S.pos (k - 2)).le]
      have hpos : 0 < (S.N (k - 2)) ^ β := Real.rpow_pos_of_pos (S.pos (k - 2)) β
      have hdiv : c_time * ((S.N (k - 2)) ^ β)⁻¹ ≤ -t := by
        rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
      linarith
    have hratio :
        (S.N (k - 1)) ^ β * (S.N (k - 2)) ^ (-β) = (S.N (k - 2)) ^ (β * (b - 1)) := by
      have hk1_eq : k - 1 = (k - 2) + 1 := by omega
      rw [hk1_eq, doubleExpScale_succ_rpow_eq hN₀ hb β (k - 2), ← Real.rpow_add (S.pos (k - 2))]
      congr 1; ring
    have hpoly_le : (S.N k) ^ (σ + (β - α)) ≤ (S.N ((k - 2) + 1)) ^ q := by
      have hk_eq : k = ((k - 2) + 1) + 1 := by omega
      conv_lhs => rw [hk_eq]
      rw [doubleExpScale_succ_rpow_eq hN₀ hb (σ + (β - α)) ((k - 2) + 1)]
      refine Real.rpow_le_rpow_of_exponent_le (S.one_lt _).le ?_
      dsimp [q]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have hXk := htrap k hk_start
    rw [hmax_eq] at hXk
    have hmul_Ns := mul_le_mul_of_nonneg_left hXk (Real.rpow_pos_of_pos (S.pos k) σ).le
    have hcomb :
        (S.N k) ^ σ * (C_amp * (S.N k) ^ (β - α) *
          Real.exp (c_exp * (S.N (k - 1)) ^ β * (-c_time * (S.N (k - 2)) ^ (-β)))) =
        C_amp * ((S.N k) ^ (σ + (β - α)) *
          Real.exp (-(c_exp * c_time) * ((S.N (k - 1)) ^ β * (S.N (k - 2)) ^ (-β)))) := by
      rw [Real.rpow_add (S.pos k)]
      ring_nf
    rw [hcomb, hratio] at hmul_Ns
    have hexp_decay := hm₂ (k - 2) hkm2_2
    have hprod_le_1 :
        (S.N k) ^ (σ + (β - α)) *
          Real.exp (-(c_exp * c_time) * (S.N (k - 2)) ^ (β * (b - 1))) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le) hexp_decay
    have hle_Camp : shellBesovTerm S σ X k ≤ C_amp := by
      unfold shellBesovTerm
      rw [abs_of_nonneg (h0_nonneg k)]
      linarith [mul_le_mul_of_nonneg_left hprod_le_1 hCamp.le]
    exact le_trans hle_Camp (le_max_right _ _)

/-! ### Top-level double-exponential barrier definitions -/

/-- Mode-`k` viscous activation time scale `a_k = (1 / 6) N_{k-2}^(-β)`. -/
noncomputable def obukhovCutoffScale (S : ScaleSequence) (β : ℝ) (k : ℕ) : ℝ :=
  ((1 : ℝ) / 6) * (S.N (k - 2)) ^ (-β)

theorem obukhovCutoffScale_pos (S : ScaleSequence) (β : ℝ) (k : ℕ) :
    0 < obukhovCutoffScale S β k := by
  unfold obukhovCutoffScale
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (S.pos (k - 2)) (-β))

/-- High-high-low spline absorption amplitude `A_k = 72 δ_k N_{k+1}^(2 β) / N_k^β`. -/
noncomputable def obukhovDrainAmpA (S : ScaleSequence) (α β : ℝ) (k : ℕ) : ℝ :=
  72 * obukhovDelta S α k * (S.N (k + 1)) ^ (2 * β) / (S.N k) ^ β

theorem obukhovDrainAmpA_pos (S : ScaleSequence) (α β : ℝ) (k : ℕ) :
    0 < obukhovDrainAmpA S α β k := by
  unfold obukhovDrainAmpA
  exact div_pos (mul_pos (mul_pos (by norm_num) (obukhovDelta_pos S α k))
    (Real.rpow_pos_of_pos (S.pos (k + 1)) _)) (Real.rpow_pos_of_pos (S.pos k) _)

/-- Pre-activation linear drift amplitude `B_k = 9 δ_k N_{k+1}^(2 β) exp(-(1 / 16) N_k^β a_{k+1})`. -/
noncomputable def obukhovDrainAmpB (S : ScaleSequence) (α β : ℝ) (k : ℕ) : ℝ :=
  9 * obukhovDelta S α k * (S.N (k + 1)) ^ (2 * β) *
    Real.exp (-((1 : ℝ) / 16) * (S.N k) ^ β * obukhovCutoffScale S β (k + 1))

theorem obukhovDrainAmpB_pos (S : ScaleSequence) (α β : ℝ) (k : ℕ) :
    0 < obukhovDrainAmpB S α β k := by
  unfold obukhovDrainAmpB
  exact mul_pos (mul_pos (mul_pos (by norm_num) (obukhovDelta_pos S α k))
    (Real.rpow_pos_of_pos (S.pos (k + 1)) _)) (Real.exp_pos _)

/-- Mode-wise viscous activation cutoff `ρ_k(t)` (`1` for `k ≤ k₀`, `smoothCutoffRamp a_k t` for `k > k₀`). -/
noncomputable def obukhovBarrierRho (S : ScaleSequence) (β : ℝ) (k₀ : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  if k ≤ k₀ then 1 else smoothCutoffRamp (obukhovCutoffScale S β k) t

/-- Lower Nagumo barrier `η_k(t)`. -/
noncomputable def obukhovBarrierEta (S : ScaleSequence) (β M_low : ℝ) (k₀ : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  if k ≤ k₀ then (S.N k) ^ β + M_low * t
  else ((1 : ℝ) / 2) * (S.N k) ^ β * Real.exp (3 * (S.N (k - 1)) ^ β * t)

/-- Time derivative `η_k'(t)` of `obukhovBarrierEta`. -/
noncomputable def obukhovBarrierEtaDeriv (S : ScaleSequence) (β M_low : ℝ) (k₀ : ℕ)
    (t : ℝ) (k : ℕ) : ℝ :=
  if k ≤ k₀ then M_low
  else 3 * (S.N (k - 1)) ^ β *
    (((1 : ℝ) / 2) * (S.N k) ^ β * Real.exp (3 * (S.N (k - 1)) ^ β * t))

/-- Upper Nagumo barrier `ζ_k(t)`. -/
noncomputable def obukhovBarrierZeta (S : ScaleSequence) (α β M_low : ℝ) (k₀ : ℕ)
    (t : ℝ) (k : ℕ) : ℝ :=
  if k ≤ k₀ then (S.N k) ^ β - M_low * t
  else 2 * (S.N k) ^ β *
      Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
        smoothCutoffSpline (obukhovCutoffScale S β k) t) -
    obukhovDrainAmpA S α β k *
      Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
        smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) -
    obukhovDrainAmpB S α β k * t

/-- Time derivative `ζ_k'(t)` of `obukhovBarrierZeta`. -/
noncomputable def obukhovBarrierZetaDeriv (S : ScaleSequence) (α β M_low : ℝ) (k₀ : ℕ)
    (t : ℝ) (k : ℕ) : ℝ :=
  if k ≤ k₀ then -M_low
  else ((1 : ℝ) / 8) * (S.N (k - 1)) ^ β *
      smoothCutoffRamp (obukhovCutoffScale S β k) t *
      ((S.N k) ^ β *
        Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
          smoothCutoffSpline (obukhovCutoffScale S β k) t)) -
    ((1 : ℝ) / 8) * obukhovDrainAmpA S α β k * (S.N k) ^ β *
      smoothCutoffRamp (obukhovCutoffScale S β (k + 1)) t *
      Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
        smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) -
    obukhovDrainAmpB S α β k

theorem continuous_obukhovBarrierRho (S : ScaleSequence) (β : ℝ) (k₀ k : ℕ) :
    Continuous (fun t => obukhovBarrierRho S β k₀ t k) := by
  unfold obukhovBarrierRho
  by_cases hk : k ≤ k₀
  · simp only [hk, ↓reduceIte]; exact continuous_const
  · simp only [hk, ↓reduceIte]; exact continuous_smoothCutoffRamp _

theorem obukhovBarrierRho_bounds (S : ScaleSequence) (β : ℝ) (k₀ : ℕ) (t : ℝ) (k : ℕ) :
    0 ≤ obukhovBarrierRho S β k₀ t k ∧ obukhovBarrierRho S β k₀ t k ≤ 1 := by
  unfold obukhovBarrierRho
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact smoothCutoffRamp_bounds _ t

theorem hasDerivAt_obukhovBarrierEta (S : ScaleSequence) (β M_low : ℝ) (k₀ : ℕ) (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => obukhovBarrierEta S β M_low k₀ s k)
      (obukhovBarrierEtaDeriv S β M_low k₀ t k) t := by
  unfold obukhovBarrierEta obukhovBarrierEtaDeriv
  by_cases hk : k ≤ k₀
  · simp only [hk, ↓reduceIte]
    have hd := ((hasDerivAt_id t).const_mul M_low).const_add ((S.N k) ^ β)
    convert hd using 1 <;> [rfl; ring]
  · simp only [hk, ↓reduceIte]
    have hd := (((hasDerivAt_id t).const_mul (3 * (S.N (k - 1)) ^ β)).exp).const_mul
      (((1 : ℝ) / 2) * (S.N k) ^ β)
    convert hd using 1 <;> [rfl; (dsimp only [id]; ring)]

theorem hasDerivAt_obukhovBarrierZeta (S : ScaleSequence) (α β M_low : ℝ) (k₀ : ℕ)
    (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => obukhovBarrierZeta S α β M_low k₀ s k)
      (obukhovBarrierZetaDeriv S α β M_low k₀ t k) t := by
  unfold obukhovBarrierZeta obukhovBarrierZetaDeriv
  by_cases hk : k ≤ k₀
  · simp only [hk, ↓reduceIte]
    have hd := (hasDerivAt_const t ((S.N k) ^ β)).sub ((hasDerivAt_id t).const_mul M_low)
    convert hd using 1 <;> [rfl; ring]
  · simp only [hk, ↓reduceIte]
    have hd1 :=
      (((hasDerivAt_smoothCutoffSpline (obukhovCutoffScale S β k) t).const_mul
        (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β)).exp).const_mul (2 * (S.N k) ^ β)
    have hd2 :=
      (((hasDerivAt_smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t).const_mul
        (((1 : ℝ) / 8) * (S.N k) ^ β)).exp).const_mul (obukhovDrainAmpA S α β k)
    have hd3 := (hasDerivAt_id t).const_mul (obukhovDrainAmpB S α β k)
    convert (hd1.sub hd2).sub hd3 using 1 <;> [rfl; ring]

theorem exists_doubleExp_obukhov_barrier_threshold
    {N₀ b ν α β : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b)
    (hβ_gt_2b : 2 * b < β) (hβ_lt_a : β < α) (hβ_pos : 0 < β) :
    let S := doubleExpScale N₀ b hN₀ hb
    ∃ k₀ : ℕ, 3 ≤ k₀ ∧
      (∀ k > k₀, ν * (S.N k) ^ 2 ≤ ((1 : ℝ) / 8) * (S.N (k - 1)) ^ β) ∧
      (∀ k > k₀, obukhovCutoffScale S β (k + 1) ≤ ((1 : ℝ) / 2) * obukhovCutoffScale S β k) ∧
      (∀ k > k₀,
        2 * ((S.N (k - 1)) ^ β * obukhovCutoffScale S β k) ≤
          (S.N k) ^ β * obukhovCutoffScale S β (k + 1)) ∧
      (∀ k > k₀, obukhovDrainAmpA S α β k ≤ ((1 : ℝ) / 8) * (S.N k) ^ β) ∧
      (∀ k > k₀,
        obukhovDrainAmpB S α β k ≤ ((1 : ℝ) / 4) * (S.N k) ^ β *
          Real.exp (-((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * obukhovCutoffScale S β k)) := by
  intro S
  have hb1 : 0 < b - 1 := by linarith
  -- Step 1: Select asymptotic shell threshold k₀ ≥ 3 satisfying (C1)-(C4) for all k > k₀
  obtain ⟨m₁, hm₁⟩ := exists_doubleExp_pow_ge hN₀ hb (by linarith : 0 < β - 2 * b) (8 * ν)
  obtain ⟨m₂, hm₂⟩ := exists_doubleExp_pow_ge hN₀ hb (mul_pos hβ_pos hb1) 2
  obtain ⟨m₂', hm₂'⟩ := exists_doubleExp_pow_ge hN₀ hb (mul_pos hβ_pos (sq_pos_of_pos hb1)) 2
  obtain ⟨m₃, hm₃⟩ := exists_doubleExp_pow_ge hN₀ hb
    (mul_pos (mul_pos two_pos hb1) (by linarith : 0 < α - β)) 576
  obtain ⟨m₄, hm₄⟩ := exists_doubleExp_poly_mul_exp_le_one hN₀ hb β
    (c := (1 : ℝ) / 192) (γ := β * (b - 1)) (by norm_num) (mul_pos hβ_pos hb1)
  let k₀ : ℕ := max 3 (max (m₁ + 1) (max (m₂ + 2) (max (m₂' + 2) (max m₃ (m₄ + 1)))))
  have hk₀_ge3 : 3 ≤ k₀ := le_max_left _ _
  -- Verify (C1)-(C4) for all k > k₀
  have hC1_visc : ∀ k > k₀, ν * (S.N k) ^ 2 ≤ ((1 : ℝ) / 8) * (S.N (k - 1)) ^ β := by
    intro k hk
    have hkm1 : m₁ ≤ k - 1 := by
      have : m₁ + 1 ≤ k₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    have hpow := hm₁ (k - 1) hkm1
    have hNk_sq : (S.N k) ^ 2 = (S.N (k - 1)) ^ (2 * b) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq]
      rw [← Real.rpow_natCast (S.N ((k - 1) + 1)) 2,
        doubleExpScale_succ_rpow_eq hN₀ hb ((2 : ℕ) : ℝ) (k - 1)]
      congr 1; push_cast; ring
    rw [hNk_sq]
    have hsplit : (S.N (k - 1)) ^ β = (S.N (k - 1)) ^ (β - 2 * b) * (S.N (k - 1)) ^ (2 * b) := by
      rw [← Real.rpow_add (S.pos (k - 1))]; congr 1; ring
    rw [hsplit]
    have hpos_2b : 0 < (S.N (k - 1)) ^ (2 * b) := Real.rpow_pos_of_pos (S.pos (k - 1)) _
    nlinarith [mul_le_mul_of_nonneg_right hpow hpos_2b.le]
  have haScale_prod : ∀ j ≥ 2,
      (S.N (j - 1)) ^ β * obukhovCutoffScale S β j =
        ((1 : ℝ) / 6) * (S.N (j - 2)) ^ (β * (b - 1)) := by
    intro j hj
    unfold obukhovCutoffScale
    have hj_eq : j - 1 = (j - 2) + 1 := by omega
    rw [hj_eq, doubleExpScale_succ_rpow_eq hN₀ hb β (j - 2)]
    calc (S.N (j - 2)) ^ (b * β) * ((1 / 6) * (S.N (j - 2)) ^ (-β))
        = ((1 : ℝ) / 6) * ((S.N (j - 2)) ^ (b * β) * (S.N (j - 2)) ^ (-β)) := by ring
      _ = ((1 : ℝ) / 6) * (S.N (j - 2)) ^ (β * (b - 1)) := by
          rw [← Real.rpow_add (S.pos (j - 2))]; congr 2; ring
  have hC2_aScale : ∀ k > k₀,
      obukhovCutoffScale S β (k + 1) ≤ ((1 : ℝ) / 2) * obukhovCutoffScale S β k := by
    intro k hk
    have hkm2 : m₂ ≤ k - 2 := by
      have h1 : m₂ + 2 ≤ max (m₂ + 2) (max (m₂' + 2) (max m₃ (m₄ + 1))) := le_max_left _ _
      have h2 : m₂ + 2 ≤ k₀ := le_trans h1 (le_trans (le_max_right _ _) (le_max_right _ _))
      omega
    have hpow := hm₂ (k - 2) hkm2
    unfold obukhovCutoffScale
    have hk1_sub : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [hk1_sub, doubleExpScale_succ_rpow_eq hN₀ hb (-β) (k - 2)]
    have hsplit : (S.N (k - 2)) ^ (b * -β) =
        (S.N (k - 2)) ^ (-(β * (b - 1))) * (S.N (k - 2)) ^ (-β) := by
      rw [← Real.rpow_add (S.pos (k - 2))]; congr 1; ring
    rw [hsplit]
    have hinv_le : (S.N (k - 2)) ^ (-(β * (b - 1))) ≤ (1 : ℝ) / 2 := by
      rw [Real.rpow_neg (S.pos (k - 2)).le, inv_eq_one_div]
      exact one_div_le_one_div_of_le two_pos hpow
    have hpos_nb : 0 < (S.N (k - 2)) ^ (-β) := Real.rpow_pos_of_pos (S.pos (k - 2)) _
    linarith [mul_le_mul_of_nonneg_right hinv_le hpos_nb.le]
  have hC2_ratio2 : ∀ k > k₀,
      2 * ((S.N (k - 1)) ^ β * obukhovCutoffScale S β k) ≤
        (S.N k) ^ β * obukhovCutoffScale S β (k + 1) := by
    intro k hk
    have hk2 : 2 ≤ k := by omega
    have hpk1 := haScale_prod (k + 1) (by omega)
    have hsub1 : (k + 1) - 1 = k := by omega
    have hsub2 : (k + 1) - 2 = (k - 2) + 1 := by omega
    rw [hsub1, hsub2] at hpk1
    rw [haScale_prod k hk2, hpk1, doubleExpScale_succ_rpow_eq hN₀ hb (β * (b - 1)) (k - 2)]
    have hkm2 : m₂' ≤ k - 2 := by
      have h1 : m₂' + 2 ≤ max (m₂' + 2) (max m₃ (m₄ + 1)) := le_max_left _ _
      have h2 : m₂' + 2 ≤ k₀ :=
        le_trans h1 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      omega
    have hpow := hm₂' (k - 2) hkm2
    have hsplit : (S.N (k - 2)) ^ (b * (β * (b - 1))) =
        (S.N (k - 2)) ^ (β * (b - 1) ^ 2) * (S.N (k - 2)) ^ (β * (b - 1)) := by
      rw [← Real.rpow_add (S.pos (k - 2))]; congr 1; ring
    rw [hsplit]
    have hpos_base : 0 < (S.N (k - 2)) ^ (β * (b - 1)) := Real.rpow_pos_of_pos (S.pos (k - 2)) _
    linarith [mul_le_mul_of_nonneg_right hpow hpos_base.le]
  have hC3_ampA : ∀ k > k₀, obukhovDrainAmpA S α β k ≤ ((1 : ℝ) / 8) * (S.N k) ^ β := by
    intro k hk
    have hkm3 : m₃ ≤ k := by
      have h1 : m₃ ≤ max m₃ (m₄ + 1) := le_max_left _ _
      have h2 : m₃ ≤ k₀ := le_trans h1
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      omega
    have hpow := hm₃ k hkm3
    have hdelta_eq : obukhovDelta S α k * (S.N (k + 1)) ^ (2 * β) =
        (S.N k) ^ (2 * β) * (S.N k) ^ (-(2 * (b - 1) * (α - β))) := by
      unfold obukhovDelta
      rw [Real.div_rpow (S.pos k).le (S.pos (k + 1)).le (2 * α),
        doubleExpScale_succ_rpow_eq hN₀ hb (2 * α) k,
        doubleExpScale_succ_rpow_eq hN₀ hb (2 * β) k,
        div_eq_mul_inv, ← Real.rpow_neg (S.pos k).le,
        ← Real.rpow_add (S.pos k), ← Real.rpow_add (S.pos k),
        ← Real.rpow_add (S.pos k)]
      congr 1; ring
    unfold obukhovDrainAmpA
    rw [mul_assoc 72, hdelta_eq]
    have hdiv_eq :
        72 * ((S.N k) ^ (2 * β) * (S.N k) ^ (-(2 * (b - 1) * (α - β)))) / (S.N k) ^ β =
        72 * (S.N k) ^ (-(2 * (b - 1) * (α - β))) * (S.N k) ^ β := by
      have h2b : (S.N k) ^ (2 * β) = (S.N k) ^ β * (S.N k) ^ β := by
        rw [← Real.rpow_add (S.pos k)]; congr 1; ring
      have hpos : (S.N k) ^ β ≠ 0 := (Real.rpow_pos_of_pos (S.pos k) β).ne'
      rw [h2b]; field_simp [hpos]
    rw [hdiv_eq]
    have hinv_le : 72 * (S.N k) ^ (-(2 * (b - 1) * (α - β))) ≤ (1 : ℝ) / 8 := by
      rw [Real.rpow_neg (S.pos k).le]
      have hpos : 0 < (S.N k) ^ (2 * (b - 1) * (α - β)) := Real.rpow_pos_of_pos (S.pos k) _
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      linarith
    exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_pos_of_pos (S.pos k) β).le
  have hC4_ampB : ∀ k > k₀,
      obukhovDrainAmpB S α β k ≤ ((1 : ℝ) / 4) * (S.N k) ^ β *
        Real.exp (-((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * obukhovCutoffScale S β k) := by
    intro k hk
    have hkm4 : m₄ ≤ k - 1 := by
      have h1 : m₄ + 1 ≤ max m₃ (m₄ + 1) := le_max_right _ _
      have h2 : m₄ + 1 ≤ k₀ := le_trans h1
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      omega
    have hexp_m4 := hm₄ (k - 1) hkm4
    have hk_eq : (k - 1) + 1 = k := by omega
    rw [hk_eq] at hexp_m4
    have h9_le : 9 * obukhovDelta S α k * (S.N (k + 1)) ^ (2 * β) ≤
        ((1 : ℝ) / 4) * (S.N k) ^ β * (S.N k) ^ β := by
      have hA := hC3_ampA k hk
      have hpos : 0 < (S.N k) ^ β := Real.rpow_pos_of_pos (S.pos k) β
      have hrel : 9 * obukhovDelta S α k * (S.N (k + 1)) ^ (2 * β) =
          ((1 : ℝ) / 8) * obukhovDrainAmpA S α β k * (S.N k) ^ β := by
        unfold obukhovDrainAmpA; field_simp [hpos.ne']; ring
      rw [hrel]
      nlinarith [mul_le_mul_of_nonneg_right hA hpos.le]
    have hdiff_exp :
        ((1 : ℝ) / 192) * (S.N (k - 1)) ^ (β * (b - 1)) ≤
          ((1 : ℝ) / 16) * ((S.N k) ^ β * obukhovCutoffScale S β (k + 1) -
            (S.N (k - 1)) ^ β * obukhovCutoffScale S β k) := by
      have hr2 := hC2_ratio2 k hk
      have hprod_k1 := haScale_prod (k + 1) (by omega)
      have hsub1 : (k + 1) - 1 = k := by omega
      have hsub2 : (k + 1) - 2 = k - 1 := by omega
      rw [hsub1, hsub2] at hprod_k1
      linarith
    have hexp_ratio :
        (S.N k) ^ β * Real.exp (-((1 : ℝ) / 16) * (S.N k) ^ β * obukhovCutoffScale S β (k + 1)) ≤
          Real.exp (-((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * obukhovCutoffScale S β k) := by
      have h1 :
          Real.exp (-((1 : ℝ) / 16) * (S.N k) ^ β * obukhovCutoffScale S β (k + 1)) ≤
            Real.exp (-((1 : ℝ) / 192) * (S.N (k - 1)) ^ (β * (b - 1))) *
              Real.exp (-((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * obukhovCutoffScale S β k) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        linarith
      calc (S.N k) ^ β *
              Real.exp (-((1 : ℝ) / 16) * (S.N k) ^ β * obukhovCutoffScale S β (k + 1))
          ≤ (S.N k) ^ β * (Real.exp (-((1 : ℝ) / 192) * (S.N (k - 1)) ^ (β * (b - 1))) *
              Real.exp (-((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * obukhovCutoffScale S β k)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (S.pos k) β).le
        _ = ((S.N k) ^ β * Real.exp (-((1 : ℝ) / 192) * (S.N (k - 1)) ^ (β * (b - 1)))) *
              Real.exp (-((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * obukhovCutoffScale S β k) := by ring
        _ ≤ 1 * Real.exp (-((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * obukhovCutoffScale S β k) :=
            mul_le_mul_of_nonneg_right hexp_m4 (Real.exp_pos _).le
        _ = Real.exp (-((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * obukhovCutoffScale S β k) := one_mul _
    unfold obukhovDrainAmpB
    calc 9 * obukhovDelta S α k * (S.N (k + 1)) ^ (2 * β) *
            Real.exp (-((1 : ℝ) / 16) * (S.N k) ^ β * obukhovCutoffScale S β (k + 1))
        ≤ (((1 : ℝ) / 4) * (S.N k) ^ β * (S.N k) ^ β) *
            Real.exp (-((1 : ℝ) / 16) * (S.N k) ^ β * obukhovCutoffScale S β (k + 1)) :=
          mul_le_mul_of_nonneg_right h9_le (Real.exp_pos _).le
      _ = ((1 : ℝ) / 4) * (S.N k) ^ β *
            ((S.N k) ^ β *
              Real.exp (-((1 : ℝ) / 16) * (S.N k) ^ β * obukhovCutoffScale S β (k + 1))) := by ring
      _ ≤ ((1 : ℝ) / 4) * (S.N k) ^ β *
            Real.exp (-((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * obukhovCutoffScale S β k) :=
          mul_le_mul_of_nonneg_left hexp_ratio
            (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (S.pos k) β).le)
  exact ⟨k₀, hk₀_ge3, hC1_visc, hC2_aScale, hC2_ratio2, hC3_ampA, hC4_ampB⟩

noncomputable def obukhovLowSlope (S : ScaleSequence) (ν α β : ℝ) (k₀ : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (k₀ + 1),
    (3 * ν * (S.N j) ^ 2 * (S.N j) ^ β +
      9 * (S.N (j - 1)) ^ β * (S.N j) ^ β +
      9 * obukhovDelta S α j * (S.N (j + 1)) ^ (2 * β))

noncomputable def obukhovBlowupHorizon (S : ScaleSequence) (ν α β : ℝ) (k₀ : ℕ) : ℝ :=
  min 1 ((S.N 0) ^ β / (4 * obukhovLowSlope S ν α β k₀))

theorem obukhovBarrier_envelope_and_box
    (S : ScaleSequence) {ν α β : ℝ} {k₀ : ℕ}
    (hν : 0 < ν) (hβ_pos : 0 < β)
    (hC2_aScale : ∀ k > k₀,
      obukhovCutoffScale S β (k + 1) ≤ ((1 : ℝ) / 2) * obukhovCutoffScale S β k)
    (hC2_ratio2 : ∀ k > k₀,
      2 * ((S.N (k - 1)) ^ β * obukhovCutoffScale S β k) ≤
        (S.N k) ^ β * obukhovCutoffScale S β (k + 1))
    (hC3_ampA : ∀ k > k₀, obukhovDrainAmpA S α β k ≤ ((1 : ℝ) / 8) * (S.N k) ^ β)
    (hC4_ampB : ∀ k > k₀,
      obukhovDrainAmpB S α β k ≤ ((1 : ℝ) / 4) * (S.N k) ^ β *
        Real.exp (-((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * obukhovCutoffScale S β k)) :
    let M_low := obukhovLowSlope S ν α β k₀
    let T₀ := obukhovBlowupHorizon S ν α β k₀
    0 < M_low ∧
    0 < T₀ ∧
    (∀ k : ℕ, M_low * T₀ ≤ ((1 : ℝ) / 4) * (S.N k) ^ β) ∧
    (∀ k > k₀, ∀ t ∈ Set.Icc (-T₀) 0,
      ((7 : ℝ) / 4) * (S.N k) ^ β *
          Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
            smoothCutoffSpline (obukhovCutoffScale S β k) t) ≤
        obukhovBarrierZeta S α β M_low k₀ t k ∧
      obukhovBarrierZeta S α β M_low k₀ t k ≤
        3 * (S.N k) ^ β *
          Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
            smoothCutoffSpline (obukhovCutoffScale S β k) t)) ∧
    (∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ,
      obukhovBarrierZeta S α β M_low k₀ t k ≤ 3 * (S.N k) ^ β) ∧
    (∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ,
      0 ≤ obukhovBarrierEta S β M_low k₀ t k ∧
        obukhovBarrierEta S β M_low k₀ t k ≤ obukhovBarrierZeta S α β M_low k₀ t k) ∧
    (∀ k : ℕ,
      obukhovBarrierEta S β M_low k₀ 0 k ≤ (S.N k) ^ β ∧
        (S.N k) ^ β ≤ obukhovBarrierZeta S α β M_low k₀ 0 k) := by
  intro M_low T₀
  have hM_low_pos : 0 < M_low := by
    dsimp [M_low, obukhovLowSlope]
    have : 0 ≤ ∑ j ∈ Finset.range (k₀ + 1),
        (3 * ν * (S.N j) ^ 2 * (S.N j) ^ β +
          9 * (S.N (j - 1)) ^ β * (S.N j) ^ β +
          9 * obukhovDelta S α j * (S.N (j + 1)) ^ (2 * β)) :=
      Finset.sum_nonneg fun j _ => by
        have := (S.pos j).le; have := (obukhovDelta_pos S α j).le
        have := (Real.rpow_pos_of_pos (S.pos j) β).le
        have := (Real.rpow_pos_of_pos (S.pos (j - 1)) β).le
        have := (Real.rpow_pos_of_pos (S.pos (j + 1)) (2 * β)).le
        positivity
    linarith
  have hT₀_pos : 0 < T₀ :=
    lt_min zero_lt_one (div_pos (Real.rpow_pos_of_pos (S.pos 0) β)
      (mul_pos (by norm_num) hM_low_pos))
  have hT₀_le_one : T₀ ≤ 1 := min_le_left _ _
  have hM_low_T₀ : ∀ k : ℕ, M_low * T₀ ≤ ((1 : ℝ) / 4) * (S.N k) ^ β := by
    intro k
    have h1 : T₀ ≤ (S.N 0) ^ β / (4 * M_low) := min_le_right _ _
    have h2 : M_low * T₀ ≤ ((1 : ℝ) / 4) * (S.N 0) ^ β := by
      have hm := mul_le_mul_of_nonneg_left h1 hM_low_pos.le
      have hdiv : M_low * ((S.N 0) ^ β / (4 * M_low)) = ((1 : ℝ) / 4) * (S.N 0) ^ β := by
        field_simp [hM_low_pos.ne']
      linarith
    have hN0_le : (S.N 0) ^ β ≤ (S.N k) ^ β := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact le_rfl
      · exact Real.rpow_le_rpow (S.pos 0).le (S.strictMono hk_pos).le hβ_pos.le
    linarith
  -- Step 3: Two-sided envelope on obukhovBarrierZeta for k > k₀ and t ∈ [-T₀, 0]
  have hampA_exp_le : ∀ k > k₀, ∀ t ≤ 0,
      obukhovDrainAmpA S α β k *
        Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
          smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) ≤
      ((1 : ℝ) / 4) * (S.N k) ^ β *
        Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
          smoothCutoffSpline (obukhovCutoffScale S β k) t) := by
    intro k hk t ht
    have hA_le := hC3_ampA k hk
    rcases le_or_gt (-obukhovCutoffScale S β (k + 1)) t with hge | hlt
    · have ha_half : -obukhovCutoffScale S β k / 2 ≤ t := by
        have := hC2_aScale k hk; linarith
      have hψk_eq : smoothCutoffSpline (obukhovCutoffScale S β k) t = t :=
        smoothCutoffSpline_eq_id_on_upper (obukhovCutoffScale_pos S β k) ha_half ht
      have hprod_16 : (S.N (k - 1)) ^ β * obukhovCutoffScale S β (k + 1) = (1 : ℝ) / 6 := by
        unfold obukhovCutoffScale
        have hk_sub : k + 1 - 2 = k - 1 := by omega
        rw [hk_sub, Real.rpow_neg (S.pos (k - 1)).le]
        have hpos : (S.N (k - 1)) ^ β ≠ 0 := (Real.rpow_pos_of_pos (S.pos (k - 1)) β).ne'
        field_simp [hpos]
      have hexp_ge_half :
          ((1 : ℝ) / 2) ≤
            Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
              smoothCutoffSpline (obukhovCutoffScale S β k) t) := by
        rw [hψk_eq]
        have h1 : -((1 : ℝ) / 2) ≤ ((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * t := by
          have hpos : 0 < (S.N (k - 1)) ^ β := Real.rpow_pos_of_pos (S.pos (k - 1)) β
          have hm := mul_le_mul_of_nonneg_left hge
            (by positivity : (0 : ℝ) ≤ (1 / 16) * (S.N (k - 1)) ^ β)
          linarith
        have h2 : ((1 : ℝ) / 2) ≤ Real.exp (-((1 : ℝ) / 2)) := by
          linarith [Real.add_one_le_exp (-((1 : ℝ) / 2))]
        exact le_trans h2 (Real.exp_le_exp.mpr h1)
      have hexp_k1_le1 :
          Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
            smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos
          (by have := (Real.rpow_pos_of_pos (S.pos k) β).le; positivity)
          (smoothCutoffSpline_nonpos_of_nonpos _ ht)
      calc obukhovDrainAmpA S α β k *
              Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
                smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t)
          ≤ obukhovDrainAmpA S α β k * 1 :=
            mul_le_mul_of_nonneg_left hexp_k1_le1 (obukhovDrainAmpA_pos S α β k).le
        _ ≤ ((1 : ℝ) / 8) * (S.N k) ^ β := by rw [mul_one]; exact hA_le
        _ = ((1 : ℝ) / 4) * (S.N k) ^ β * ((1 : ℝ) / 2) := by ring
        _ ≤ ((1 : ℝ) / 4) * (S.N k) ^ β *
              Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
                smoothCutoffSpline (obukhovCutoffScale S β k) t) :=
            mul_le_mul_of_nonneg_left hexp_ge_half
              (by have := (Real.rpow_pos_of_pos (S.pos k) β).le; positivity)
    · have hψk1_le :
          smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t ≤
            -obukhovCutoffScale S β (k + 1) / 2 := by
        have hm := smoothCutoffSpline_le_max (obukhovCutoffScale_pos S β (k + 1)) ht
        have hmax : max t (-obukhovCutoffScale S β (k + 1) / 2) =
            -obukhovCutoffScale S β (k + 1) / 2 :=
          max_eq_right (by linarith [obukhovCutoffScale_pos S β (k + 1)])
        rwa [hmax] at hm
      have hψk_ge : -obukhovCutoffScale S β k ≤
          smoothCutoffSpline (obukhovCutoffScale S β k) t :=
        le_trans (le_max_right _ _)
          (max_le_smoothCutoffSpline (obukhovCutoffScale_pos S β k) ht)
      have hexp_le :
          Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
              smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) ≤
            Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
              smoothCutoffSpline (obukhovCutoffScale S β k) t) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul_of_nonneg_left hψk1_le
          (by have := (Real.rpow_pos_of_pos (S.pos k) β).le; positivity :
            (0 : ℝ) ≤ ((1 : ℝ) / 8) * (S.N k) ^ β)
        have h2 := mul_le_mul_of_nonneg_left hψk_ge
          (by have := (Real.rpow_pos_of_pos (S.pos (k - 1)) β).le; positivity :
            (0 : ℝ) ≤ ((1 : ℝ) / 16) * (S.N (k - 1)) ^ β)
        have hr2 := hC2_ratio2 k hk
        have := mul_pos (Real.rpow_pos_of_pos (S.pos (k - 1)) β) (obukhovCutoffScale_pos S β k)
        linarith
      calc obukhovDrainAmpA S α β k *
              Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
                smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t)
          ≤ (((1 : ℝ) / 8) * (S.N k) ^ β) *
              Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
                smoothCutoffSpline (obukhovCutoffScale S β k) t) :=
            mul_le_mul hA_le hexp_le (Real.exp_pos _).le
              (by have := (Real.rpow_pos_of_pos (S.pos k) β).le; positivity)
        _ ≤ ((1 : ℝ) / 4) * (S.N k) ^ β *
              Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
                smoothCutoffSpline (obukhovCutoffScale S β k) t) := by
            have := mul_pos (Real.rpow_pos_of_pos (S.pos k) β) (Real.exp_pos
              (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
                smoothCutoffSpline (obukhovCutoffScale S β k) t))
            linarith
  have hζ_high_bounds : ∀ k > k₀, ∀ t ∈ Set.Icc (-T₀) 0,
      ((7 : ℝ) / 4) * (S.N k) ^ β *
          Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
            smoothCutoffSpline (obukhovCutoffScale S β k) t) ≤
        obukhovBarrierZeta S α β M_low k₀ t k ∧
      obukhovBarrierZeta S α β M_low k₀ t k ≤
        3 * (S.N k) ^ β *
          Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
            smoothCutoffSpline (obukhovCutoffScale S β k) t) := by
    intro k hk t ht
    have hnot : ¬ k ≤ k₀ := not_le.mpr hk
    unfold obukhovBarrierZeta; simp only [hnot, ↓reduceIte]
    have hA_term := hampA_exp_le k hk t ht.2
    have hBt_nn : 0 ≤ -(obukhovDrainAmpB S α β k * t) := by
      have := obukhovDrainAmpB_pos S α β k; nlinarith [ht.2]
    have hBt_le : -(obukhovDrainAmpB S α β k * t) ≤ ((1 : ℝ) / 4) * (S.N k) ^ β *
        Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
          smoothCutoffSpline (obukhovCutoffScale S β k) t) := by
      have ht_le1 : -t ≤ 1 := by linarith [ht.1, hT₀_le_one]
      have h1 : -(obukhovDrainAmpB S α β k * t) ≤ obukhovDrainAmpB S α β k := by
        have := (obukhovDrainAmpB_pos S α β k).le; nlinarith
      have hB := hC4_ampB k hk
      have hψ_ge : -obukhovCutoffScale S β k ≤
          smoothCutoffSpline (obukhovCutoffScale S β k) t :=
        le_trans (le_max_right _ _)
          (max_le_smoothCutoffSpline (obukhovCutoffScale_pos S β k) ht.2)
      have hexp_ge :
          Real.exp (-((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * obukhovCutoffScale S β k) ≤
            Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
              smoothCutoffSpline (obukhovCutoffScale S β k) t) := by
        refine Real.exp_le_exp.mpr ?_
        have hpos : 0 ≤ ((1 : ℝ) / 16) * (S.N (k - 1)) ^ β := by
          have := (Real.rpow_pos_of_pos (S.pos (k - 1)) β).le; positivity
        have := mul_le_mul_of_nonneg_left hψ_ge hpos
        linarith
      exact le_trans h1 (le_trans hB
        (mul_le_mul_of_nonneg_left hexp_ge
          (by have := (Real.rpow_pos_of_pos (S.pos k) β).le; positivity)))
    have hA_nn : 0 ≤ obukhovDrainAmpA S α β k *
        Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
          smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) :=
      mul_nonneg (obukhovDrainAmpA_pos S α β k).le (Real.exp_pos _).le
    have hpos_main : 0 < (S.N k) ^ β *
        Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
          smoothCutoffSpline (obukhovCutoffScale S β k) t) :=
      mul_pos (Real.rpow_pos_of_pos (S.pos k) β) (Real.exp_pos _)
    constructor <;> linarith
  have hζ_le_3N : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ,
      obukhovBarrierZeta S α β M_low k₀ t k ≤ 3 * (S.N k) ^ β := by
    intro t ht k
    by_cases hk : k ≤ k₀
    · unfold obukhovBarrierZeta; simp only [hk, ↓reduceIte]
      have hMT := hM_low_T₀ k
      have hpos : 0 < (S.N k) ^ β := Real.rpow_pos_of_pos (S.pos k) β
      have : -M_low * t ≤ M_low * T₀ := by nlinarith [ht.1, hM_low_pos]
      linarith
    · have hk_gt : k₀ < k := Nat.lt_of_not_ge hk
      have hhi := (hζ_high_bounds k hk_gt t ht).2
      have hexp_le1 :
          Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
            smoothCutoffSpline (obukhovCutoffScale S β k) t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos
          (by have := (Real.rpow_pos_of_pos (S.pos (k - 1)) β).le; positivity)
          (smoothCutoffSpline_nonpos_of_nonpos _ ht.2)
      calc obukhovBarrierZeta S α β M_low k₀ t k
          ≤ 3 * (S.N k) ^ β *
              Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
                smoothCutoffSpline (obukhovCutoffScale S β k) t) := hhi
        _ ≤ 3 * (S.N k) ^ β * 1 :=
            mul_le_mul_of_nonneg_left hexp_le1
              (by have := (Real.rpow_pos_of_pos (S.pos k) β).le; positivity)
        _ = 3 * (S.N k) ^ β := mul_one _
  have hbox : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ,
      0 ≤ obukhovBarrierEta S β M_low k₀ t k ∧
        obukhovBarrierEta S β M_low k₀ t k ≤ obukhovBarrierZeta S α β M_low k₀ t k := by
    intro t ht k
    by_cases hk : k ≤ k₀
    · unfold obukhovBarrierEta obukhovBarrierZeta; simp only [hk, ↓reduceIte]
      have hMT := hM_low_T₀ k
      have hpos : 0 < (S.N k) ^ β := Real.rpow_pos_of_pos (S.pos k) β
      have h1 : -M_low * T₀ ≤ M_low * t := by nlinarith [ht.1, hM_low_pos]
      have h2 : M_low * t ≤ 0 := by nlinarith [ht.2, hM_low_pos]
      exact ⟨by linarith, by linarith⟩
    · have hk_gt : k₀ < k := Nat.lt_of_not_ge hk
      have hlo := (hζ_high_bounds k hk_gt t ht).1
      unfold obukhovBarrierEta; simp only [hk, ↓reduceIte]
      have hη_pos : 0 ≤ ((1 : ℝ) / 2) * (S.N k) ^ β * Real.exp (3 * (S.N (k - 1)) ^ β * t) := by
        have := (Real.rpow_pos_of_pos (S.pos k) β).le
        have := (Real.exp_pos (3 * (S.N (k - 1)) ^ β * t)).le
        positivity
      refine ⟨hη_pos, ?_⟩
      have ht_le_ψ : t ≤ smoothCutoffSpline (obukhovCutoffScale S β k) t :=
        le_trans (le_max_left _ _)
          (max_le_smoothCutoffSpline (obukhovCutoffScale_pos S β k) ht.2)
      have hexp_cmp :
          Real.exp (3 * (S.N (k - 1)) ^ β * t) ≤
            Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
              smoothCutoffSpline (obukhovCutoffScale S β k) t) := by
        refine Real.exp_le_exp.mpr ?_
        have hpos : 0 < (S.N (k - 1)) ^ β := Real.rpow_pos_of_pos (S.pos (k - 1)) β
        have h1 : 3 * (S.N (k - 1)) ^ β * t ≤ ((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * t := by
          nlinarith [ht.2]
        have h2 : ((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * t ≤
            ((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
              smoothCutoffSpline (obukhovCutoffScale S β k) t :=
          mul_le_mul_of_nonneg_left ht_le_ψ (by positivity)
        linarith
      have hcmp2 :
          ((1 : ℝ) / 2) * (S.N k) ^ β * Real.exp (3 * (S.N (k - 1)) ^ β * t) ≤
            ((7 : ℝ) / 4) * (S.N k) ^ β *
              Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
                smoothCutoffSpline (obukhovCutoffScale S β k) t) := by
        have hposN : 0 < (S.N k) ^ β := Real.rpow_pos_of_pos (S.pos k) β
        calc ((1 : ℝ) / 2) * (S.N k) ^ β * Real.exp (3 * (S.N (k - 1)) ^ β * t)
            ≤ ((1 : ℝ) / 2) * (S.N k) ^ β *
                Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
                  smoothCutoffSpline (obukhovCutoffScale S β k) t) :=
              mul_le_mul_of_nonneg_left hexp_cmp (by positivity)
          _ ≤ ((7 : ℝ) / 4) * (S.N k) ^ β *
                Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
                  smoothCutoffSpline (obukhovCutoffScale S β k) t) := by
              have := mul_pos hposN (Real.exp_pos
                (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
                  smoothCutoffSpline (obukhovCutoffScale S β k) t))
              linarith
      exact le_trans hcmp2 hlo
  let x_term : ℕ → ℝ := fun k => (S.N k) ^ β
  have hterm : ∀ k : ℕ,
      obukhovBarrierEta S β M_low k₀ 0 k ≤ x_term k ∧
        x_term k ≤ obukhovBarrierZeta S α β M_low k₀ 0 k := by
    intro k
    by_cases hk : k ≤ k₀
    · unfold obukhovBarrierEta obukhovBarrierZeta; dsimp [x_term]; simp [hk]
    · have hk_gt : k₀ < k := Nat.lt_of_not_ge hk
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-T₀) 0 := ⟨by linarith, le_rfl⟩
      have hlo := (hζ_high_bounds k hk_gt 0 h0_mem).1
      rw [smoothCutoffSpline_zero, mul_zero, Real.exp_zero, mul_one] at hlo
      unfold obukhovBarrierEta; dsimp [x_term]
      simp only [hk, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
      have hpos : 0 < (S.N k) ^ β := Real.rpow_pos_of_pos (S.pos k) β
      exact ⟨by linarith, by linarith⟩
  exact ⟨hM_low_pos, hT₀_pos, hM_low_T₀, hζ_high_bounds, hζ_le_3N, hbox, hterm⟩

theorem obukhovBarrier_nagumo_upper_and_lower
    (S : ScaleSequence) {ν α β M_low T₀ : ℝ} {k₀ : ℕ}
    (hν : 0 < ν) (hM_low_def : M_low = obukhovLowSlope S ν α β k₀)
    (hM_low_pos : 0 < M_low)
    (hM_low_T₀ : ∀ k : ℕ, M_low * T₀ ≤ ((1 : ℝ) / 4) * (S.N k) ^ β)
    (hC1_visc : ∀ k > k₀, ν * (S.N k) ^ 2 ≤ ((1 : ℝ) / 8) * (S.N (k - 1)) ^ β)
    (hζ_high_bounds : ∀ k > k₀, ∀ t ∈ Set.Icc (-T₀) 0,
      ((7 : ℝ) / 4) * (S.N k) ^ β *
          Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
            smoothCutoffSpline (obukhovCutoffScale S β k) t) ≤
        obukhovBarrierZeta S α β M_low k₀ t k ∧
      obukhovBarrierZeta S α β M_low k₀ t k ≤
        3 * (S.N k) ^ β *
          Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
            smoothCutoffSpline (obukhovCutoffScale S β k) t))
    (hζ_le_3N : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ,
      obukhovBarrierZeta S α β M_low k₀ t k ≤ 3 * (S.N k) ^ β)
    (hbox : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ,
      0 ≤ obukhovBarrierEta S β M_low k₀ t k ∧
        obukhovBarrierEta S β M_low k₀ t k ≤ obukhovBarrierZeta S α β M_low k₀ t k) :
    (∀ K ≥ k₀ + 1, ∀ t ∈ Set.Icc (-T₀) 0, ∀ y : ℕ → ℝ,
      (∀ j ≤ K, obukhovBarrierEta S β M_low k₀ t j ≤ y j ∧
        y j ≤ obukhovBarrierZeta S α β M_low k₀ t j) →
      ∀ k ≤ K, y k = obukhovBarrierZeta S α β M_low k₀ t k →
        obukhovBarrierZetaDeriv S α β M_low k₀ t k ≤
          obukhovRescaledRHS S ν α K (obukhovBarrierRho S β k₀ t) y (fun _ => 0) k) ∧
    (∀ K ≥ k₀ + 1, ∀ t ∈ Set.Icc (-T₀) 0, ∀ y : ℕ → ℝ,
      (∀ j ≤ K, obukhovBarrierEta S β M_low k₀ t j ≤ y j ∧
        y j ≤ obukhovBarrierZeta S α β M_low k₀ t j) →
      ∀ k ≤ K, y k = obukhovBarrierEta S β M_low k₀ t k →
        obukhovRescaledRHS S ν α K (obukhovBarrierRho S β k₀ t) y (fun _ => 0) k ≤
          obukhovBarrierEtaDeriv S β M_low k₀ t k) := by
  -- Low-mode bound |obukhovRescaledRHS| ≤ M_low on the box for k ≤ k₀
  have hlow_rhs_abs : ∀ (K : ℕ) (t : ℝ), t ∈ Set.Icc (-T₀) 0 → ∀ y : ℕ → ℝ,
      (∀ j ≤ K, obukhovBarrierEta S β M_low k₀ t j ≤ y j ∧
        y j ≤ obukhovBarrierZeta S α β M_low k₀ t j) →
      ∀ k ≤ K, k ≤ k₀ →
        |obukhovRescaledRHS S ν α K (obukhovBarrierRho S β k₀ t) y (fun _ => 0) k| ≤ M_low := by
    intro K t ht y hy k hkK hk0
    unfold obukhovRescaledRHS
    rw [add_zero]
    have hρ1 : obukhovBarrierRho S β k₀ t k = 1 := by
      unfold obukhovBarrierRho; simp [hk0]
    rw [hρ1]
    have hy_bdd : ∀ j ≤ K, 0 ≤ y j ∧ y j ≤ 3 * (S.N j) ^ β := fun j hj =>
      ⟨le_trans (hbox t ht j).1 (hy j hj).1, le_trans (hy j hj).2 (hζ_le_3N t ht j)⟩
    have h1 : |-ν * 1 * (S.N k) ^ 2 * y k| ≤ 3 * ν * (S.N k) ^ 2 * (S.N k) ^ β := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hν, abs_one,
        abs_of_nonneg (sq_nonneg (S.N k)), abs_of_nonneg (hy_bdd k hkK).1]
      have := mul_le_mul_of_nonneg_left (hy_bdd k hkK).2
        (by positivity : 0 ≤ ν * (S.N k) ^ 2)
      linarith
    have h2 : |(if k = 0 then 0 else y (k - 1) * y k)| ≤
        9 * (S.N (k - 1)) ^ β * (S.N k) ^ β := by
      split_ifs with hkz
      · rw [abs_zero]
        have := (Real.rpow_pos_of_pos (S.pos (k - 1)) β).le
        have := (Real.rpow_pos_of_pos (S.pos k) β).le
        positivity
      · have hkm : k - 1 ≤ K := by omega
        rw [abs_mul, abs_of_nonneg (hy_bdd (k - 1) hkm).1, abs_of_nonneg (hy_bdd k hkK).1]
        have hm := mul_le_mul (hy_bdd (k - 1) hkm).2 (hy_bdd k hkK).2
          (hy_bdd k hkK).1 (by have := (Real.rpow_pos_of_pos (S.pos (k - 1)) β).le; positivity)
        linarith
    have h3 : |(if k < K then obukhovDelta S α k * (y (k + 1)) ^ 2 else 0)| ≤
        9 * obukhovDelta S α k * (S.N (k + 1)) ^ (2 * β) := by
      split_ifs with hk_lt
      · have hkp : k + 1 ≤ K := hk_lt
        rw [abs_mul, abs_of_pos (obukhovDelta_pos S α k), abs_pow,
          abs_of_nonneg (hy_bdd (k + 1) hkp).1]
        have hsq : (y (k + 1)) ^ 2 ≤ 9 * (S.N (k + 1)) ^ (2 * β) := by
          have hp := pow_le_pow_left₀ (hy_bdd (k + 1) hkp).1 (hy_bdd (k + 1) hkp).2 2
          have hr : (3 * (S.N (k + 1)) ^ β) ^ 2 = 9 * (S.N (k + 1)) ^ (2 * β) := by
            rw [mul_pow, ← Real.rpow_natCast ((S.N (k + 1)) ^ β) 2,
              ← Real.rpow_mul (S.pos (k + 1)).le]
            exact congr_arg₂ (· * ·) (by norm_num) (by congr 1; push_cast; ring)
          rwa [hr] at hp
        have := mul_le_mul_of_nonneg_left hsq (obukhovDelta_pos S α k).le
        linarith
      · rw [abs_zero]
        have := (obukhovDelta_pos S α k).le
        have := (Real.rpow_pos_of_pos (S.pos (k + 1)) (2 * β)).le
        positivity
    have hterm_in_M :
        3 * ν * (S.N k) ^ 2 * (S.N k) ^ β +
          9 * (S.N (k - 1)) ^ β * (S.N k) ^ β +
          9 * obukhovDelta S α k * (S.N (k + 1)) ^ (2 * β) ≤ M_low := by
      rw [hM_low_def]; unfold obukhovLowSlope
      have hmem : k ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk0)
      have hle_sum := Finset.single_le_sum
        (f := fun j => 3 * ν * (S.N j) ^ 2 * (S.N j) ^ β +
          9 * (S.N (j - 1)) ^ β * (S.N j) ^ β +
          9 * obukhovDelta S α j * (S.N (j + 1)) ^ (2 * β))
        (fun j _ => by
          have := (S.pos j).le; have := (obukhovDelta_pos S α j).le
          have := (Real.rpow_pos_of_pos (S.pos j) β).le
          have := (Real.rpow_pos_of_pos (S.pos (j - 1)) β).le
          have := (Real.rpow_pos_of_pos (S.pos (j + 1)) (2 * β)).le
          positivity) hmem
      linarith
    set A1 := -ν * 1 * (S.N k) ^ 2 * y k
    set A2 := if k = 0 then 0 else y (k - 1) * y k
    set A3 := if k < K then obukhovDelta S α k * (y (k + 1)) ^ 2 else 0
    have hab1 := abs_sub (A1 + A2) A3
    have hab2 := abs_add_le A1 A2
    linarith
  -- High-mode lower bound on η (k - 1) during mode k's active window [-a_k, 0]
  have hη_prev_on_active : ∀ k > k₀, ∀ t ∈ Set.Icc (-T₀) 0,
      -obukhovCutoffScale S β k ≤ t →
        ((1 : ℝ) / 4) * (S.N (k - 1)) ^ β ≤ obukhovBarrierEta S β M_low k₀ t (k - 1) := by
    intro k hk t ht hact
    by_cases hkm_le : k - 1 ≤ k₀
    · unfold obukhovBarrierEta; simp only [hkm_le, ↓reduceIte]
      have hMT := hM_low_T₀ (k - 1)
      have hpos : 0 < (S.N (k - 1)) ^ β := Real.rpow_pos_of_pos (S.pos (k - 1)) β
      have : -M_low * T₀ ≤ M_low * t := by nlinarith [ht.1, hM_low_pos]
      linarith
    · unfold obukhovBarrierEta; simp only [hkm_le, ↓reduceIte]
      have hexp_ge_half : ((1 : ℝ) / 2) ≤ Real.exp (3 * (S.N (k - 1 - 1)) ^ β * t) := by
        have hk1_sub : k - 1 - 1 = k - 2 := by omega
        rw [hk1_sub]
        have hprod : 3 * (S.N (k - 2)) ^ β * (-obukhovCutoffScale S β k) = -((1 : ℝ) / 2) := by
          unfold obukhovCutoffScale
          rw [Real.rpow_neg (S.pos (k - 2)).le]
          have hpos : (S.N (k - 2)) ^ β ≠ 0 := (Real.rpow_pos_of_pos (S.pos (k - 2)) β).ne'
          field_simp [hpos]
          try ring
        have h1 : -((1 : ℝ) / 2) ≤ 3 * (S.N (k - 2)) ^ β * t := by
          rw [← hprod]
          exact mul_le_mul_of_nonneg_left hact
            (by have := (Real.rpow_pos_of_pos (S.pos (k - 2)) β).le; positivity)
        have h2 : ((1 : ℝ) / 2) ≤ Real.exp (-((1 : ℝ) / 2)) := by
          linarith [Real.add_one_le_exp (-((1 : ℝ) / 2))]
        exact le_trans h2 (Real.exp_le_exp.mpr h1)
      have hpos : 0 < (S.N (k - 1)) ^ β := Real.rpow_pos_of_pos (S.pos (k - 1)) β
      nlinarith [mul_le_mul_of_nonneg_left hexp_ge_half
        (by positivity : (0 : ℝ) ≤ (1 / 2) * (S.N (k - 1)) ^ β)]
  -- Verify upper and lower backward Nagumo boundary inequalities for every K ≥ k₀ + 1
  have hupper_bdy : ∀ K ≥ k₀ + 1, ∀ t ∈ Set.Icc (-T₀) 0, ∀ y : ℕ → ℝ,
      (∀ j ≤ K, obukhovBarrierEta S β M_low k₀ t j ≤ y j ∧
        y j ≤ obukhovBarrierZeta S α β M_low k₀ t j) →
      ∀ k ≤ K, y k = obukhovBarrierZeta S α β M_low k₀ t k →
        obukhovBarrierZetaDeriv S α β M_low k₀ t k ≤
          obukhovRescaledRHS S ν α K (obukhovBarrierRho S β k₀ t) y (fun _ => 0) k := by
    intro K _ t ht y hy k hkK hyk
    by_cases hk0 : k ≤ k₀
    · have habs := hlow_rhs_abs K t ht y hy k hkK hk0
      unfold obukhovBarrierZetaDeriv; simp only [hk0, ↓reduceIte]
      linarith [(abs_le.mp habs).1]
    · have hk_gt : k₀ < k := Nat.lt_of_not_ge hk0
      have hk_ne0 : k ≠ 0 := by omega
      have hkm_le : k - 1 ≤ K := by omega
      unfold obukhovRescaledRHS obukhovBarrierRho obukhovBarrierZetaDeriv
      simp only [hk_ne0, hk0, ↓reduceIte, add_zero]
      rw [hyk]
      have hζ_nn : 0 ≤ obukhovBarrierZeta S α β M_low k₀ t k :=
        le_trans (hbox t ht k).1 (hbox t ht k).2
      have hρ_bounds := smoothCutoffRamp_bounds (obukhovCutoffScale S β k) t
      have hy_prev_ge : obukhovBarrierEta S β M_low k₀ t (k - 1) ≤ y (k - 1) :=
        (hy (k - 1) hkm_le).1
      have hη_prev_nn : 0 ≤ obukhovBarrierEta S β M_low k₀ t (k - 1) :=
        (hbox t ht (k - 1)).1
      have hstretch_visc :
          ((1 : ℝ) / 8) * (S.N (k - 1)) ^ β *
              smoothCutoffRamp (obukhovCutoffScale S β k) t *
            ((S.N k) ^ β *
              Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
                smoothCutoffSpline (obukhovCutoffScale S β k) t)) ≤
          -ν * smoothCutoffRamp (obukhovCutoffScale S β k) t * (S.N k) ^ 2 *
              obukhovBarrierZeta S α β M_low k₀ t k +
            y (k - 1) * obukhovBarrierZeta S α β M_low k₀ t k := by
        rcases le_or_gt t (-obukhovCutoffScale S β k) with h_off | h_on
        · rw [smoothCutoffRamp_eq_zero_of_le (obukhovCutoffScale_pos S β k) h_off]
          simp only [mul_zero, zero_mul, zero_add]
          exact mul_nonneg (le_trans hη_prev_nn hy_prev_ge) hζ_nn
        · have hprev := hη_prev_on_active k hk_gt t ht h_on.le
          have hvisc := hC1_visc k hk_gt
          have hgap : ((1 : ℝ) / 8) * (S.N (k - 1)) ^ β ≤ y (k - 1) - ν * (S.N k) ^ 2 := by
            linarith only [hy_prev_ge, hprev, hvisc]
          have h1 :
              smoothCutoffRamp (obukhovCutoffScale S β k) t * y (k - 1) *
                obukhovBarrierZeta S α β M_low k₀ t k ≤
              y (k - 1) * obukhovBarrierZeta S α β M_low k₀ t k := by
            have hy_nn : 0 ≤ y (k - 1) := le_trans hη_prev_nn hy_prev_ge
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ_bounds.2 hy_nn) hζ_nn
          have h2 :
              ((1 : ℝ) / 8) * (S.N (k - 1)) ^ β *
                  smoothCutoffRamp (obukhovCutoffScale S β k) t *
                  obukhovBarrierZeta S α β M_low k₀ t k ≤
                -ν * smoothCutoffRamp (obukhovCutoffScale S β k) t * (S.N k) ^ 2 *
                    obukhovBarrierZeta S α β M_low k₀ t k +
                  smoothCutoffRamp (obukhovCutoffScale S β k) t * y (k - 1) *
                    obukhovBarrierZeta S α β M_low k₀ t k := by
            have hm := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgap hρ_bounds.1) hζ_nn
            have hL :
                ((1 : ℝ) / 8) * (S.N (k - 1)) ^ β *
                    smoothCutoffRamp (obukhovCutoffScale S β k) t *
                    obukhovBarrierZeta S α β M_low k₀ t k =
                  smoothCutoffRamp (obukhovCutoffScale S β k) t *
                    (((1 : ℝ) / 8) * (S.N (k - 1)) ^ β) *
                    obukhovBarrierZeta S α β M_low k₀ t k := by ring
            have hR :
                -ν * smoothCutoffRamp (obukhovCutoffScale S β k) t * (S.N k) ^ 2 *
                    obukhovBarrierZeta S α β M_low k₀ t k +
                  smoothCutoffRamp (obukhovCutoffScale S β k) t * y (k - 1) *
                    obukhovBarrierZeta S α β M_low k₀ t k =
                  smoothCutoffRamp (obukhovCutoffScale S β k) t *
                    (y (k - 1) - ν * (S.N k) ^ 2) *
                    obukhovBarrierZeta S α β M_low k₀ t k := by ring
            rw [hL, hR]
            exact hm
          have hζ_lo := (hζ_high_bounds k hk_gt t ht).1
          have h3 :
              (S.N k) ^ β *
                Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
                  smoothCutoffSpline (obukhovCutoffScale S β k) t) ≤
              obukhovBarrierZeta S α β M_low k₀ t k := by
            have hpos := mul_pos (Real.rpow_pos_of_pos (S.pos k) β)
              (Real.exp_pos (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
                smoothCutoffSpline (obukhovCutoffScale S β k) t))
            linarith only [hζ_lo, hpos]
          have h4 := mul_le_mul_of_nonneg_left h3
            (mul_nonneg
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)
                (Real.rpow_pos_of_pos (S.pos (k - 1)) β).le)
              hρ_bounds.1)
          exact le_trans h4 (le_trans h2 (add_le_add_right h1 _))
      have hdrain :
          (if k < K then obukhovDelta S α k * (y (k + 1)) ^ 2 else 0) ≤
            ((1 : ℝ) / 8) * obukhovDrainAmpA S α β k * (S.N k) ^ β *
                smoothCutoffRamp (obukhovCutoffScale S β (k + 1)) t *
              Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
                smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) +
            obukhovDrainAmpB S α β k := by
        have hstep1 :
            (if k < K then obukhovDelta S α k * (y (k + 1)) ^ 2 else 0) ≤
              9 * obukhovDelta S α k * (S.N (k + 1)) ^ (2 * β) *
                Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
                  smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) := by
          split_ifs with hk_lt
          · have hkp : k + 1 ≤ K := hk_lt
            have hy_nn : 0 ≤ y (k + 1) := le_trans (hbox t ht (k + 1)).1 (hy (k + 1) hkp).1
            have hy_hi : y (k + 1) ≤ 3 * (S.N (k + 1)) ^ β *
                Real.exp (((1 : ℝ) / 16) * (S.N k) ^ β *
                  smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) := by
              have h1 := (hy (k + 1) hkp).2
              have h2 := (hζ_high_bounds (k + 1) (by omega) t ht).2
              have hk1_sub : k + 1 - 1 = k := by omega
              rw [hk1_sub] at h2
              exact le_trans h1 h2
            have hsq := pow_le_pow_left₀ hy_nn hy_hi 2
            have hsq_rhs :
                (3 * (S.N (k + 1)) ^ β *
                  Real.exp (((1 : ℝ) / 16) * (S.N k) ^ β *
                    smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t)) ^ 2 =
                9 * (S.N (k + 1)) ^ (2 * β) *
                  Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
                    smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) := by
              rw [mul_pow, mul_pow, ← Real.rpow_natCast ((S.N (k + 1)) ^ β) 2,
                ← Real.rpow_mul (S.pos (k + 1)).le, sq (Real.exp _), ← Real.exp_add]
              exact congr_arg₂ (· * ·)
                (congr_arg₂ (· * ·) (by norm_num) (by congr 1; push_cast; ring))
                (by congr 1; ring)
            rw [hsq_rhs] at hsq
            calc obukhovDelta S α k * (y (k + 1)) ^ 2
                ≤ obukhovDelta S α k *
                    (9 * (S.N (k + 1)) ^ (2 * β) *
                      Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
                        smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t)) :=
                  mul_le_mul_of_nonneg_left hsq (obukhovDelta_pos S α k).le
              _ = 9 * obukhovDelta S α k * (S.N (k + 1)) ^ (2 * β) *
                    Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
                      smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) := by ring
          · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (obukhovDelta_pos S α k).le)
              (Real.rpow_pos_of_pos (S.pos (k + 1)) _).le) (Real.exp_pos _).le
        refine le_trans hstep1 ?_
        rcases le_or_gt (-obukhovCutoffScale S β (k + 1) / 2) t with h_late | h_early
        · rw [smoothCutoffRamp_eq_one_of_ge (obukhovCutoffScale_pos S β (k + 1)) h_late]
          have hA_eq :
              ((1 : ℝ) / 8) * obukhovDrainAmpA S α β k * (S.N k) ^ β * 1 =
                9 * obukhovDelta S α k * (S.N (k + 1)) ^ (2 * β) := by
            unfold obukhovDrainAmpA
            have hpos : (S.N k) ^ β ≠ 0 := (Real.rpow_pos_of_pos (S.pos k) β).ne'
            field_simp [hpos]
            try ring
          rw [hA_eq]
          exact le_add_of_nonneg_right (obukhovDrainAmpB_pos S α β k).le
        · have hA_term_nn :
              0 ≤ ((1 : ℝ) / 8) * obukhovDrainAmpA S α β k * (S.N k) ^ β *
                  smoothCutoffRamp (obukhovCutoffScale S β (k + 1)) t *
                Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
                  smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) :=
            mul_nonneg
              (mul_nonneg
                (mul_nonneg
                  (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (obukhovDrainAmpA_pos S α β k).le)
                  (Real.rpow_pos_of_pos (S.pos k) β).le)
                (smoothCutoffRamp_bounds (obukhovCutoffScale S β (k + 1)) t).1)
              (Real.exp_pos _).le
          have hψ_le :
              smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t ≤
                -obukhovCutoffScale S β (k + 1) / 2 :=
            (smoothCutoffSpline_le_max (obukhovCutoffScale_pos S β (k + 1)) ht.2).trans
              (max_le h_early.le le_rfl)
          have hexp_le :
              Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
                  smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) ≤
                Real.exp (-((1 : ℝ) / 16) * (S.N k) ^ β * obukhovCutoffScale S β (k + 1)) := by
            refine Real.exp_le_exp.mpr ?_
            have hpos : 0 ≤ ((1 : ℝ) / 8) * (S.N k) ^ β :=
              mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (Real.rpow_pos_of_pos (S.pos k) β).le
            calc ((1 : ℝ) / 8) * (S.N k) ^ β *
                    smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t
                ≤ ((1 : ℝ) / 8) * (S.N k) ^ β * (-obukhovCutoffScale S β (k + 1) / 2) :=
                  mul_le_mul_of_nonneg_left hψ_le hpos
              _ = -((1 : ℝ) / 16) * (S.N k) ^ β * obukhovCutoffScale S β (k + 1) := by ring
          have hB_ge :
              9 * obukhovDelta S α k * (S.N (k + 1)) ^ (2 * β) *
                Real.exp (((1 : ℝ) / 8) * (S.N k) ^ β *
                  smoothCutoffSpline (obukhovCutoffScale S β (k + 1)) t) ≤
              obukhovDrainAmpB S α β k := by
            unfold obukhovDrainAmpB
            exact mul_le_mul_of_nonneg_left hexp_le
              (mul_nonneg (mul_nonneg (by norm_num) (obukhovDelta_pos S α k).le)
                (Real.rpow_pos_of_pos (S.pos (k + 1)) _).le)
          exact le_trans hB_ge (le_add_of_nonneg_left hA_term_nn)
      exact le_trans (le_of_eq (sub_sub _ _ _)) (sub_le_sub hstretch_visc hdrain)
  have hlower_bdy : ∀ K ≥ k₀ + 1, ∀ t ∈ Set.Icc (-T₀) 0, ∀ y : ℕ → ℝ,
      (∀ j ≤ K, obukhovBarrierEta S β M_low k₀ t j ≤ y j ∧
        y j ≤ obukhovBarrierZeta S α β M_low k₀ t j) →
      ∀ k ≤ K, y k = obukhovBarrierEta S β M_low k₀ t k →
        obukhovRescaledRHS S ν α K (obukhovBarrierRho S β k₀ t) y (fun _ => 0) k ≤
          obukhovBarrierEtaDeriv S β M_low k₀ t k := by
    intro K _ t ht y hy k hkK hyk
    by_cases hk0 : k ≤ k₀
    · have habs := hlow_rhs_abs K t ht y hy k hkK hk0
      unfold obukhovBarrierEtaDeriv; simp only [hk0, ↓reduceIte]
      exact (abs_le.mp habs).2
    · have hk_ne0 : k ≠ 0 := by omega
      have hkm_le : k - 1 ≤ K := by omega
      unfold obukhovRescaledRHS obukhovBarrierEtaDeriv
      simp only [hk_ne0, hk0, ↓reduceIte, add_zero]
      rw [hyk]
      have hη_val : obukhovBarrierEta S β M_low k₀ t k =
          ((1 : ℝ) / 2) * (S.N k) ^ β * Real.exp (3 * (S.N (k - 1)) ^ β * t) := by
        unfold obukhovBarrierEta; simp only [hk0, ↓reduceIte]
      have hη_nn : 0 ≤ obukhovBarrierEta S β M_low k₀ t k := (hbox t ht k).1
      have hvisc_nonpos :
          -ν * obukhovBarrierRho S β k₀ t k * (S.N k) ^ 2 *
              obukhovBarrierEta S β M_low k₀ t k ≤ 0 := by
        have hpos_prod :
            0 ≤ ν * obukhovBarrierRho S β k₀ t k * (S.N k) ^ 2 *
              obukhovBarrierEta S β M_low k₀ t k :=
          mul_nonneg
            (mul_nonneg (mul_nonneg hν.le (obukhovBarrierRho_bounds S β k₀ t k).1)
              (sq_nonneg (S.N k)))
            hη_nn
        linarith only [hpos_prod]
      have hdrain_nonneg : 0 ≤ (if k < K then obukhovDelta S α k * (y (k + 1)) ^ 2 else 0) := by
        split_ifs
        · exact mul_nonneg (obukhovDelta_pos S α k).le (sq_nonneg _)
        · exact le_rfl
      have hy_prev_le : y (k - 1) ≤ 3 * (S.N (k - 1)) ^ β :=
        le_trans (hy (k - 1) hkm_le).2 (hζ_le_3N t ht (k - 1))
      have hstretch_le :
          y (k - 1) * obukhovBarrierEta S β M_low k₀ t k ≤
            3 * (S.N (k - 1)) ^ β * obukhovBarrierEta S β M_low k₀ t k :=
        mul_le_mul_of_nonneg_right hy_prev_le hη_nn
      exact (sub_le_self _ hdrain_nonneg).trans
        (le_trans (add_le_of_nonpos_left hvisc_nonpos)
          (hstretch_le.trans (le_of_eq (by rw [hη_val]))))
  exact ⟨hupper_bdy, hlower_bdy⟩

/-- **SOLUTION-LEVEL INFINITE-SHELL (`K = ∞`) FORCED VISCOUS OBUKHOV BLOW-UP (`1 < b < α / 2`)**
(pure-kernel `C¹_t` formalization of the forced viscous `ν > 0` blow-up construction of Stan
Palasek, `arXiv:2605.13827v1`, May 2026, Theorem 1.3 & Proposition 3.4, using `C¹_t` cubic-spline
cutoff ramps `ρ_k`; does not treat the inviscid `ν = 0` Theorem 1.8 or `C^∞_t` time-smoothness of
`f`):
whenever `N₀ > 1`, `1 < b < α / 2`, `ν > 0`, and `s > 0`, on the double-exponential frequency scale
`S = doubleExpScale N₀ b hN₀ hb` (`N_k = N₀^(b^k)`), there exist a horizon `T₀ > 0`, a finite
kinetic-energy ceiling `E_max > 0`, a strictly positive infinite-shell velocity trajectory
`X : ℝ → ℕ → ℝ`, and an infinite-shell continuous forcing trajectory `f : ℝ → ℕ → ℝ` such that:
1. **Exact Infinite-Shell (`K = ∞`) Viscous Obukhov ODE & Strict Positivity**:
   `X` and `f` are continuous in every shell, `X_k(t) > 0` for all `t ∈ [-T₀, 0]` and `k ∈ ℕ` (in
   particular strictly positive initial data `X(-T₀) > 0`), and `X` satisfies the two-sided
   derivative identity `HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t`
   for every `t ∈ [-T₀, 0]` and every `k ∈ ℕ`.
2. **Smooth Initial Data & Pre-Blowup `𝒞^∞` Regularity**:
   `X(t) ∈ 𝒞^∞` (`InShellSmooth S (X t)`) for every `t ∈ [-T₀, 0)` (in particular `X(-T₀) ∈ 𝒞^∞`).
3. **Uniform Finite Infinite-Shell Kinetic Energy**:
   `HasInfiniteShellEnergyBound E_max (X t)` (`(1 / 2) ∑_{k=0}^K X_k(t)² ≤ E_max` for all `K ∈ ℕ`)
   holds uniformly at every `t ∈ [-T₀, 0]`.
4. **Spatial-Shell `𝒞^∞` Vanishing Forcing & Per-Mode Unforced Window Before Blow-Up**:
   `f(t) ∈ 𝒞^∞` for every `t ∈ [-T₀, 0]`, every individual shell `k ∈ ℕ` is strictly unforced
   (`f_k(t) = 0`) on an explicit neighborhood `[-δ_mode, 0]` of blow-up, and `‖f(t)‖_{𝒞^σ} → 0` as
   `t → 0⁻` across every smoothness order `σ > 0`.
5. **Finite-Time `𝒞^s` and `H^s` Blow-Up at `t = 0`**:
   `¬ InShellBesov S s (X 0)` and `∀ M : ℝ, ∃ K : ℕ, M < shellSobolevEnergy S s K (X 0)`. -/
theorem doubleExp_infinite_shell_dynamical_blowup_of_b_lt_half_alpha
    {N₀ b ν α s : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hba : b < α / 2)
    (hν : 0 < ν) (hs : 0 < s) :
    let S := doubleExpScale N₀ b hN₀ hb
    ∃ T₀ > 0, ∃ E_max > 0, ∃ X f : ℝ → ℕ → ℝ,
      (∀ k : ℕ, Continuous (fun t => X t k) ∧ Continuous (fun t => f t k)) ∧
      (∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ, 0 < X t k) ∧
      (∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k)
          (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
      (∀ t ∈ Set.Ico (-T₀) 0, InShellSmooth S (X t)) ∧
      (∀ t ∈ Set.Icc (-T₀) 0, HasInfiniteShellEnergyBound E_max (X t)) ∧
      (∀ t ∈ Set.Icc (-T₀) 0, InShellSmooth S (f t)) ∧
      (∀ k : ℕ, ∃ δ_mode > 0, ∀ t ∈ Set.Icc (-δ_mode) 0, f t k = 0) ∧
      (∀ σ > 0, ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Icc (-δ) 0, ∀ k : ℕ,
        shellBesovTerm S σ (f t) k ≤ ε) ∧
      ¬ InShellBesov S s (X 0) ∧
      (∀ M : ℝ, ∃ K : ℕ, M < shellSobolevEnergy S s K (X 0)) := by
  intro S
  have hb1 : 0 < b - 1 := by linarith
  have h2b_lt_a : 2 * b < α := by linarith
  let β : ℝ := (max (2 * b) (α - s) + α) / 2
  have hmax_lt_a : max (2 * b) (α - s) < α := max_lt h2b_lt_a (by linarith)
  have hβ_gt_2b : 2 * b < β := by
    have : 2 * b ≤ max (2 * b) (α - s) := le_max_left _ _
    dsimp [β]; linarith
  have hβ_gt_as : α - s < β := by
    have : α - s ≤ max (2 * b) (α - s) := le_max_right _ _
    dsimp [β]; linarith
  have hβ_lt_a : β < α := by dsimp [β]; linarith
  have hβ_pos : 0 < β := by linarith
  obtain ⟨k₀, _, hC1_visc, hC2_aScale, hC2_ratio2, hC3_ampA, hC4_ampB⟩ :=
    exists_doubleExp_obukhov_barrier_threshold (ν := ν) hN₀ hb hβ_gt_2b hβ_lt_a hβ_pos
  let M_low : ℝ := obukhovLowSlope S ν α β k₀
  let T₀ : ℝ := obukhovBlowupHorizon S ν α β k₀
  let x_term : ℕ → ℝ := fun k => (S.N k) ^ β
  obtain ⟨hM_low_pos, hT₀_pos, hM_low_T₀, hζ_high_bounds, hζ_le_3N, hbox, hterm⟩ :=
    obukhovBarrier_envelope_and_box S hν hβ_pos hC2_aScale hC2_ratio2 hC3_ampA hC4_ampB
  obtain ⟨hupper_bdy, hlower_bdy⟩ :=
    obukhovBarrier_nagumo_upper_and_lower S hν rfl hM_low_pos hM_low_T₀ hC1_visc
      hζ_high_bounds hζ_le_3N hbox
  -- Step 4: Obtain the C¹ infinite-shell rescaled solution x(t) via Tychonoff–Arzelà–Ascoli
  obtain ⟨x, hx0, hx_cont, hx_trap, hx_deriv⟩ :=
    infinite_shell_rescaled_obukhov_solution_of_barriers S ν α hT₀_pos (k₀ + 1)
      (obukhovBarrierRho S β k₀)
      (obukhovBarrierEta S β M_low k₀)
      (obukhovBarrierZeta S α β M_low k₀)
      (obukhovBarrierEtaDeriv S β M_low k₀)
      (obukhovBarrierZetaDeriv S α β M_low k₀)
      x_term
      (continuous_obukhovBarrierRho S β k₀)
      (fun t _ k => obukhovBarrierRho_bounds S β k₀ t k)
      (hasDerivAt_obukhovBarrierEta S β M_low k₀)
      (hasDerivAt_obukhovBarrierZeta S α β M_low k₀)
      hbox hterm hupper_bdy hlower_bdy
  -- Rescale back to physical velocity X_k(t) = N_k^(-α) x_k(t) and force f_k(t)
  let X : ℝ → ℕ → ℝ := fun t k => (S.N k) ^ (-α) * x t k
  let f : ℝ → ℕ → ℝ := fun t k => (1 - obukhovBarrierRho S β k₀ t k) * ν * (S.N k) ^ 2 * X t k
  let E_base : ℝ := ((1 : ℝ) / 2) / (1 - N₀ ^ (-2 * (α - β) * (b - 1)))
  have hE_base_pos : 0 < E_base := by
    dsimp [E_base]
    have hr : N₀ ^ (-2 * (α - β) * (b - 1)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hN₀ (by
        have : 0 < α - β := by linarith
        nlinarith)
    exact div_pos (by norm_num) (by linarith)
  let E_max : ℝ := 9 * E_base
  have hE_max_pos : 0 < E_max := mul_pos (by norm_num) hE_base_pos
  have hη_pos : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ, 0 < obukhovBarrierEta S β M_low k₀ t k := by
    intro t ht k
    unfold obukhovBarrierEta
    by_cases hk : k ≤ k₀
    · simp only [hk, ↓reduceIte]
      have hMT := hM_low_T₀ k
      have hposN : 0 < (S.N k) ^ β := Real.rpow_pos_of_pos (S.pos k) β
      have h1 : -M_low * T₀ ≤ M_low * t := by nlinarith [ht.1, hM_low_pos]
      linarith
    · simp only [hk, ↓reduceIte]
      exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (S.pos k) β)) (Real.exp_pos _)
  have hX_pos : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ, 0 < X t k := fun t ht k =>
    mul_pos (Real.rpow_pos_of_pos (S.pos k) (-α))
      (lt_of_lt_of_le (hη_pos t ht k) (hx_trap t ht k).1)
  have hX_nonneg : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ, 0 ≤ X t k := fun t ht k =>
    (hX_pos t ht k).le
  have hX_high_env : ∀ t ∈ Set.Icc (-T₀) 0, ∀ k ≥ k₀ + 1,
      X t k ≤ 3 * (S.N k) ^ (β - α) *
        Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
          max t (-((1 : ℝ) / 12) * (S.N (k - 2)) ^ (-β))) := by
    intro t ht k hk
    have hk_gt : k₀ < k := by omega
    have h1 := le_trans (hx_trap t ht k).2 (hζ_high_bounds k hk_gt t ht).2
    have hψ_le := smoothCutoffSpline_le_max (obukhovCutoffScale_pos S β k) ht.2
    have ha_half : -obukhovCutoffScale S β k / 2 = -((1 : ℝ) / 12) * (S.N (k - 2)) ^ (-β) := by
      unfold obukhovCutoffScale; ring
    rw [ha_half] at hψ_le
    have hexp_le :
        Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
            smoothCutoffSpline (obukhovCutoffScale S β k) t) ≤
          Real.exp (((1 : ℝ) / 16) * (S.N (k - 1)) ^ β *
            max t (-((1 : ℝ) / 12) * (S.N (k - 2)) ^ (-β))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hψ_le
        (by have := (Real.rpow_pos_of_pos (S.pos (k - 1)) β).le; positivity))
    dsimp [X]
    have hmul := mul_le_mul_of_nonneg_left
      (le_trans h1 (mul_le_mul_of_nonneg_left hexp_le
        (by have := (Real.rpow_pos_of_pos (S.pos k) β).le; positivity)))
      (Real.rpow_pos_of_pos (S.pos k) (-α)).le
    have hpow : (S.N k) ^ (-α) * (3 * (S.N k) ^ β) = 3 * (S.N k) ^ (β - α) := by
      calc (S.N k) ^ (-α) * (3 * (S.N k) ^ β)
          = 3 * ((S.N k) ^ (-α) * (S.N k) ^ β) := by ring
        _ = 3 * (S.N k) ^ (β - α) := by
            rw [← Real.rpow_add (S.pos k)]; congr 2; ring
    rwa [← mul_assoc, hpow] at hmul
  have hX_at_zero : X 0 = palasekTerminalProfile S α β := by
    funext k
    dsimp [X, palasekTerminalProfile, x_term] at hx0 ⊢
    rw [hx0 k, ← Real.rpow_add (S.pos k)]
    congr 1; ring
  have hX_smooth : ∀ t ∈ Set.Ico (-T₀) 0, InShellSmooth S (X t) := by
    intro t ht
    exact doubleExp_trapped_trajectory_inShellSmooth_before_blowup hN₀ hb hβ_pos
      (C_amp := 3) (c_exp := 1 / 16) (c_time := 1 / 12)
      (by norm_num) (by norm_num) (by norm_num)
      (K_start := k₀ + 1) (by omega) ht.2 (X t)
      (hX_nonneg t ⟨ht.1, ht.2.le⟩) (hX_high_env t ⟨ht.1, ht.2.le⟩)
  refine ⟨T₀, hT₀_pos, E_max, hE_max_pos, X, f, ?_, hX_pos, ?_, hX_smooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Continuity of X_k and f_k
    intro k
    have hXc : Continuous (fun t => X t k) := continuous_const.mul (hx_cont k)
    refine ⟨hXc, ?_⟩
    dsimp [f]
    exact (((continuous_const.sub (continuous_obukhovBarrierRho S β k₀ k)).mul
      continuous_const).mul continuous_const).mul hXc
  · -- (1b) Exact two-sided infinite-shell physical Obukhov ODE on [-T₀, 0]
    intro t ht k
    have hd := (hx_deriv t ht k).const_mul ((S.N k) ^ (-α))
    have hrel := obukhovInfinitePhysicalRHS_eq_deactivated_rescaled S ν α
      (obukhovBarrierRho S β k₀ t) (x t) k
    dsimp [X, f] at hd ⊢
    rwa [← hrel] at hd
  · -- (3) Uniform finite infinite-shell kinetic energy across [-T₀, 0]
    intro t ht K
    have hX_le_3term : ∀ k : ℕ, X t k ≤ 3 * palasekTerminalProfile S α β k := by
      intro k
      dsimp [X, palasekTerminalProfile]
      have h1 := le_trans (hx_trap t ht k).2 (hζ_le_3N t ht k)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (S.pos k) (-α)).le
      have hpow : (S.N k) ^ (-α) * (3 * (S.N k) ^ β) = 3 * (S.N k) ^ (β - α) := by
        calc (S.N k) ^ (-α) * (3 * (S.N k) ^ β)
            = 3 * ((S.N k) ^ (-α) * (S.N k) ^ β) := by ring
          _ = 3 * (S.N k) ^ (β - α) := by rw [← Real.rpow_add (S.pos k)]; congr 2; ring
      rwa [hpow] at h2
    have hsum_le :
        shellEnergy K (X t) ≤ 9 * shellEnergy K (palasekTerminalProfile S α β) := by
      unfold shellEnergy
      have h1 :
          ∑ k ∈ Finset.range (K + 1), (X t k) ^ 2 ≤
            9 * ∑ k ∈ Finset.range (K + 1), (palasekTerminalProfile S α β k) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hsq := pow_le_pow_left₀ (hX_nonneg t ht k) (hX_le_3term k) 2
        have h9 : (3 * palasekTerminalProfile S α β k) ^ 2 =
            9 * (palasekTerminalProfile S α β k) ^ 2 := by ring
        rwa [h9] at hsq
      calc ((1 : ℝ) / 2) * ∑ k ∈ Finset.range (K + 1), (X t k) ^ 2
          ≤ ((1 : ℝ) / 2) * (9 * ∑ k ∈ Finset.range (K + 1), (palasekTerminalProfile S α β k) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = 9 * (((1 : ℝ) / 2) * ∑ k ∈ Finset.range (K + 1), (palasekTerminalProfile S α β k) ^ 2) := by
            ring
    exact le_trans hsum_le
      (mul_le_mul_of_nonneg_left
        (doubleExp_terminal_profile_uniform_energy_bound hN₀ hb hβ_lt_a K)
        (by norm_num : (0 : ℝ) ≤ 9))
  · -- (4a) f(t) ∈ 𝒞^∞ for all t ∈ [-T₀, 0]
    intro t ht σ hσ
    rcases eq_or_lt_of_le ht.2 with rfl | ht_neg
    · refine ⟨0, le_rfl, fun k => ?_⟩
      have hρ0 : obukhovBarrierRho S β k₀ 0 k = 1 := by
        unfold obukhovBarrierRho
        split_ifs with hk
        · rfl
        · exact smoothCutoffRamp_eq_one_of_ge (obukhovCutoffScale_pos S β k)
            (by linarith [obukhovCutoffScale_pos S β k])
      unfold shellBesovTerm
      dsimp [f]; rw [hρ0, sub_self, zero_mul, zero_mul, zero_mul, abs_zero, mul_zero]
    · obtain ⟨M, hM_nn, hM⟩ := hX_smooth t ⟨ht.1, ht_neg⟩ (σ + 2) (by linarith)
      refine ⟨ν * M, mul_nonneg hν.le hM_nn, fun k => ?_⟩
      have hρk := obukhovBarrierRho_bounds S β k₀ t k
      have h1sub : |1 - obukhovBarrierRho S β k₀ t k| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]; linarith
      unfold shellBesovTerm
      dsimp [f]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hν, abs_of_nonneg (sq_nonneg (S.N k))]
      have habs_le :
          |1 - obukhovBarrierRho S β k₀ t k| * ν * (S.N k) ^ 2 * |X t k| ≤
            ν * ((S.N k) ^ 2 * |X t k|) := by
        have hnn : 0 ≤ ν * (S.N k) ^ 2 * |X t k| := by positivity
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left habs_le (Real.rpow_pos_of_pos (S.pos k) σ).le
      have hpow : (S.N k) ^ σ * (ν * ((S.N k) ^ 2 * |X t k|)) =
          ν * shellBesovTerm S (σ + 2) (X t) k := by
        unfold shellBesovTerm
        rw [Real.rpow_add (S.pos k), Real.rpow_two]
        ring
      rw [hpow] at hmul
      exact le_trans hmul (mul_le_mul_of_nonneg_left (hM k) hν.le)
  · -- (4b) Every individual mode k is strictly unforced (f_k(t) = 0) near t = 0
    intro k
    by_cases hk : k ≤ k₀
    · refine ⟨T₀, hT₀_pos, fun t _ => ?_⟩
      dsimp [f]; unfold obukhovBarrierRho
      simp only [hk, ↓reduceIte, sub_self, zero_mul]
    · refine ⟨obukhovCutoffScale S β k / 2, half_pos (obukhovCutoffScale_pos S β k), fun t ht => ?_⟩
      dsimp [f]; unfold obukhovBarrierRho; simp only [hk, ↓reduceIte]
      have hge : -obukhovCutoffScale S β k / 2 ≤ t := by linarith [ht.1]
      rw [smoothCutoffRamp_eq_one_of_ge (obukhovCutoffScale_pos S β k) hge]
      ring
  · -- (4c) ‖f(t)‖_{𝒞^σ} → 0 as t → 0⁻ for every σ > 0
    intro σ hσ ε hε
    set q : ℝ := b * max (σ + 2 + (β - α)) 1
    obtain ⟨m_f, hm_f⟩ := exists_doubleExp_poly_mul_exp_le_one hN₀ hb q
      (c := ((1 : ℝ) / 384)) (γ := β * (b - 1)) (by norm_num) (mul_pos hβ_pos hb1)
    obtain ⟨m_amp, hm_amp⟩ := exists_doubleExp_pow_ge hN₀ hb (mul_pos hβ_pos hb1)
      (384 * max (Real.log (3 * ν / ε)) 0)
    let K_f : ℕ := max (k₀ + 1) (max m_f m_amp + 2)
    let δ : ℝ := min T₀ (((1 : ℝ) / 12) * (S.N K_f) ^ (-β))
    have hδ_pos : 0 < δ :=
      lt_min hT₀_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (S.pos K_f) (-β)))
    refine ⟨δ, hδ_pos, fun t ht k => ?_⟩
    have ht_Icc : t ∈ Set.Icc (-T₀) 0 :=
      ⟨by linarith [ht.1, min_le_left T₀ (((1 : ℝ) / 12) * (S.N K_f) ^ (-β))], ht.2⟩
    by_cases hk0 : k ≤ k₀
    · unfold shellBesovTerm; dsimp [f]; unfold obukhovBarrierRho
      simp only [hk0, ↓reduceIte, sub_self, zero_mul, abs_zero, mul_zero]
      exact hε.le
    · by_cases hk_lt : k < K_f
      · have hN_le : S.N (k - 2) ≤ S.N K_f := (S.strictMono (by omega)).le
        have hpow_ge : (S.N K_f) ^ (-β) ≤ (S.N (k - 2)) ^ (-β) := by
          rw [Real.rpow_neg (S.pos K_f).le, Real.rpow_neg (S.pos (k - 2)).le]
          exact inv_anti₀ (Real.rpow_pos_of_pos (S.pos (k - 2)) β)
            (Real.rpow_le_rpow (S.pos (k - 2)).le hN_le hβ_pos.le)
        have hge : -obukhovCutoffScale S β k / 2 ≤ t := by
          have hδ_le : δ ≤ ((1 : ℝ) / 12) * (S.N K_f) ^ (-β) := min_le_right _ _
          have ha_eq : -obukhovCutoffScale S β k / 2 = -(((1 : ℝ) / 12) * (S.N (k - 2)) ^ (-β)) := by
            unfold obukhovCutoffScale; ring
          rw [ha_eq]
          have := mul_le_mul_of_nonneg_left hpow_ge (by norm_num : (0 : ℝ) ≤ 1 / 12)
          linarith [ht.1]
        unfold shellBesovTerm; dsimp [f]; unfold obukhovBarrierRho
        simp only [hk0, ↓reduceIte]
        rw [smoothCutoffRamp_eq_one_of_ge (obukhovCutoffScale_pos S β k) hge,
          sub_self, zero_mul, zero_mul, zero_mul, abs_zero, mul_zero]
        exact hε.le
      · by_cases ht_on : -obukhovCutoffScale S β k / 2 ≤ t
        · unfold shellBesovTerm; dsimp [f]; unfold obukhovBarrierRho
          simp only [hk0, ↓reduceIte]
          rw [smoothCutoffRamp_eq_one_of_ge (obukhovCutoffScale_pos S β k) ht_on,
            sub_self, zero_mul, zero_mul, zero_mul, abs_zero, mul_zero]
          exact hε.le
        · have hk_ge : K_f ≤ k := Nat.le_of_not_lt hk_lt
          have hk_k01 : k₀ + 1 ≤ k := le_trans (le_max_left _ _) hk_ge
          have hkm2_f : m_f ≤ k - 2 := by
            have : max m_f m_amp + 2 ≤ k := le_trans (le_max_right _ _) hk_ge
            have : m_f ≤ max m_f m_amp := le_max_left _ _
            omega
          have hkm2_amp : m_amp ≤ k - 2 := by
            have : max m_f m_amp + 2 ≤ k := le_trans (le_max_right _ _) hk_ge
            have : m_amp ≤ max m_f m_amp := le_max_right _ _
            omega
          have hmax_eq :
              max t (-((1 : ℝ) / 12) * (S.N (k - 2)) ^ (-β)) =
                -((1 : ℝ) / 12) * (S.N (k - 2)) ^ (-β) := by
            refine max_eq_right ?_
            have ha_eq : -obukhovCutoffScale S β k / 2 = -((1 : ℝ) / 12) * (S.N (k - 2)) ^ (-β) := by
              unfold obukhovCutoffScale; ring
            linarith
          have hXk := hX_high_env t ht_Icc k hk_k01
          rw [hmax_eq] at hXk
          have hratio :
              (S.N (k - 1)) ^ β * (S.N (k - 2)) ^ (-β) = (S.N (k - 2)) ^ (β * (b - 1)) := by
            have hk1_eq : k - 1 = (k - 2) + 1 := by omega
            rw [hk1_eq, doubleExpScale_succ_rpow_eq hN₀ hb β (k - 2),
              ← Real.rpow_add (S.pos (k - 2))]
            congr 1; ring
          have hρk := obukhovBarrierRho_bounds S β k₀ t k
          have h1sub : |1 - obukhovBarrierRho S β k₀ t k| ≤ 1 := by
            rw [abs_of_nonneg (by linarith)]; linarith
          unfold shellBesovTerm; dsimp [f]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hν, abs_of_nonneg (sq_nonneg (S.N k)),
            abs_of_nonneg (hX_nonneg t ht_Icc k)]
          have habs_le :
              |1 - obukhovBarrierRho S β k₀ t k| * ν * (S.N k) ^ 2 * X t k ≤
                ν * (S.N k) ^ 2 * X t k := by
            have : 0 ≤ ν * (S.N k) ^ 2 * X t k :=
              mul_nonneg (by positivity) (hX_nonneg t ht_Icc k)
            nlinarith
          have hstep1 :
              (S.N k) ^ σ * (|1 - obukhovBarrierRho S β k₀ t k| * ν * (S.N k) ^ 2 * X t k) ≤
                3 * ν * ((S.N k) ^ (σ + 2 + (β - α)) *
                  Real.exp (-((1 : ℝ) / 192) * (S.N (k - 2)) ^ (β * (b - 1)))) := by
            have h1 := mul_le_mul_of_nonneg_left habs_le (Real.rpow_pos_of_pos (S.pos k) σ).le
            have h2 := mul_le_mul_of_nonneg_left hXk
              (mul_nonneg (Real.rpow_pos_of_pos (S.pos k) σ).le (by positivity : 0 ≤ ν * (S.N k) ^ 2))
            have hrew_exp :
                ((1 : ℝ) / 16) * (S.N (k - 1)) ^ β * (-((1 : ℝ) / 12) * (S.N (k - 2)) ^ (-β)) =
                  -((1 : ℝ) / 192) * ((S.N (k - 1)) ^ β * (S.N (k - 2)) ^ (-β)) := by ring
            rw [hrew_exp, hratio] at h2
            have hpow_comb :
                (S.N k) ^ σ * (ν * (S.N k) ^ 2) * (3 * (S.N k) ^ (β - α)) =
                  3 * ν * (S.N k) ^ (σ + 2 + (β - α)) := by
              rw [Real.rpow_add (S.pos k), Real.rpow_add (S.pos k), Real.rpow_two]
              ring
            have h2' :
                (S.N k) ^ σ * (ν * (S.N k) ^ 2) *
                  (3 * (S.N k) ^ (β - α) *
                    Real.exp (-((1 : ℝ) / 192) * (S.N (k - 2)) ^ (β * (b - 1)))) =
                3 * ν * ((S.N k) ^ (σ + 2 + (β - α)) *
                  Real.exp (-((1 : ℝ) / 192) * (S.N (k - 2)) ^ (β * (b - 1)))) := by
              rw [← mul_assoc, hpow_comb, mul_assoc]
            rw [h2'] at h2
            have h1' : (S.N k) ^ σ * (ν * (S.N k) ^ 2 * X t k) =
                (S.N k) ^ σ * (ν * (S.N k) ^ 2) * X t k := by ring
            linarith
          have hpoly_le : (S.N k) ^ (σ + 2 + (β - α)) ≤ (S.N ((k - 2) + 1)) ^ q := by
            have hk_eq : k = ((k - 2) + 1) + 1 := by omega
            conv_lhs => rw [hk_eq]
            rw [doubleExpScale_succ_rpow_eq hN₀ hb (σ + 2 + (β - α)) ((k - 2) + 1)]
            refine Real.rpow_le_rpow_of_exponent_le (S.one_lt _).le ?_
            dsimp [q]
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
          have hhalf1 :
              (S.N k) ^ (σ + 2 + (β - α)) *
                Real.exp (-((1 : ℝ) / 384) * (S.N (k - 2)) ^ (β * (b - 1))) ≤ 1 :=
            le_trans (mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le)
              (hm_f (k - 2) hkm2_f)
          have hhalf2 :
              Real.exp (-((1 : ℝ) / 384) * (S.N (k - 2)) ^ (β * (b - 1))) ≤ ε / (3 * ν) := by
            rw [← Real.exp_log (div_pos hε (by positivity))]
            refine Real.exp_le_exp.mpr ?_
            have hlog_inv : Real.log (ε / (3 * ν)) = -Real.log (3 * ν / ε) := by
              rw [← Real.log_inv, inv_div]
            rw [hlog_inv]
            have hamp := hm_amp (k - 2) hkm2_amp
            have hlog_le : Real.log (3 * ν / ε) ≤ max (Real.log (3 * ν / ε)) 0 := le_max_left _ _
            linarith
          have hexp_split :
              Real.exp (-((1 : ℝ) / 192) * (S.N (k - 2)) ^ (β * (b - 1))) =
                Real.exp (-((1 : ℝ) / 384) * (S.N (k - 2)) ^ (β * (b - 1))) *
                  Real.exp (-((1 : ℝ) / 384) * (S.N (k - 2)) ^ (β * (b - 1))) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_split, ← mul_assoc] at hstep1
          have hprod :
              ((S.N k) ^ (σ + 2 + (β - α)) *
                Real.exp (-((1 : ℝ) / 384) * (S.N (k - 2)) ^ (β * (b - 1)))) *
                Real.exp (-((1 : ℝ) / 384) * (S.N (k - 2)) ^ (β * (b - 1))) ≤
              1 * (ε / (3 * ν)) :=
            mul_le_mul hhalf1 hhalf2 (Real.exp_pos _).le zero_le_one
          have hfin := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 3 * ν)
          have hcancel : 3 * ν * (1 * (ε / (3 * ν))) = ε := by field_simp [hν.ne']
          linarith
  · -- (5a) Terminal blow-up X(0) ∉ 𝒞^s
    rw [hX_at_zero]
    exact doubleExp_terminal_profile_not_inShellBesov hN₀ hb hβ_gt_as
  · -- (5b) Terminal Sobolev H^s blow-up sup_K ℰ_{s,K}(X(0)) = +∞
    rw [hX_at_zero]
    exact shellSobolevEnergy_unbounded_of_not_inShellBesov
      (doubleExp_terminal_profile_not_inShellBesov hN₀ hb hβ_gt_as)

end TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity
