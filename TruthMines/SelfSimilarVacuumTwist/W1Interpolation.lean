import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TruthMines.SelfSimilarVacuumTwist.IncomingConeVanishing
import TruthMines.SelfSimilarVacuumTwist.SphereSO3Calculus

/-!
# 3D `L²(W₁)`–`C^7(W₁)` Interpolation on the Unit-Radius Double-Cone Slice

This module establishes the quantitative 3D `L²(W₁)`–`C^7(W₁)` Gagliardo–Nirenberg /
Landau–Kolmogorov interpolation inequality on `UnitRadiusDoubleConeSlice` (`W₁ = [-1, 1] × S²`)
for `0`-homogeneous scalar fields `F` on `SelfSimilarDoubleCone`:

1. **1D Telescoping Polynomial Kernel Interpolation on `[0, 1]`**:
   Constructs explicit rational polynomial integration-by-parts kernels `W_{m, j}(τ)` of orders
   `m ∈ {5, 6, 7}` and `j ∈ {0, 1, 2}` satisfying `W_{m, j}^{(p)}(1) = 0` (`0 ≤ p < m`) and
   `(-1)^p W_{m, j}^{(m - 1 - p)}(0) = -δ_{p, j}`, proving
   `|ψ_j(0)| ≤ 110000000 * ((∫_0^1 |ψ_0(τ)| dτ) + sup_{τ ∈ [0, 1]} |ψ_m(τ)|)`.
2. **Negative-Degree Homogeneity & Affine `{y₁ = 1}` Cube Interpolation**:
   Uses `0`-homogeneity of `F` to pass to the affine 3-plane `{y₁ = 1}` where coordinate curves are
   pure straight lines entering `SelfSimilarDoubleConeInterior` with `spatialRadius ≥ 1`, bounding
   all `{0, 2, 3}` derivatives up to order `2` with total derivative budget `≤ 7`, and recovering
   `1`-derivatives via Euler's homogeneous relation.
3. **Sequential 1D `(s, y₃, y₂) → (t, u, φ)` Integral Bound & `SO(3)` 6-Cap Coverage**:
   Relates the `[0, 1]^3` affine-cube `L²` integral to `w1L2Sq F` by three 1D `intervalIntegral`
   substitutions and rotates arbitrary points of `S²` into `{x₁ ≥ 1 / 2}` via `so3RotCurve`.
-/

set_option autoImplicit false

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

/-! ## Part 1: 1D Telescoping Polynomial Kernel Interpolation on `[0, 1]` -/

/-- Explicit 1D integration-by-parts polynomial kernel bundle of order `m` extracting the `j`-th
derivative at `τ = 0` from the `L¹([0, 1])` norm of `ψ₀` and the `C⁰([0, 1])` norm of `ψ_m`. -/
structure IBPKernel (m j : ℕ) where
  P : Fin (m + 1) → ℝ → ℝ
  cont_P : ∀ p : Fin (m + 1), Continuous (P p)
  deriv_P : ∀ (p : Fin m) (τ : ℝ), HasDerivAt (P p.castSucc) (P p.succ τ) τ
  at_one : ∀ p : Fin m, P p.castSucc 1 = 0
  at_zero : ∀ p : Fin m,
    (-1 : ℝ) ^ (m - 1 - p.val) * P p.castSucc 0 = if m - 1 - p.val = j then -1 else 0
  abs_K_le : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |P (Fin.last m) τ| ≤ 110000000
  abs_W_le : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |P 0 τ| ≤ 110000000

theorem abs_pow_le_one_on_unit {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    |τ ^ k| ≤ 1 := by
  rw [abs_of_nonneg (pow_nonneg hτ.1 k)]
  exact pow_le_one₀ hτ.1 hτ.2

theorem abs_poly_term_le {c τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    |c * τ ^ k| ≤ |c| := by
  rw [abs_mul]
  calc |c| * |τ ^ k| ≤ |c| * 1 := mul_le_mul_of_nonneg_left (abs_pow_le_one_on_unit hτ k) (abs_nonneg c)
    _ = |c| := mul_one _

/-- Generic 1D telescoping integration-by-parts bound on `[0, 1]`. -/
theorem IBPKernel.abs_eval_zero_le {m j : ℕ} (hm : 1 ≤ m) (hj : j < m)
    (K : IBPKernel m j) (ψ : Fin (m + 1) → ℝ → ℝ) {M : ℝ} (_hM_nn : 0 ≤ M)
    (hcont : ∀ p : Fin (m + 1), ContinuousOn (ψ p) (Set.Icc 0 1))
    (hderiv : ∀ (p : Fin m), ∀ τ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (ψ p.castSucc) (ψ p.succ τ) τ)
    (hM : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |ψ (Fin.last m) τ| ≤ M) :
    |ψ ⟨j, Nat.lt_succ_of_lt hj⟩ 0| ≤ 110000000 * ((∫ τ in (0 : ℝ)..1, |ψ 0 τ|) + M) := by
  let revIdx : Fin m → Fin m := fun p => ⟨m - 1 - p.val, by omega⟩
  let B : ℝ → ℝ := fun τ =>
    ∑ p : Fin m, (-1 : ℝ) ^ p.val * K.P (revIdx p).castSucc τ * ψ p.castSucc τ
  let B' : ℝ → ℝ := fun τ =>
    K.P (Fin.last m) τ * ψ 0 τ + (-1 : ℝ) ^ (m - 1) * K.P 0 τ * ψ (Fin.last m) τ
  have hB_cont : ContinuousOn B (Set.Icc 0 1) := by
    refine continuousOn_finsetSum Finset.univ fun p _ => ?_
    exact (continuousOn_const.mul (K.cont_P _).continuousOn).mul (hcont _)
  have hB'_cont : ContinuousOn B' (Set.Icc 0 1) :=
    ((K.cont_P _).continuousOn.mul (hcont 0)).add
      ((continuousOn_const.mul (K.cont_P 0).continuousOn).mul (hcont (Fin.last m)))
  have hB_one : B 1 = 0 := by
    dsimp only [B]
    exact Finset.sum_eq_zero fun p _ => by rw [K.at_one (revIdx p)]; ring
  have hB_zero : B 0 = -ψ ⟨j, Nat.lt_succ_of_lt hj⟩ 0 := by
    dsimp only [B]
    have hterm : ∀ p : Fin m,
        (-1 : ℝ) ^ p.val * K.P (revIdx p).castSucc 0 * ψ p.castSucc 0 =
        if p = ⟨j, hj⟩ then -ψ ⟨j, Nat.lt_succ_of_lt hj⟩ 0 else 0 := by
      intro p
      have hrev : m - 1 - (revIdx p).val = p.val := by dsimp [revIdx]; omega
      have hz := K.at_zero (revIdx p)
      rw [hrev] at hz
      rw [hz]
      by_cases hp : p = ⟨j, hj⟩
      · subst hp; simp
      · have hpv : p.val ≠ j := fun h => hp (Fin.ext h)
        simp [hp, hpv]
    simp_rw [hterm]
    simp
  have htele : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt B (B' τ) τ := by
    intro τ hτ
    have hsum_d : HasDerivAt B
        (∑ p : Fin m,
          ((-1 : ℝ) ^ p.val * K.P (revIdx p).succ τ * ψ p.castSucc τ +
           (-1 : ℝ) ^ p.val * K.P (revIdx p).castSucc τ * ψ p.succ τ)) τ := by
      dsimp only [B]
      have hd_each : ∀ p : Fin m,
          HasDerivAt (fun s => (-1 : ℝ) ^ p.val * K.P (revIdx p).castSucc s * ψ p.castSucc s)
            ((-1 : ℝ) ^ p.val * K.P (revIdx p).succ τ * ψ p.castSucc τ +
             (-1 : ℝ) ^ p.val * K.P (revIdx p).castSucc τ * ψ p.succ τ) τ := by
        intro p
        have h1 := ((K.deriv_P (revIdx p) τ).const_mul ((-1 : ℝ) ^ p.val)).mul (hderiv p τ hτ)
        exact h1
      exact HasDerivAt.fun_sum fun p _ => hd_each p
    have halg :
        (∑ p : Fin m,
          ((-1 : ℝ) ^ p.val * K.P (revIdx p).succ τ * ψ p.castSucc τ +
           (-1 : ℝ) ^ p.val * K.P (revIdx p).castSucc τ * ψ p.succ τ)) = B' τ := by
      rw [Finset.sum_add_distrib]
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have hfirst : (revIdx (0 : Fin (k + 1))).succ = Fin.last (k + 1) := by
        ext; dsimp [revIdx, Fin.last]
      have hlast : (revIdx (Fin.last k)).castSucc = (0 : Fin (k + 2)) := by
        ext; dsimp [revIdx, Fin.last]; omega
      have hmid : ∀ q : Fin k,
          (-1 : ℝ) ^ q.succ.val * K.P (revIdx q.succ).succ τ * ψ q.succ.castSucc τ +
            (-1 : ℝ) ^ q.castSucc.val * K.P (revIdx q.castSucc).castSucc τ * ψ q.castSucc.succ τ = 0 := by
        intro q
        have hidx1 : (revIdx q.succ).succ = (revIdx q.castSucc).castSucc := by
          ext; dsimp [revIdx]; omega
        have hidx2 : q.succ.castSucc = q.castSucc.succ := rfl
        have hpow : (-1 : ℝ) ^ q.succ.val = -((-1 : ℝ) ^ q.castSucc.val) := by
          simp [pow_succ]
        rw [hidx1, hidx2, hpow]
        ring
      have hcanc :
          (∑ i : Fin k, (-1 : ℝ) ^ i.succ.val * K.P (revIdx i.succ).succ τ * ψ i.succ.castSucc τ) +
          (∑ x : Fin k, (-1 : ℝ) ^ x.castSucc.val * K.P (revIdx x.castSucc).castSucc τ * ψ x.castSucc.succ τ) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun q _ => hmid q
      dsimp only [B']
      rw [hfirst, hlast]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_castSucc, Fin.val_last,
        Nat.add_sub_cancel, Fin.castSucc_zero, Fin.succ_last] at hcanc ⊢
      linarith
    rw [← halg]
    exact hsum_d
  have hint_B' : IntervalIntegrable B' volume 0 1 :=
    intervalIntegrable_of_continuousOn_Icc (by norm_num) hB'_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hB_cont htele hint_B'
  rw [hB_one, hB_zero, zero_sub, neg_neg] at hftc
  rw [← hftc]
  have hint_abs0 : IntervalIntegrable (fun τ => |ψ 0 τ|) volume 0 1 :=
    intervalIntegrable_of_continuousOn_Icc (by norm_num) (continuous_abs.comp_continuousOn (hcont 0))
  have hub_rhs : IntervalIntegrable (fun τ => 110000000 * |ψ 0 τ| + 110000000 * M) volume 0 1 :=
    (hint_abs0.const_mul 110000000).add intervalIntegrable_const
  have habs_int :
      |∫ τ in (0 : ℝ)..1, B' τ| ≤ ∫ τ in (0 : ℝ)..1, (110000000 * |ψ 0 τ| + 110000000 * M) := by
    have h1 : |∫ τ in (0 : ℝ)..1, B' τ| ≤ ∫ τ in (0 : ℝ)..1, |B' τ| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := B') (by norm_num : (0 : ℝ) ≤ 1)
    refine le_trans h1 (intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_of_continuousOn_Icc (by norm_num) (continuous_abs.comp_continuousOn hB'_cont))
      hub_rhs fun τ hτ => ?_)
    dsimp only [B']
    have hK := K.abs_K_le τ hτ
    have hW := K.abs_W_le τ hτ
    have hψm := hM τ hτ
    have hp1 : |(-1 : ℝ) ^ (m - 1)| = 1 := by simp
    have ht1 : |K.P (Fin.last m) τ * ψ 0 τ| ≤ 110000000 * |ψ 0 τ| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)
    have ht2 : |(-1 : ℝ) ^ (m - 1) * K.P 0 τ * ψ (Fin.last m) τ| ≤ 110000000 * M := by
      rw [abs_mul, abs_mul, hp1, one_mul]
      exact mul_le_mul hW hψm (abs_nonneg _) (by norm_num)
    exact le_trans (abs_add_le _ _) (add_le_add ht1 ht2)
  have hrhs_eq :
      (∫ τ in (0 : ℝ)..1, (110000000 * |ψ 0 τ| + 110000000 * M)) =
        110000000 * ((∫ τ in (0 : ℝ)..1, |ψ 0 τ|) + M) := by
    rw [intervalIntegral.integral_add (hint_abs0.const_mul 110000000) intervalIntegrable_const,
      intervalIntegral.integral_const_mul]
    simp
    ring
  linarith [habs_int, hrhs_eq]


/-- Horner evaluation of a polynomial `[c₀, c₁, ..., c_d]` at `τ : ℝ`. -/
def evalPoly : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, τ => c + τ * evalPoly cs τ

/-- Coefficient-wise addition of polynomial lists. -/
def polyAdd : List ℝ → List ℝ → List ℝ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

theorem evalPoly_polyAdd (as bs : List ℝ) (τ : ℝ) :
    evalPoly (polyAdd as bs) τ = evalPoly as τ + evalPoly bs τ := by
  induction as generalizing bs with
  | nil => simp [polyAdd, evalPoly]
  | cons a as ih =>
    cases bs with
    | nil => simp [polyAdd, evalPoly]
    | cons b bs =>
      simp only [polyAdd, evalPoly, ih bs]
      ring

/-- Formal derivative of a polynomial list `[c₀, c₁, ..., c_d]`. -/
def polyDeriv : List ℝ → List ℝ
  | [] => []
  | _ :: cs => polyAdd cs (0 :: polyDeriv cs)

/-- Iterated formal derivative of order `n`. -/
def polyIterDeriv : ℕ → List ℝ → List ℝ
  | 0, cs => cs
  | n + 1, cs => polyDeriv (polyIterDeriv n cs)

theorem continuous_evalPoly (cs : List ℝ) : Continuous (evalPoly cs) := by
  induction cs with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

theorem hasDerivAt_evalPoly (cs : List ℝ) (τ : ℝ) :
    HasDerivAt (evalPoly cs) (evalPoly (polyDeriv cs) τ) τ := by
  induction cs with
  | nil => simpa [evalPoly, polyDeriv] using hasDerivAt_const τ (0 : ℝ)
  | cons c cs ih =>
    simp only [polyDeriv, evalPoly_polyAdd]
    have hmul := (hasDerivAt_id τ).mul ih
    have hadd := (hasDerivAt_const τ c).add hmul
    refine hadd.congr_deriv ?_
    simp [evalPoly]

/-- Sum of `|c_k|` across polynomial coefficients, bounding `|evalPoly cs τ|` on `[0, 1]`. -/
def polyAbsSum : List ℝ → ℝ
  | [] => 0
  | c :: cs => |c| + polyAbsSum cs

theorem abs_evalPoly_le_on_unit (cs : List ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |evalPoly cs τ| ≤ polyAbsSum cs := by
  induction cs with
  | nil => simp [evalPoly, polyAbsSum]
  | cons c cs ih =>
    simp only [evalPoly, polyAbsSum]
    have hτ_abs : |τ| ≤ 1 := by rw [abs_of_nonneg hτ.1]; exact hτ.2
    have hnn : 0 ≤ polyAbsSum cs := le_trans (abs_nonneg _) ih
    have hmul : |τ * evalPoly cs τ| ≤ polyAbsSum cs := by
      rw [abs_mul]
      calc |τ| * |evalPoly cs τ|
          ≤ 1 * polyAbsSum cs := mul_le_mul hτ_abs ih (abs_nonneg _) zero_le_one
        _ = polyAbsSum cs := one_mul _
    linarith [abs_add_le c (τ * evalPoly cs τ)]

def mkIBPKernel (m j : ℕ) (cs : List ℝ)
    (h_one : ∀ p : Fin m, evalPoly (polyIterDeriv p.val cs) 1 = 0)
    (h_zero : ∀ p : Fin m,
      (-1 : ℝ) ^ (m - 1 - p.val) * evalPoly (polyIterDeriv p.val cs) 0 =
        if m - 1 - p.val = j then -1 else 0)
    (h_K : polyAbsSum (polyIterDeriv m cs) ≤ 110000000)
    (h_W : polyAbsSum cs ≤ 110000000) : IBPKernel m j where
  P := fun p => evalPoly (polyIterDeriv p.val cs)
  cont_P := fun p => continuous_evalPoly _
  deriv_P := fun p τ => by
    change HasDerivAt (evalPoly (polyIterDeriv p.val cs))
      (evalPoly (polyIterDeriv (p.val + 1) cs) τ) τ
    simpa [polyIterDeriv] using hasDerivAt_evalPoly (polyIterDeriv p.val cs) τ
  at_one := h_one
  at_zero := h_zero
  abs_K_le := fun τ hτ => le_trans (abs_evalPoly_le_on_unit _ hτ) h_K
  abs_W_le := fun τ hτ => le_trans (abs_evalPoly_le_on_unit _ hτ) h_W

def ibpCoeffs_5_0 : List ℝ := [(0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (-1 / 24 : ℝ), (5 / 24 : ℝ), (-5 / 12 : ℝ), (5 / 12 : ℝ), (-5 / 24 : ℝ), (1 / 24 : ℝ)]

theorem nonempty_ibpKernel_5_0 : Nonempty (IBPKernel 5 0) :=
  ⟨mkIBPKernel 5 0 ibpCoeffs_5_0
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_5_0, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_5_0, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (by norm_num [ibpCoeffs_5_0, polyIterDeriv, polyDeriv, polyAdd, polyAbsSum])
    (by norm_num [ibpCoeffs_5_0, polyAbsSum])⟩

def ibpCoeffs_5_1 : List ℝ := [(0 : ℝ), (0 : ℝ), (0 : ℝ), (1 / 6 : ℝ), (0 : ℝ), (-5 / 2 : ℝ), (20 / 3 : ℝ), (-15 / 2 : ℝ), (4 : ℝ), (-5 / 6 : ℝ)]

theorem nonempty_ibpKernel_5_1 : Nonempty (IBPKernel 5 1) :=
  ⟨mkIBPKernel 5 1 ibpCoeffs_5_1
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_5_1, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_5_1, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (by norm_num [ibpCoeffs_5_1, polyIterDeriv, polyDeriv, polyAdd, polyAbsSum])
    (by norm_num [ibpCoeffs_5_1, polyAbsSum])⟩

def ibpCoeffs_5_2 : List ℝ := [(0 : ℝ), (0 : ℝ), (-1 / 2 : ℝ), (0 : ℝ), (0 : ℝ), (35 / 2 : ℝ), (-105 / 2 : ℝ), (63 : ℝ), (-35 : ℝ), (15 / 2 : ℝ)]

theorem nonempty_ibpKernel_5_2 : Nonempty (IBPKernel 5 2) :=
  ⟨mkIBPKernel 5 2 ibpCoeffs_5_2
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_5_2, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_5_2, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (by norm_num [ibpCoeffs_5_2, polyIterDeriv, polyDeriv, polyAdd, polyAbsSum])
    (by norm_num [ibpCoeffs_5_2, polyAbsSum])⟩

def ibpCoeffs_6_0 : List ℝ := [(0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (-1 / 120 : ℝ), (1 / 20 : ℝ), (-1 / 8 : ℝ), (1 / 6 : ℝ), (-1 / 8 : ℝ), (1 / 20 : ℝ), (-1 / 120 : ℝ)]

theorem nonempty_ibpKernel_6_0 : Nonempty (IBPKernel 6 0) :=
  ⟨mkIBPKernel 6 0 ibpCoeffs_6_0
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_6_0, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_6_0, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (by norm_num [ibpCoeffs_6_0, polyIterDeriv, polyDeriv, polyAdd, polyAbsSum])
    (by norm_num [ibpCoeffs_6_0, polyAbsSum])⟩

def ibpCoeffs_6_1 : List ℝ := [(0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (1 / 24 : ℝ), (0 : ℝ), (-7 / 8 : ℝ), (35 / 12 : ℝ), (-35 / 8 : ℝ), (7 / 2 : ℝ), (-35 / 24 : ℝ), (1 / 4 : ℝ)]

theorem nonempty_ibpKernel_6_1 : Nonempty (IBPKernel 6 1) :=
  ⟨mkIBPKernel 6 1 ibpCoeffs_6_1
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_6_1, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_6_1, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (by norm_num [ibpCoeffs_6_1, polyIterDeriv, polyDeriv, polyAdd, polyAbsSum])
    (by norm_num [ibpCoeffs_6_1, polyAbsSum])⟩

def ibpCoeffs_6_2 : List ℝ := [(0 : ℝ), (0 : ℝ), (0 : ℝ), (-1 / 6 : ℝ), (0 : ℝ), (0 : ℝ), (28 / 3 : ℝ), (-35 : ℝ), (56 : ℝ), (-140 / 3 : ℝ), (20 : ℝ), (-7 / 2 : ℝ)]

theorem nonempty_ibpKernel_6_2 : Nonempty (IBPKernel 6 2) :=
  ⟨mkIBPKernel 6 2 ibpCoeffs_6_2
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_6_2, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_6_2, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (by norm_num [ibpCoeffs_6_2, polyIterDeriv, polyDeriv, polyAdd, polyAbsSum])
    (by norm_num [ibpCoeffs_6_2, polyAbsSum])⟩

def ibpCoeffs_7_0 : List ℝ := [(0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (-1 / 720 : ℝ), (7 / 720 : ℝ), (-7 / 240 : ℝ), (7 / 144 : ℝ), (-7 / 144 : ℝ), (7 / 240 : ℝ), (-7 / 720 : ℝ), (1 / 720 : ℝ)]

theorem nonempty_ibpKernel_7_0 : Nonempty (IBPKernel 7 0) :=
  ⟨mkIBPKernel 7 0 ibpCoeffs_7_0
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_7_0, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_7_0, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (by norm_num [ibpCoeffs_7_0, polyIterDeriv, polyDeriv, polyAdd, polyAbsSum])
    (by norm_num [ibpCoeffs_7_0, polyAbsSum])⟩

def ibpCoeffs_7_1 : List ℝ := [(0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (1 / 120 : ℝ), (0 : ℝ), (-7 / 30 : ℝ), (14 / 15 : ℝ), (-7 / 4 : ℝ), (28 / 15 : ℝ), (-7 / 6 : ℝ), (2 / 5 : ℝ), (-7 / 120 : ℝ)]

theorem nonempty_ibpKernel_7_1 : Nonempty (IBPKernel 7 1) :=
  ⟨mkIBPKernel 7 1 ibpCoeffs_7_1
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_7_1, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_7_1, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (by norm_num [ibpCoeffs_7_1, polyIterDeriv, polyDeriv, polyAdd, polyAbsSum])
    (by norm_num [ibpCoeffs_7_1, polyAbsSum])⟩

def ibpCoeffs_7_2 : List ℝ := [(0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (-1 / 24 : ℝ), (0 : ℝ), (0 : ℝ), (7 / 2 : ℝ), (-63 / 4 : ℝ), (63 / 2 : ℝ), (-35 : ℝ), (45 / 2 : ℝ), (-63 / 8 : ℝ), (7 / 6 : ℝ)]

theorem nonempty_ibpKernel_7_2 : Nonempty (IBPKernel 7 2) :=
  ⟨mkIBPKernel 7 2 ibpCoeffs_7_2
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_7_2, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (fun p => by fin_cases p <;> norm_num [ibpCoeffs_7_2, polyIterDeriv, polyDeriv, polyAdd, evalPoly])
    (by norm_num [ibpCoeffs_7_2, polyIterDeriv, polyDeriv, polyAdd, polyAbsSum])
    (by norm_num [ibpCoeffs_7_2, polyAbsSum])⟩

/-! ## Part 2: Negative-Degree Homogeneity & Affine `{y₁ = 1}` Cube Interpolation -/

theorem boundedCkWithinRec_iteratedPDWithin {k : ℕ} {f : Spacetime4 → ℝ} {B : ℝ}
    (hf : BoundedCkWithinRec k f B) (I : List (Fin 4)) (hI : I.length ≤ k) :
    BoundedCkWithinRec (k - I.length) (iteratedPDWithin I f) B := by
  induction I generalizing k with
  | nil => simpa using hf
  | cons α J ih =>
    simp only [List.length_cons] at hI ⊢
    have hJ : J.length ≤ k := by omega
    have hrec := ih hf hJ
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k - J.length = m + 1 := ⟨k - (J.length + 1), by omega⟩
    rw [hm] at hrec
    have heq : k - (J.length + 1) = m := by omega
    rw [heq]
    exact hrec.pd α

theorem iteratedPDWithin_smul_of_isZeroHomogOnCone {k : ℕ} {F : Spacetime4 → ℝ} {B : ℝ}
    (hF : BoundedCkWithinRec k F B) (hk1 : 1 ≤ k) (hHom : IsZeroHomogOnCone F)
    (I : List (Fin 4)) (hI : I.length ≤ k)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) {c : ℝ} (hc : 0 < c) :
    iteratedPDWithin I F x = c ^ I.length * iteratedPDWithin I F (c • x) := by
  induction I generalizing x with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul, iteratedPDWithin_nil]
    exact (eq_of_isZeroHomogOnCone_smul (hF.of_le hk1).contDiffOn hHom hx hc).symm
  | cons α J ih =>
    simp only [List.length_cons] at hI ⊢
    have hJ_lt : J.length < k := by omega
    have hJ1 : 1 ≤ k - J.length := by omega
    let g := iteratedPDWithin J F
    have hg_c1 : ContDiffOn ℝ 1 g SelfSimilarDoubleCone :=
      ((boundedCkWithinRec_iteratedPDWithin hF J (le_of_lt hJ_lt)).of_le hJ1).contDiffOn
    let Lc : Spacetime4 →L[ℝ] Spacetime4 := ContinuousLinearMap.lsmul ℝ ℝ c
    have hmaps : Set.MapsTo Lc SelfSimilarDoubleCone SelfSimilarDoubleCone :=
      fun y hy => smul_mem_selfSimilarDoubleCone hy hc
    have hcx : Lc x ∈ SelfSimilarDoubleCone := hmaps hx
    have hd_cx : DifferentiableWithinAt ℝ g SelfSimilarDoubleCone (Lc x) :=
      (hg_c1 (Lc x) hcx).differentiableWithinAt one_ne_zero
    have hcomp : HasFDerivWithinAt (fun y => c ^ J.length * g (Lc y))
        (c ^ J.length • ((fderivWithin ℝ g SelfSimilarDoubleCone (Lc x)).comp Lc))
        SelfSimilarDoubleCone x :=
      (hd_cx.hasFDerivWithinAt.comp x Lc.hasFDerivAt.hasFDerivWithinAt hmaps).const_mul (c ^ J.length)
    have hEqOn : Set.EqOn g (fun y => c ^ J.length * g (Lc y)) SelfSimilarDoubleCone :=
      fun y hy => ih (le_of_lt hJ_lt) hy
    have hfd_eq := (hcomp.congr hEqOn (hEqOn hx)).fderivWithin
      (uniqueDiffOn_selfSimilarDoubleCone x hx)
    have happ := congrArg (fun T : Spacetime4 →L[ℝ] ℝ => T (Pi.single α (1 : ℝ))) hfd_eq
    change partialDerivWithin SelfSimilarDoubleCone g α x =
      c ^ (J.length + 1) * partialDerivWithin SelfSimilarDoubleCone g α (c • x)
    dsimp only [partialDerivWithin]
    rw [happ]
    simp [Lc, smul_eq_mul, pow_succ]
    ring

theorem abs_iteratedPDWithin_le_of_one_le_spatialRadius {F : Spacetime4 → ℝ} {M : ℝ}
    (hF : BoundedCkWithinRec 7 F M) (hHom : IsZeroHomogOnCone F)
    {z : Spacetime4} (hz : z ∈ SelfSimilarDoubleCone) (hr1 : 1 ≤ spatialRadius z)
    (I : List (Fin 4)) (hI : I.length ≤ 7) :
    |iteratedPDWithin I F z| ≤ M := by
  have hr_pos : 0 < spatialRadius z := lt_of_lt_of_le zero_lt_one hr1
  have hr_ne : spatialRadius z ≠ 0 := ne_of_gt hr_pos
  let x := (spatialRadius z)⁻¹ • z
  have hx_sl : x ∈ UnitRadiusDoubleConeSlice := inv_spatialRadius_smul_mem_unitRadiusDoubleConeSlice hz
  have hx_cone : x ∈ SelfSimilarDoubleCone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx_sl
  have hsmul : spatialRadius z • x = z := smul_inv_smul₀ hr_ne z
  have hscale := iteratedPDWithin_smul_of_isZeroHomogOnCone hF (by norm_num) hHom I hI hx_cone hr_pos
  rw [hsmul] at hscale
  have hx_bd : |iteratedPDWithin I F x| ≤ M := hF.abs_iteratedPDWithin_le x hx_sl I hI
  have hpow_ge : 1 ≤ spatialRadius z ^ I.length := one_le_pow₀ hr1
  have habs_eq : |iteratedPDWithin I F x| = spatialRadius z ^ I.length * |iteratedPDWithin I F z| := by
    rw [hscale, abs_mul, abs_of_pos (pow_pos hr_pos _)]
  nlinarith [abs_nonneg (iteratedPDWithin I F z)]

/-- Inward time sign `-sgn(s)` pushing `s` toward `0`. -/
noncomputable def capSign0 (s : ℝ) : ℝ := if 0 ≤ s then -1 else 1

/-- Outward spatial sign `+sgn(y)` increasing `y²`. -/
noncomputable def capSignOut (y : ℝ) : ℝ := if 0 ≤ y then 1 else -1

@[simp] theorem abs_capSign0 (s : ℝ) : |capSign0 s| = 1 := by
  unfold capSign0; split_ifs <;> norm_num

@[simp] theorem abs_capSignOut (y : ℝ) : |capSignOut y| = 1 := by
  unfold capSignOut; split_ifs <;> norm_num

theorem capSignOut_sq_ge (y : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    y ^ 2 + d ^ 2 ≤ (y + capSignOut y * d) ^ 2 := by
  unfold capSignOut
  split_ifs with h <;> nlinarith

theorem capSign0_sq_le {s R d : ℝ} (hs : s ^ 2 ≤ R ^ 2) (hR : 1 ≤ R)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    (s + capSign0 s * d) ^ 2 ≤ R ^ 2 := by
  have habs : |s| ≤ R := by
    have h1 : |s| = Real.sqrt (s ^ 2) := (Real.sqrt_sq_eq_abs s).symm
    have h2 : R = Real.sqrt (R ^ 2) := (Real.sqrt_sq (by linarith)).symm
    rw [h1, h2]; exact Real.sqrt_le_sqrt hs
  rw [abs_le] at habs
  unfold capSign0
  split_ifs with h <;> nlinarith

theorem capSign0_sq_lt {s R d : ℝ} (hs : s ^ 2 ≤ R ^ 2) (hR : 1 ≤ R)
    (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    (s + capSign0 s * d) ^ 2 < R ^ 2 := by
  have habs : |s| ≤ R := by
    have h1 : |s| = Real.sqrt (s ^ 2) := (Real.sqrt_sq_eq_abs s).symm
    have h2 : R = Real.sqrt (R ^ 2) := (Real.sqrt_sq (by linarith)).symm
    rw [h1, h2]; exact Real.sqrt_le_sqrt hs
  rw [abs_le] at habs
  unfold capSign0
  split_ifs with h <;> nlinarith

/-- Purely affine `{y₁ = 1}` cube embedding around `z₀` (`z₀ 1 = 1`). -/
noncomputable def affineCap1Embed (z₀ : Spacetime4) (h τ₀ τ₂ τ₃ : ℝ) : Spacetime4 :=
  fin4Select
    (z₀ 0 + capSign0 (z₀ 0) * h * τ₀)
    1
    (z₀ 2 + capSignOut (z₀ 2) * h * τ₂)
    (z₀ 3 + capSignOut (z₀ 3) * h * τ₃)

theorem affineCap1Embed_mem_cone {z₀ : Spacetime4}
    (hz₀ : z₀ ∈ SelfSimilarDoubleCone) (hz1 : z₀ 1 = 1)
    {h τ₀ τ₂ τ₃ : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hτ₀ : τ₀ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hτ₃ : τ₃ ∈ Set.Icc (0 : ℝ) 1) :
    affineCap1Embed z₀ h τ₀ τ₂ τ₃ ∈ SelfSimilarDoubleCone ∧
      1 ≤ spatialRadius (affineCap1Embed z₀ h τ₀ τ₂ τ₃) := by
  have hr₀_ge1 : 1 ≤ spatialRadiusSq z₀ := by
    unfold spatialRadiusSq; rw [hz1]; nlinarith [sq_nonneg (z₀ 2), sq_nonneg (z₀ 3)]
  have hR₀_ge1 : 1 ≤ spatialRadius z₀ := by
    unfold spatialRadius; simpa using Real.sqrt_le_sqrt hr₀_ge1
  have hd₀ : 0 ≤ h * τ₀ ∧ h * τ₀ ≤ 1 / 2 := ⟨mul_nonneg (le_of_lt hh0) hτ₀.1, by nlinarith [hτ₀.2]⟩
  have hd₂ : 0 ≤ h * τ₂ := mul_nonneg (le_of_lt hh0) hτ₂.1
  have hd₃ : 0 ≤ h * τ₃ := mul_nonneg (le_of_lt hh0) hτ₃.1
  have hr_ge : spatialRadiusSq z₀ + (h * τ₂) ^ 2 + (h * τ₃) ^ 2 ≤
      spatialRadiusSq (affineCap1Embed z₀ h τ₀ τ₂ τ₃) := by
    unfold spatialRadiusSq affineCap1Embed
    simp only [fin4Select_one, fin4Select_two, fin4Select_three]
    rw [hz1]
    have h2 := capSignOut_sq_ge (z₀ 2) hd₂
    have h3 := capSignOut_sq_ge (z₀ 3) hd₃
    linarith
  have hr₀_sq : spatialRadius z₀ ^ 2 = spatialRadiusSq z₀ := by
    unfold spatialRadius; exact Real.sq_sqrt (le_of_lt hz₀.1)
  have hs_le : (z₀ 0 + capSign0 (z₀ 0) * (h * τ₀)) ^ 2 ≤ spatialRadiusSq z₀ := by
    rw [← hr₀_sq]
    exact capSign0_sq_le (by rw [hr₀_sq]; exact hz₀.2) hR₀_ge1 hd₀.1 hd₀.2
  have hr1 : 1 ≤ spatialRadiusSq (affineCap1Embed z₀ h τ₀ τ₂ τ₃) := by
    nlinarith [sq_nonneg (h * τ₂), sq_nonneg (h * τ₃)]
  refine ⟨⟨by linarith, ?_⟩, ?_⟩
  · change (affineCap1Embed z₀ h τ₀ τ₂ τ₃ 0) ^ 2 ≤
      spatialRadiusSq (affineCap1Embed z₀ h τ₀ τ₂ τ₃)
    have h0_eq : (affineCap1Embed z₀ h τ₀ τ₂ τ₃ 0) ^ 2 =
        (z₀ 0 + capSign0 (z₀ 0) * (h * τ₀)) ^ 2 := by
      simp only [affineCap1Embed, fin4Select_zero]; ring
    rw [h0_eq]
    nlinarith [sq_nonneg (h * τ₂), sq_nonneg (h * τ₃)]
  · unfold spatialRadius; simpa using Real.sqrt_le_sqrt hr1

theorem affineCap1Embed_mem_interior {z₀ : Spacetime4}
    (hz₀ : z₀ ∈ SelfSimilarDoubleCone) (hz1 : z₀ 1 = 1)
    {h τ₀ τ₂ τ₃ : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hτ₀ : τ₀ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hτ₃ : τ₃ ∈ Set.Icc (0 : ℝ) 1)
    (hstrict : τ₀ ∈ Set.Ioo (0 : ℝ) 1 ∨ 0 < τ₂ ∨ 0 < τ₃) :
    affineCap1Embed z₀ h τ₀ τ₂ τ₃ ∈ SelfSimilarDoubleConeInterior := by
  have hmem := (affineCap1Embed_mem_cone hz₀ hz1 hh0 hh1 hτ₀ hτ₂ hτ₃).1
  refine ⟨hmem.1, ?_⟩
  have hr₀_ge1 : 1 ≤ spatialRadiusSq z₀ := by
    unfold spatialRadiusSq; rw [hz1]; nlinarith [sq_nonneg (z₀ 2), sq_nonneg (z₀ 3)]
  have hR₀_ge1 : 1 ≤ spatialRadius z₀ := by
    unfold spatialRadius; simpa using Real.sqrt_le_sqrt hr₀_ge1
  have hr_ge : spatialRadiusSq z₀ + (h * τ₂) ^ 2 + (h * τ₃) ^ 2 ≤
      spatialRadiusSq (affineCap1Embed z₀ h τ₀ τ₂ τ₃) := by
    unfold spatialRadiusSq affineCap1Embed
    simp only [fin4Select_one, fin4Select_two, fin4Select_three]
    rw [hz1]
    have h2 := capSignOut_sq_ge (z₀ 2) (mul_nonneg (le_of_lt hh0) hτ₂.1)
    have h3 := capSignOut_sq_ge (z₀ 3) (mul_nonneg (le_of_lt hh0) hτ₃.1)
    linarith
  have hs0_eq : (affineCap1Embed z₀ h τ₀ τ₂ τ₃ 0) ^ 2 =
      (z₀ 0 + capSign0 (z₀ 0) * (h * τ₀)) ^ 2 := by
    simp only [affineCap1Embed, fin4Select_zero]; ring
  change (affineCap1Embed z₀ h τ₀ τ₂ τ₃ 0) ^ 2 <
    spatialRadiusSq (affineCap1Embed z₀ h τ₀ τ₂ τ₃)
  rw [hs0_eq]
  have hr₀_sq : spatialRadius z₀ ^ 2 = spatialRadiusSq z₀ := by
    unfold spatialRadius; exact Real.sq_sqrt (le_of_lt hz₀.1)
  have hz₀_r : (z₀ 0) ^ 2 ≤ spatialRadius z₀ ^ 2 := by
    rw [hr₀_sq]; exact hz₀.2
  rcases hstrict with h0_oo | h2_pos | h3_pos
  · have hlt := capSign0_sq_lt (s := z₀ 0) (R := spatialRadius z₀) (d := h * τ₀)
      hz₀_r hR₀_ge1 (mul_pos hh0 h0_oo.1) (by nlinarith [h0_oo.2])
    rw [hr₀_sq] at hlt
    nlinarith [sq_nonneg (h * τ₂), sq_nonneg (h * τ₃)]
  · have hs_le := capSign0_sq_le (s := z₀ 0) (R := spatialRadius z₀) (d := h * τ₀)
      hz₀_r hR₀_ge1 (mul_nonneg (le_of_lt hh0) hτ₀.1) (by nlinarith [hτ₀.2])
    rw [hr₀_sq] at hs_le
    have hpos : 0 < (h * τ₂) ^ 2 := sq_pos_of_pos (mul_pos hh0 h2_pos)
    nlinarith [sq_nonneg (h * τ₃)]
  · have hs_le := capSign0_sq_le (s := z₀ 0) (R := spatialRadius z₀) (d := h * τ₀)
      hz₀_r hR₀_ge1 (mul_nonneg (le_of_lt hh0) hτ₀.1) (by nlinarith [hτ₀.2])
    rw [hr₀_sq] at hs_le
    have hpos : 0 < (h * τ₃) ^ 2 := sq_pos_of_pos (mul_pos hh0 h3_pos)
    nlinarith [sq_nonneg (h * τ₂)]

/-- Chain rule along an interior affine coordinate ray `τ ↦ z_base + (a * τ) • Pi.single α 1`. -/
theorem hasDerivAt_iteratedPDWithin_ray {F : Spacetime4 → ℝ} {M : ℝ}
    (hF : BoundedCkWithinRec 7 F M) (α : Fin 4) (I₀ : List (Fin 4))
    (z_base : Spacetime4) (a : ℝ) (p : ℕ) (hp : p + 1 + I₀.length ≤ 7)
    {τ : ℝ}
    (hint : z_base + (a * τ) • (Pi.single α (1 : ℝ) : Spacetime4) ∈ SelfSimilarDoubleConeInterior) :
    HasDerivAt
      (fun s : ℝ => a ^ p *
        iteratedPDWithin (List.replicate p α ++ I₀) F
          (z_base + (a * s) • (Pi.single α (1 : ℝ) : Spacetime4)))
      (a ^ (p + 1) *
        iteratedPDWithin (List.replicate (p + 1) α ++ I₀) F
          (z_base + (a * τ) • (Pi.single α (1 : ℝ) : Spacetime4)))
      τ := by
  let J := List.replicate p α ++ I₀
  let G := iteratedPDWithin J F
  have hJ_len : J.length = p + I₀.length := by simp [J]
  have h1_le : 1 ≤ 7 - J.length := by omega
  have hG_c1 : ContDiffOn ℝ 1 G SelfSimilarDoubleCone :=
    ((boundedCkWithinRec_iteratedPDWithin hF J (by omega)).of_le h1_le).contDiffOn
  let zτ := z_base + (a * τ) • (Pi.single α (1 : ℝ) : Spacetime4)
  have hnhds : SelfSimilarDoubleCone ∈ 𝓝 zτ :=
    Filter.mem_of_superset (isOpen_selfSimilarDoubleConeInterior.mem_nhds hint)
      (fun _ hz => ⟨hz.1, le_of_lt hz.2⟩)
  have hG_diff : DifferentiableAt ℝ G zτ :=
    ((hG_c1 zτ ⟨hint.1, le_of_lt hint.2⟩).contDiffAt hnhds).differentiableAt one_ne_zero
  have hray_d : HasDerivAt (fun s : ℝ => z_base + (a * s) • (Pi.single α (1 : ℝ) : Spacetime4))
      (a • (Pi.single α (1 : ℝ) : Spacetime4)) τ := by
    rw [hasDerivAt_pi]
    intro μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin := (((hasDerivAt_id τ).const_mul a).mul_const
      ((Pi.single α (1 : ℝ) : Spacetime4) μ)).const_add (z_base μ)
    simpa using hlin
  have hcomp := (hG_diff.hasFDerivAt.comp_hasDerivAt τ hray_d).const_mul (a ^ p)
  have hrep : List.replicate (p + 1) α ++ I₀ = α :: J := by
    simp [J, List.replicate_succ]
  rw [hrep]
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul]
  have hpd_eq : (fderiv ℝ G zτ) (Pi.single α (1 : ℝ)) =
      partialDerivWithin SelfSimilarDoubleCone G α zτ := by
    rw [partialDerivWithin_eq_partialDeriv_on_interior G α hint]
    rfl
  rw [hpd_eq]
  change a ^ p * (a * partialDerivWithin SelfSimilarDoubleCone G α zτ) =
    a ^ (p + 1) * partialDerivWithin SelfSimilarDoubleCone G α zτ
  ring

theorem exists_ibpKernel_567 {m j : ℕ} (hm5 : 5 ≤ m) (hm7 : m ≤ 7) (hj2 : j ≤ 2) :
    Nonempty (IBPKernel m j) := by
  have hm_cases : m = 5 ∨ m = 6 ∨ m = 7 := by omega
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hm_cases with rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl
  · exact nonempty_ibpKernel_5_0
  · exact nonempty_ibpKernel_5_1
  · exact nonempty_ibpKernel_5_2
  · exact nonempty_ibpKernel_6_0
  · exact nonempty_ibpKernel_6_1
  · exact nonempty_ibpKernel_6_2
  · exact nonempty_ibpKernel_7_0
  · exact nonempty_ibpKernel_7_1
  · exact nonempty_ibpKernel_7_2

/-- 1D interpolation step along coordinate `α` on `SelfSimilarDoubleCone`. -/
theorem abs_iteratedPDWithin_ray_zero_le {F : Spacetime4 → ℝ} {M : ℝ}
    (hF : BoundedCkWithinRec 7 F M) (hHom : IsZeroHomogOnCone F)
    (α : Fin 4) (I₀ : List (Fin 4)) (m j : ℕ)
    (hm5 : 5 ≤ m) (hm7 : m ≤ 7) (hj2 : j ≤ 2) (hmI : m + I₀.length ≤ 7)
    (z_base : Spacetime4) {σ h : ℝ} (hσ : |σ| = 1) (hh0 : 0 < h)
    (hcone : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      z_base + ((σ * h) * τ) • (Pi.single α (1 : ℝ) : Spacetime4) ∈ SelfSimilarDoubleCone ∧
        1 ≤ spatialRadius (z_base + ((σ * h) * τ) • (Pi.single α (1 : ℝ) : Spacetime4)))
    (hint : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      z_base + ((σ * h) * τ) • (Pi.single α (1 : ℝ) : Spacetime4) ∈ SelfSimilarDoubleConeInterior) :
    |iteratedPDWithin (List.replicate j α ++ I₀) F z_base| ≤
      110000000 * ((h ^ j)⁻¹ *
        (∫ τ in (0 : ℝ)..1,
          |iteratedPDWithin I₀ F
            (z_base + ((σ * h) * τ) • (Pi.single α (1 : ℝ) : Spacetime4))|) +
        h ^ (m - j) * M) := by
  obtain ⟨K⟩ := exists_ibpKernel_567 hm5 hm7 hj2
  have hm1 : 1 ≤ m := by omega
  have hjm : j < m := by omega
  have hjm1 : j < m + 1 := by omega
  have hM_nn : 0 ≤ M := hF.nonneg
  let a := σ * h
  have ha_abs : |a| = h := by dsimp [a]; rw [abs_mul, hσ, one_mul, abs_of_pos hh0]
  let ψ : Fin (m + 1) → ℝ → ℝ := fun p τ =>
    a ^ p.val * iteratedPDWithin (List.replicate p.val α ++ I₀) F
      (z_base + (a * τ) • (Pi.single α (1 : ℝ) : Spacetime4))
  have hcont : ∀ p : Fin (m + 1), ContinuousOn (ψ p) (Set.Icc 0 1) := by
    intro p
    let J := List.replicate p.val α ++ I₀
    have hJ : J.length ≤ 7 := by simp [J]; omega
    have hG_c0 : ContinuousOn (iteratedPDWithin J F) SelfSimilarDoubleCone :=
      (boundedCkWithinRec_iteratedPDWithin hF J hJ).contDiffOn.continuousOn
    have hray_c : Continuous (fun τ : ℝ =>
        z_base + (a * τ) • (Pi.single α (1 : ℝ) : Spacetime4)) := by
      rw [continuous_pi_iff]
      intro μ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    exact continuousOn_const.mul (hG_c0.comp hray_c.continuousOn fun τ hτ => (hcone τ hτ).1)
  have hderiv : ∀ p : Fin m, ∀ τ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (ψ p.castSucc) (ψ p.succ τ) τ := by
    intro p τ hτ
    exact hasDerivAt_iteratedPDWithin_ray hF α I₀ z_base a p.val (by omega) (hint τ hτ)
  have hM_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |ψ (Fin.last m) τ| ≤ h ^ m * M := by
    intro τ hτ
    dsimp only [ψ, Fin.val_last]
    rw [abs_mul, abs_pow, ha_abs]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hh0) m)
    exact abs_iteratedPDWithin_le_of_one_le_spatialRadius hF hHom (hcone τ hτ).1 (hcone τ hτ).2
      (List.replicate m α ++ I₀) (by simp; omega)
  have heval := K.abs_eval_zero_le hm1 hjm ψ (mul_nonneg (pow_nonneg (le_of_lt hh0) m) hM_nn)
    hcont hderiv hM_bd
  have hψj0 : |ψ ⟨j, hjm1⟩ 0| = h ^ j * |iteratedPDWithin (List.replicate j α ++ I₀) F z_base| := by
    dsimp only [ψ]
    simp only [mul_zero, zero_smul, add_zero, abs_mul, abs_pow, ha_abs]
  have hψ0 : (fun τ => |ψ 0 τ|) =
      fun τ => |iteratedPDWithin I₀ F
        (z_base + (a * τ) • (Pi.single α (1 : ℝ) : Spacetime4))| := by
    funext τ; dsimp only [ψ]; simp
  rw [hψj0, hψ0] at heval
  have hhj_pos : 0 < h ^ j := pow_pos hh0 j
  have hhj_ne : h ^ j ≠ 0 := ne_of_gt hhj_pos
  have hmul := mul_le_mul_of_nonneg_left heval (inv_nonneg.mpr (le_of_lt hhj_pos))
  have hl : (h ^ j)⁻¹ * (h ^ j * |iteratedPDWithin (List.replicate j α ++ I₀) F z_base|) =
      |iteratedPDWithin (List.replicate j α ++ I₀) F z_base| := by
    rw [← mul_assoc, inv_mul_cancel₀ hhj_ne, one_mul]
  have hpow_sub : (h ^ j)⁻¹ * (h ^ m * M) = h ^ (m - j) * M := by
    have hm_split : m = (m - j) + j := by omega
    conv_lhs => arg 2; arg 1; rw [hm_split, pow_add]
    field_simp [hhj_ne]
  rw [hl] at hmul
  calc |iteratedPDWithin (List.replicate j α ++ I₀) F z_base|
      ≤ (h ^ j)⁻¹ * (110000000 * ((∫ τ in (0 : ℝ)..1,
          |iteratedPDWithin I₀ F (z_base + (a * τ) • (Pi.single α (1 : ℝ) : Spacetime4))|) +
          h ^ m * M)) := hmul
    _ = 110000000 * ((h ^ j)⁻¹ * (∫ τ in (0 : ℝ)..1,
          |iteratedPDWithin I₀ F (z_base + (a * τ) • (Pi.single α (1 : ℝ) : Spacetime4))|) +
          (h ^ j)⁻¹ * (h ^ m * M)) := by ring
    _ = 110000000 * ((h ^ j)⁻¹ * (∫ τ in (0 : ℝ)..1,
          |iteratedPDWithin I₀ F (z_base + (a * τ) • (Pi.single α (1 : ℝ) : Spacetime4))|) +
          h ^ (m - j) * M) := by rw [hpow_sub]

/-- Three-step `{0, 2, 3}` triangular `7`-derivative cube interpolation at `z₀` (`z₀ 1 = 1`):
for any `(j₀, j₂, j₃)` with `j₀ + j₂ + j₃ ≤ 2` and `0 < h ≤ 1 / 2`,
`|iteratedPDWithin (replicate j₀ 0 ++ replicate j₂ 2 ++ replicate j₃ 3) F z₀|` is bounded by
`2 * 10 ^ 24 * ((h ^ 2)⁻¹ * ∫_0^1 ∫_0^1 ∫_0^1 |F(Z(τ₀, τ₂, τ₃))| + h ^ 5 * M)`. -/
theorem abs_iteratedPDWithin_cap1_023_le {F : Spacetime4 → ℝ} {M : ℝ}
    (hF : BoundedCkWithinRec 7 F M) (hHom : IsZeroHomogOnCone F)
    {z₀ : Spacetime4} (hz₀ : z₀ ∈ SelfSimilarDoubleCone) (hz1 : z₀ 1 = 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (j₀ j₂ j₃ : ℕ) (hj : j₀ + j₂ + j₃ ≤ 2) :
    |iteratedPDWithin
      (List.replicate j₀ (0 : Fin 4) ++
        (List.replicate j₂ (2 : Fin 4) ++ List.replicate j₃ (3 : Fin 4))) F z₀| ≤
      (2 * 10 ^ 24 : ℝ) *
        ((h ^ 2)⁻¹ *
          (∫ τ₀ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1,
            |F (affineCap1Embed z₀ h τ₀ τ₂ τ₃)|) +
          h ^ 5 * M) := by
  have hM_nn : 0 ≤ M := hF.nonneg
  have hh_le1 : h ≤ 1 := by linarith
  have hpow_ge : ∀ {a b : ℕ}, a ≤ b → h ^ b ≤ h ^ a :=
    fun hab => pow_le_pow_of_le_one (le_of_lt hh0) hh_le1 hab
  have hinv_le : ∀ {a b : ℕ}, a ≤ b → (h ^ a)⁻¹ ≤ (h ^ b)⁻¹ :=
    fun hab => inv_anti₀ (pow_pos hh0 _) (hpow_ge hab)
  let I₂₃ := List.replicate j₂ (2 : Fin 4) ++ List.replicate j₃ (3 : Fin 4)
  let I₃ := List.replicate j₃ (3 : Fin 4)
  have hZ000 : affineCap1Embed z₀ h 0 0 0 =
      fin4Select (z₀ 0) (z₀ 1) (z₀ 2) (z₀ 3) := by
    simp [affineCap1Embed, hz1]
  have hfin4_id : ∀ y : Spacetime4, fin4Select (y 0) (y 1) (y 2) (y 3) = y := by
    intro y; ext μ; fin_cases μ <;> rfl
  have hray0 : ∀ τ₀ : ℝ,
      z₀ + ((capSign0 (z₀ 0) * h) * τ₀) • (Pi.single (0 : Fin 4) (1 : ℝ) : Spacetime4) =
      affineCap1Embed z₀ h τ₀ 0 0 := by
    intro τ₀; ext μ; fin_cases μ <;> simp [affineCap1Embed, hz1, mul_assoc]
  have hray2 : ∀ τ₀ τ₂ : ℝ,
      affineCap1Embed z₀ h τ₀ 0 0 +
        ((capSignOut (z₀ 2) * h) * τ₂) • (Pi.single (2 : Fin 4) (1 : ℝ) : Spacetime4) =
      affineCap1Embed z₀ h τ₀ τ₂ 0 := by
    intro τ₀ τ₂; ext μ; fin_cases μ <;> simp [affineCap1Embed, mul_assoc]
  have hray3 : ∀ τ₀ τ₂ τ₃ : ℝ,
      affineCap1Embed z₀ h τ₀ τ₂ 0 +
        ((capSignOut (z₀ 3) * h) * τ₃) • (Pi.single (3 : Fin 4) (1 : ℝ) : Spacetime4) =
      affineCap1Embed z₀ h τ₀ τ₂ τ₃ := by
    intro τ₀ τ₂ τ₃; ext μ; fin_cases μ <;> simp [affineCap1Embed, mul_assoc]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  -- Step 1: τ₀ ray of order m₀ = 7 - j₂ - j₃
  have hstep1 := abs_iteratedPDWithin_ray_zero_le hF hHom 0 I₂₃ (7 - j₂ - j₃) j₀
    (by omega) (by omega) (by omega) (by simp [I₂₃]; omega)
    z₀ (abs_capSign0 (z₀ 0)) hh0
    (fun τ₀ hτ₀ => by
      rw [hray0 τ₀]
      exact affineCap1Embed_mem_cone hz₀ hz1 hh0 hh1 hτ₀ h0_mem h0_mem)
    (fun τ₀ hτ₀ => by
      rw [hray0 τ₀]
      exact affineCap1Embed_mem_interior hz₀ hz1 hh0 hh1
        ⟨le_of_lt hτ₀.1, le_of_lt hτ₀.2⟩ h0_mem h0_mem (Or.inl hτ₀))
  simp_rw [hray0] at hstep1
  -- Step 2: for each τ₀ ∈ [0, 1], τ₂ ray of order m₂ = 7 - j₃
  have hstep2 : ∀ τ₀ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedPDWithin I₂₃ F (affineCap1Embed z₀ h τ₀ 0 0)| ≤
        110000000 * ((h ^ j₂)⁻¹ *
          (∫ τ₂ in (0 : ℝ)..1, |iteratedPDWithin I₃ F (affineCap1Embed z₀ h τ₀ τ₂ 0)|) +
          h ^ (7 - j₃ - j₂) * M) := by
    intro τ₀ hτ₀
    have h2 := abs_iteratedPDWithin_ray_zero_le hF hHom 2 I₃ (7 - j₃) j₂
      (by omega) (by omega) (by omega) (by simp [I₃]; omega)
      (affineCap1Embed z₀ h τ₀ 0 0) (abs_capSignOut (z₀ 2)) hh0
      (fun τ₂ hτ₂ => by
        rw [hray2 τ₀ τ₂]
        exact affineCap1Embed_mem_cone hz₀ hz1 hh0 hh1 hτ₀ hτ₂ h0_mem)
      (fun τ₂ hτ₂ => by
        rw [hray2 τ₀ τ₂]
        exact affineCap1Embed_mem_interior hz₀ hz1 hh0 hh1
          hτ₀ ⟨le_of_lt hτ₂.1, le_of_lt hτ₂.2⟩ h0_mem (Or.inr (Or.inl hτ₂.1)))
    simpa only [I₂₃, hray2] using h2
  -- Step 3: for each τ₀, τ₂ ∈ [0, 1], τ₃ ray of order m₃ = 7
  have hstep3 : ∀ τ₀ ∈ Set.Icc (0 : ℝ) 1, ∀ τ₂ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedPDWithin I₃ F (affineCap1Embed z₀ h τ₀ τ₂ 0)| ≤
        110000000 * ((h ^ j₃)⁻¹ *
          (∫ τ₃ in (0 : ℝ)..1, |F (affineCap1Embed z₀ h τ₀ τ₂ τ₃)|) +
          h ^ (7 - j₃) * M) := by
    intro τ₀ hτ₀ τ₂ hτ₂
    have h3 := abs_iteratedPDWithin_ray_zero_le hF hHom 3 [] 7 j₃
      (by omega) (by omega) (by omega) (by simp)
      (affineCap1Embed z₀ h τ₀ τ₂ 0) (abs_capSignOut (z₀ 3)) hh0
      (fun τ₃ hτ₃ => by
        rw [hray3 τ₀ τ₂ τ₃]
        exact affineCap1Embed_mem_cone hz₀ hz1 hh0 hh1 hτ₀ hτ₂ hτ₃)
      (fun τ₃ hτ₃ => by
        rw [hray3 τ₀ τ₂ τ₃]
        exact affineCap1Embed_mem_interior hz₀ hz1 hh0 hh1
          hτ₀ hτ₂ ⟨le_of_lt hτ₃.1, le_of_lt hτ₃.2⟩ (Or.inr (Or.inr hτ₃.1)))
    have hnil : List.replicate j₃ (3 : Fin 4) ++ [] = I₃ := by simp [I₃]
    rw [hnil] at h3
    simpa only [iteratedPDWithin_nil, hray3] using h3
  -- Continuity of joint integrands on [0, 1]^3 for intervalIntegral monotonicity:
  let cube := Set.Icc (0 : ℝ) 1
  have hF_c0 : ContinuousOn F SelfSimilarDoubleCone := hF.contDiffOn.continuousOn
  have hI3_c0 : ContinuousOn (iteratedPDWithin I₃ F) SelfSimilarDoubleCone :=
    (boundedCkWithinRec_iteratedPDWithin hF I₃ (by simp [I₃]; omega)).contDiffOn.continuousOn
  have hI23_c0 : ContinuousOn (iteratedPDWithin I₂₃ F) SelfSimilarDoubleCone :=
    (boundedCkWithinRec_iteratedPDWithin hF I₂₃ (by simp [I₂₃]; omega)).contDiffOn.continuousOn
  have hemb_cont : Continuous (fun p : ℝ × ℝ × ℝ => affineCap1Embed z₀ h p.1 p.2.1 p.2.2) := by
    rw [continuous_pi_iff]
    intro μ; fin_cases μ <;> (simp [affineCap1Embed]; fun_prop)
  have hint3_cont : ContinuousOn
      (fun p : ℝ × ℝ => ∫ τ₃ in (0 : ℝ)..1, |F (affineCap1Embed z₀ h p.1 p.2 τ₃)|)
      (cube ×ˢ cube) := by
    refine continuousOn_parametric_intervalIntegral (by norm_num) ?_
    refine continuous_abs.comp_continuousOn (hF_c0.comp ?_ ?_)
    · exact hemb_cont.comp (continuous_fst.fst.prodMk
        (continuous_fst.snd.prodMk continuous_snd)) |>.continuousOn
    · rintro ⟨⟨τ₀, τ₂⟩, τ₃⟩ ⟨⟨h0, h2⟩, h3⟩
      exact (affineCap1Embed_mem_cone hz₀ hz1 hh0 hh1 h0 h2 h3).1
  have hint23_cont : ContinuousOn
      (fun τ₀ : ℝ => ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1,
        |F (affineCap1Embed z₀ h τ₀ τ₂ τ₃)|) cube :=
    continuousOn_parametric_intervalIntegral (by norm_num) hint3_cont
  -- Integrate hstep3 over τ₂ ∈ [0, 1], then hstep2 over τ₀ ∈ [0, 1]:
  have hint2_le : ∀ τ₀ ∈ cube,
      (∫ τ₂ in (0 : ℝ)..1, |iteratedPDWithin I₃ F (affineCap1Embed z₀ h τ₀ τ₂ 0)|) ≤
        110000000 * ((h ^ j₃)⁻¹ *
          (∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1, |F (affineCap1Embed z₀ h τ₀ τ₂ τ₃)|) +
          h ^ (7 - j₃) * M) := by
    intro τ₀ hτ₀
    have hl_int : IntervalIntegrable
        (fun τ₂ => |iteratedPDWithin I₃ F (affineCap1Embed z₀ h τ₀ τ₂ 0)|) volume 0 1 := by
      refine intervalIntegrable_of_continuousOn_Icc (by norm_num) ?_
      refine continuous_abs.comp_continuousOn (hI3_c0.comp ?_ fun τ₂ hτ₂ =>
        (affineCap1Embed_mem_cone hz₀ hz1 hh0 hh1 hτ₀ hτ₂ h0_mem).1)
      exact (hemb_cont.comp (continuous_const.prodMk
        (continuous_id.prodMk continuous_const))).continuousOn
    have hr_sub : IntervalIntegrable
        (fun τ₂ => ∫ τ₃ in (0 : ℝ)..1, |F (affineCap1Embed z₀ h τ₀ τ₂ τ₃)|) volume 0 1 := by
      refine intervalIntegrable_of_continuousOn_Icc (by norm_num) ?_
      exact hint3_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ₂ hτ₂ => ⟨hτ₀, hτ₂⟩
    have hm_int := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hl_int
      (((hr_sub.const_mul (h ^ j₃)⁻¹).add intervalIntegrable_const).const_mul 110000000)
      (fun τ₂ hτ₂ => hstep3 τ₀ hτ₀ τ₂ hτ₂)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hr_sub.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul] at hm_int
    simpa using hm_int
  have hint1_le :
      (∫ τ₀ in (0 : ℝ)..1, |iteratedPDWithin I₂₃ F (affineCap1Embed z₀ h τ₀ 0 0)|) ≤
        110000000 * ((h ^ j₂)⁻¹ * (110000000 * ((h ^ j₃)⁻¹ *
          (∫ τ₀ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1,
            |F (affineCap1Embed z₀ h τ₀ τ₂ τ₃)|) +
          h ^ (7 - j₃) * M)) +
          h ^ (7 - j₃ - j₂) * M) := by
    have hl_int : IntervalIntegrable
        (fun τ₀ => |iteratedPDWithin I₂₃ F (affineCap1Embed z₀ h τ₀ 0 0)|) volume 0 1 := by
      refine intervalIntegrable_of_continuousOn_Icc (by norm_num) ?_
      refine continuous_abs.comp_continuousOn (hI23_c0.comp ?_ fun τ₀ hτ₀ =>
        (affineCap1Embed_mem_cone hz₀ hz1 hh0 hh1 hτ₀ h0_mem h0_mem).1)
      exact (hemb_cont.comp (continuous_id.prodMk
        (continuous_const.prodMk continuous_const))).continuousOn
    have hr_sub : IntervalIntegrable
        (fun τ₀ => ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1,
          |F (affineCap1Embed z₀ h τ₀ τ₂ τ₃)|) volume 0 1 :=
      intervalIntegrable_of_continuousOn_Icc (by norm_num) hint23_cont
    have hpt : ∀ τ₀ ∈ cube,
        |iteratedPDWithin I₂₃ F (affineCap1Embed z₀ h τ₀ 0 0)| ≤
          110000000 * ((h ^ j₂)⁻¹ * (110000000 * ((h ^ j₃)⁻¹ *
            (∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1, |F (affineCap1Embed z₀ h τ₀ τ₂ τ₃)|) +
            h ^ (7 - j₃) * M)) + h ^ (7 - j₃ - j₂) * M) := by
      intro τ₀ hτ₀
      have a := hstep2 τ₀ hτ₀
      have b := hint2_le τ₀ hτ₀
      have hpos2 : 0 ≤ (h ^ j₂)⁻¹ := inv_nonneg.mpr (pow_nonneg (le_of_lt hh0) _)
      nlinarith
    have hr_int : IntervalIntegrable
        (fun τ₀ => 110000000 * ((h ^ j₂)⁻¹ * (110000000 * ((h ^ j₃)⁻¹ *
          (∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1, |F (affineCap1Embed z₀ h τ₀ τ₂ τ₃)|) +
          h ^ (7 - j₃) * M)) + h ^ (7 - j₃ - j₂) * M)) volume 0 1 := by
      exact (((((hr_sub.const_mul (h ^ j₃)⁻¹).add intervalIntegrable_const).const_mul
        110000000).const_mul (h ^ j₂)⁻¹).add intervalIntegrable_const).const_mul 110000000
    have hm_int := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hl_int hr_int hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add _ intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hr_sub.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul] at hm_int
    · simpa using hm_int
    · exact (((hr_sub.const_mul (h ^ j₃)⁻¹).add intervalIntegrable_const).const_mul
        110000000).const_mul (h ^ j₂)⁻¹
  -- Combine Step 1 + hint1_le and compare powers of h with h⁻² and h⁵:
  let J_int := ∫ τ₀ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1,
    |F (affineCap1Embed z₀ h τ₀ τ₂ τ₃)|
  have hJ_nn : 0 ≤ J_int := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun τ₀ _ =>
      intervalIntegral.integral_nonneg (by norm_num) fun τ₂ _ =>
        intervalIntegral.integral_nonneg (by norm_num) fun τ₃ _ => abs_nonneg _
  have hinv_prod : (h ^ j₀)⁻¹ * ((h ^ j₂)⁻¹ * (h ^ j₃)⁻¹) ≤ (h ^ 2)⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
    exact hinv_le (by omega)
  have hexp1 : (h ^ j₀)⁻¹ * ((h ^ j₂)⁻¹ * h ^ (7 - j₃)) ≤ h ^ 5 := by
    have hsplit : 7 - j₃ = (7 - j₃ - j₂ - j₀) + j₂ + j₀ := by omega
    rw [hsplit, pow_add, pow_add]
    have hj2_ne : h ^ j₂ ≠ 0 := ne_of_gt (pow_pos hh0 _)
    have hj0_ne : h ^ j₀ ≠ 0 := ne_of_gt (pow_pos hh0 _)
    have heq : (h ^ j₀)⁻¹ * ((h ^ j₂)⁻¹ * (h ^ (7 - j₃ - j₂ - j₀) * h ^ j₂ * h ^ j₀)) =
        h ^ (7 - j₃ - j₂ - j₀) := by
      field_simp [hj2_ne, hj0_ne]
    rw [heq]
    exact hpow_ge (by omega)
  have hexp2 : (h ^ j₀)⁻¹ * h ^ (7 - j₃ - j₂) ≤ h ^ 5 := by
    have hsplit : 7 - j₃ - j₂ = (7 - j₃ - j₂ - j₀) + j₀ := by omega
    rw [hsplit, pow_add]
    have hj0_ne : h ^ j₀ ≠ 0 := ne_of_gt (pow_pos hh0 _)
    have heq : (h ^ j₀)⁻¹ * (h ^ (7 - j₃ - j₂ - j₀) * h ^ j₀) = h ^ (7 - j₃ - j₂ - j₀) := by
      field_simp [hj0_ne]
    rw [heq]
    exact hpow_ge (by omega)
  have hexp3 : h ^ (7 - j₂ - j₃ - j₀) ≤ h ^ 5 := hpow_ge (by omega)
  have hpos0 : 0 ≤ (h ^ j₀)⁻¹ := inv_nonneg.mpr (pow_nonneg (le_of_lt hh0) _)
  have hc1 := mul_le_mul_of_nonneg_left hint1_le hpos0
  have hp_J := mul_le_mul_of_nonneg_right hinv_prod hJ_nn
  have hp_M1 := mul_le_mul_of_nonneg_right hexp1 hM_nn
  have hp_M2 := mul_le_mul_of_nonneg_right hexp2 hM_nn
  have hp_M3 := mul_le_mul_of_nonneg_right hexp3 hM_nn
  have hZ_eq : affineCap1Embed z₀ h 0 0 0 = z₀ := by
    ext μ; fin_cases μ <;> simp [affineCap1Embed, hz1]
  have hstep1' :
      |iteratedPDWithin (List.replicate j₀ 0 ++ I₂₃) F z₀| ≤
        110000000 * ((h ^ j₀)⁻¹ *
          (∫ τ₀ in (0 : ℝ)..1, |iteratedPDWithin I₂₃ F (affineCap1Embed z₀ h τ₀ 0 0)|) +
          h ^ (7 - j₂ - j₃ - j₀) * M) := hstep1
  have hc1' :
      (h ^ j₀)⁻¹ * (∫ τ₀ in (0 : ℝ)..1, |iteratedPDWithin I₂₃ F (affineCap1Embed z₀ h τ₀ 0 0)|) ≤
        110000000 ^ 2 * (((h ^ j₀)⁻¹ * ((h ^ j₂)⁻¹ * (h ^ j₃)⁻¹)) * J_int) +
        110000000 ^ 2 * (((h ^ j₀)⁻¹ * ((h ^ j₂)⁻¹ * h ^ (7 - j₃))) * M) +
        110000000 * (((h ^ j₀)⁻¹ * h ^ (7 - j₃ - j₂)) * M) := by
    dsimp only [J_int]
    linarith [hc1]
  have hJ_term_nn : 0 ≤ (h ^ 2)⁻¹ * J_int :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hh0) 2)) hJ_nn
  have hM_term_nn : 0 ≤ h ^ 5 * M :=
    mul_nonneg (pow_nonneg (le_of_lt hh0) 5) hM_nn
  change |iteratedPDWithin (List.replicate j₀ 0 ++ I₂₃) F z₀| ≤
    (2 * 10 ^ 24 : ℝ) * ((h ^ 2)⁻¹ * J_int + h ^ 5 * M)
  linarith [hstep1', hc1', hp_J, hp_M1, hp_M2, hp_M3, hJ_term_nn, hM_term_nn]

/-- Euler reconstruction of all `≤ 2`-order intrinsic partial derivatives at `x ∈ W₁` with
`1 / 2 ≤ x 1` from the `{0, 2, 3}` affine-cube bound at `z₀ = (x 1)⁻¹ • x`. -/
theorem abs_iteratedPDWithin_x1_cap_le_l1 {F : Spacetime4 → ℝ} {M : ℝ}
    (hF : BoundedCkWithinRec 7 F M) (hHom : IsZeroHomogOnCone F)
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) (hx1 : 1 / 2 ≤ x 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    let z₀ := (x 1)⁻¹ • x
    let J_int := ∫ τ₀ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1,
      |F (affineCap1Embed z₀ h τ₀ τ₂ τ₃)|
    ∀ I : List (Fin 4), I.length ≤ 2 →
      |iteratedPDWithin I F x| ≤
        (4 * 10 ^ 26 : ℝ) * ((h ^ 2)⁻¹ * J_int + h ^ 5 * M) := by
  intro z₀ J_int
  have hx_cone : x ∈ SelfSimilarDoubleCone :=
    unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
  have hx1_pos : 0 < x 1 := by linarith
  have hx1_le1 : x 1 ≤ 1 := by
    have hr2 := hx.1
    unfold spatialRadiusSq at hr2
    nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  let c₀ := (x 1)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hx1_pos
  have hc₀_ge1 : 1 ≤ c₀ := by
    dsimp [c₀]; rw [one_le_inv₀ hx1_pos]; exact hx1_le1
  have hc₀_le2 : c₀ ≤ 2 := by
    dsimp [c₀]; rw [inv_le_comm₀ hx1_pos two_pos]; norm_num at hx1 ⊢; linarith
  have hz₀_cone : z₀ ∈ SelfSimilarDoubleCone := smul_mem_selfSimilarDoubleCone hx_cone hc₀_pos
  have hz1 : z₀ 1 = 1 := by dsimp [z₀]; exact inv_mul_cancel₀ (ne_of_gt hx1_pos)
  have hz₀_abs : ∀ μ : Fin 4, |z₀ μ| ≤ 2 := by
    intro μ
    have hx_abs : |x μ| ≤ 1 := by
      have hr2 := hx.1; unfold spatialRadiusSq at hr2
      fin_cases μ
      · exact hx.2
      · change |x 1| ≤ 1; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
      · change |x 2| ≤ 1; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]
      · change |x 3| ≤ 1; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    dsimp [z₀]
    rw [abs_mul, abs_of_pos hc₀_pos]
    calc c₀ * |x μ| ≤ 2 * 1 := mul_le_mul hc₀_le2 hx_abs (abs_nonneg _) (by norm_num)
      _ = 2 := mul_one _
  let E_cap := (2 * 10 ^ 24 : ℝ) * ((h ^ 2)⁻¹ * J_int + h ^ 5 * M)
  have h023 := fun j₀ j₂ j₃ (hj : j₀ + j₂ + j₃ ≤ 2) =>
    abs_iteratedPDWithin_cap1_023_le hF hHom hz₀_cone hz1 hh0 hh1 j₀ j₂ j₃ hj
  have hF_c2 : ContDiffOn ℝ 2 F SelfSimilarDoubleCone := (hF.of_le (by norm_num)).contDiffOn
  -- 0th order at z₀:
  have hb0 : |F z₀| ≤ E_cap := by
    simpa using h023 0 0 0 (by omega)
  have hE_nn : 0 ≤ E_cap := le_trans (abs_nonneg _) hb0
  -- 1st order in {0, 2, 3} at z₀:
  have hb1_0 : |partialDerivWithin SelfSimilarDoubleCone F 0 z₀| ≤ E_cap := by
    simpa using h023 1 0 0 (by omega)
  have hb1_2 : |partialDerivWithin SelfSimilarDoubleCone F 2 z₀| ≤ E_cap := by
    simpa using h023 0 1 0 (by omega)
  have hb1_3 : |partialDerivWithin SelfSimilarDoubleCone F 3 z₀| ≤ E_cap := by
    simpa using h023 0 0 1 (by omega)
  -- 1st order in 1 at z₀ via Euler identity:
  have hb1_1 : |partialDerivWithin SelfSimilarDoubleCone F 1 z₀| ≤ 6 * E_cap := by
    have heu := hHom z₀ hz₀_cone
    simp only [Fin.sum_univ_four, hz1, one_mul] at heu
    have heq : partialDerivWithin SelfSimilarDoubleCone F 1 z₀ =
        -(z₀ 0 * partialDerivWithin SelfSimilarDoubleCone F 0 z₀ +
          z₀ 2 * partialDerivWithin SelfSimilarDoubleCone F 2 z₀ +
          z₀ 3 * partialDerivWithin SelfSimilarDoubleCone F 3 z₀) := by linarith
    rw [heq, abs_neg]
    have t0 : |z₀ 0 * partialDerivWithin SelfSimilarDoubleCone F 0 z₀| ≤ 2 * E_cap := by
      rw [abs_mul]; exact mul_le_mul (hz₀_abs 0) hb1_0 (abs_nonneg _) (by norm_num)
    have t2 : |z₀ 2 * partialDerivWithin SelfSimilarDoubleCone F 2 z₀| ≤ 2 * E_cap := by
      rw [abs_mul]; exact mul_le_mul (hz₀_abs 2) hb1_2 (abs_nonneg _) (by norm_num)
    have t3 : |z₀ 3 * partialDerivWithin SelfSimilarDoubleCone F 3 z₀| ≤ 2 * E_cap := by
      rw [abs_mul]; exact mul_le_mul (hz₀_abs 3) hb1_3 (abs_nonneg _) (by norm_num)
    linarith [abs_add_le (z₀ 0 * partialDerivWithin SelfSimilarDoubleCone F 0 z₀ +
        z₀ 2 * partialDerivWithin SelfSimilarDoubleCone F 2 z₀)
      (z₀ 3 * partialDerivWithin SelfSimilarDoubleCone F 3 z₀),
      abs_add_le (z₀ 0 * partialDerivWithin SelfSimilarDoubleCone F 0 z₀)
        (z₀ 2 * partialDerivWithin SelfSimilarDoubleCone F 2 z₀)]
  have hb1_all : ∀ α : Fin 4, |partialDerivWithin SelfSimilarDoubleCone F α z₀| ≤ 6 * E_cap := by
    intro α
    fin_cases α
    · change |partialDerivWithin SelfSimilarDoubleCone F 0 z₀| ≤ 6 * E_cap; linarith
    · change |partialDerivWithin SelfSimilarDoubleCone F 1 z₀| ≤ 6 * E_cap; linarith
    · change |partialDerivWithin SelfSimilarDoubleCone F 2 z₀| ≤ 6 * E_cap; linarith
    · change |partialDerivWithin SelfSimilarDoubleCone F 3 z₀| ≤ 6 * E_cap; linarith
  -- 2nd order in {0, 2, 3} × {0, 2, 3} at z₀ (using symmetry of mixed partials):
  have hcomm : ∀ α β : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone
        (partialDerivWithin SelfSimilarDoubleCone F α) β z₀ =
      partialDerivWithin SelfSimilarDoubleCone
        (partialDerivWithin SelfSimilarDoubleCone F β) α z₀ :=
    fun α β => partialDerivWithin_cone_comm hF_c2 α β z₀ hz₀_cone
  have hb2_00 : |iteratedPDWithin [0, 0] F z₀| ≤ E_cap := by simpa using h023 2 0 0 (by omega)
  have hb2_02 : |iteratedPDWithin [0, 2] F z₀| ≤ E_cap := by simpa using h023 1 1 0 (by omega)
  have hb2_03 : |iteratedPDWithin [0, 3] F z₀| ≤ E_cap := by simpa using h023 1 0 1 (by omega)
  have hb2_22 : |iteratedPDWithin [2, 2] F z₀| ≤ E_cap := by simpa using h023 0 2 0 (by omega)
  have hb2_23 : |iteratedPDWithin [2, 3] F z₀| ≤ E_cap := by simpa using h023 0 1 1 (by omega)
  have hb2_33 : |iteratedPDWithin [3, 3] F z₀| ≤ E_cap := by simpa using h023 0 0 2 (by omega)
  have hb2_20 : |iteratedPDWithin [2, 0] F z₀| ≤ E_cap := by
    simpa only [iteratedPDWithin_cons, iteratedPDWithin_nil, hcomm 0 2] using hb2_02
  have hb2_30 : |iteratedPDWithin [3, 0] F z₀| ≤ E_cap := by
    simpa only [iteratedPDWithin_cons, iteratedPDWithin_nil, hcomm 0 3] using hb2_03
  have hb2_32 : |iteratedPDWithin [3, 2] F z₀| ≤ E_cap := by
    simpa only [iteratedPDWithin_cons, iteratedPDWithin_nil, hcomm 2 3] using hb2_23
  -- Differentiated Euler identity at z₀ for every β : Fin 4:
  have heuler2 : ∀ β : Fin 4,
      iteratedPDWithin [β, 1] F z₀ =
        -(partialDerivWithin SelfSimilarDoubleCone F β z₀ +
          z₀ 0 * iteratedPDWithin [β, 0] F z₀ +
          z₀ 2 * iteratedPDWithin [β, 2] F z₀ +
          z₀ 3 * iteratedPDWithin [β, 3] F z₀) := by
    intro β
    have hpd0 : partialDerivWithin SelfSimilarDoubleCone
        (fun y => ∑ γ : Fin 4, y γ * partialDerivWithin SelfSimilarDoubleCone F γ y) β z₀ = 0 := by
      rw [partialDerivWithin_cone_congr hHom hz₀_cone β, partialDerivWithin_const]
    have hd1_c1 : ∀ γ : Fin 4,
        ContDiffOn ℝ 1 (partialDerivWithin SelfSimilarDoubleCone F γ) SelfSimilarDoubleCone :=
      fun γ => contDiffOn_partialDerivWithin_succ (n := 1) hF_c2 γ
    rw [partialDerivWithin_cone_fin4_sum_fn
      (fun γ => (contDiffOn_coord 1 γ).mul (hd1_c1 γ)) β z₀ hz₀_cone] at hpd0
    have hterm : ∀ γ : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone
          (fun y => y γ * partialDerivWithin SelfSimilarDoubleCone F γ y) β z₀ =
        (if β = γ then (1 : ℝ) else 0) * partialDerivWithin SelfSimilarDoubleCone F γ z₀ +
          z₀ γ * iteratedPDWithin [β, γ] F z₀ := by
      intro γ
      rw [partialDerivWithin_cone_mul_fn (contDiffOn_coord 1 γ) (hd1_c1 γ) β z₀ hz₀_cone,
        partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone z₀ hz₀_cone) γ β]
      rfl
    simp only [hterm, Fin.sum_univ_four, hz1, one_mul] at hpd0
    fin_cases β <;>
      (simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
         Fin.isValue, Fin.reduceEq, ↓reduceIte] at hpd0 ⊢
       linarith)
  have hb2_b1 : ∀ β : Fin 4, β ≠ 1 → |iteratedPDWithin [β, 1] F z₀| ≤ 7 * E_cap := by
    intro β hne
    rw [heuler2 β, abs_neg]
    have h1_b : |partialDerivWithin SelfSimilarDoubleCone F β z₀| ≤ E_cap := by
      fin_cases β
      · exact hb1_0
      · exact absurd rfl hne
      · exact hb1_2
      · exact hb1_3
    have h_b0 : |iteratedPDWithin [β, 0] F z₀| ≤ E_cap := by
      fin_cases β
      · exact hb2_00
      · exact absurd rfl hne
      · exact hb2_20
      · exact hb2_30
    have h_b2 : |iteratedPDWithin [β, 2] F z₀| ≤ E_cap := by
      fin_cases β
      · exact hb2_02
      · exact absurd rfl hne
      · exact hb2_22
      · exact hb2_32
    have h_b3 : |iteratedPDWithin [β, 3] F z₀| ≤ E_cap := by
      fin_cases β
      · exact hb2_03
      · exact absurd rfl hne
      · exact hb2_23
      · exact hb2_33
    have t0 : |z₀ 0 * iteratedPDWithin [β, 0] F z₀| ≤ 2 * E_cap := by
      rw [abs_mul]; exact mul_le_mul (hz₀_abs 0) h_b0 (abs_nonneg _) (by norm_num)
    have t2 : |z₀ 2 * iteratedPDWithin [β, 2] F z₀| ≤ 2 * E_cap := by
      rw [abs_mul]; exact mul_le_mul (hz₀_abs 2) h_b2 (abs_nonneg _) (by norm_num)
    have t3 : |z₀ 3 * iteratedPDWithin [β, 3] F z₀| ≤ 2 * E_cap := by
      rw [abs_mul]; exact mul_le_mul (hz₀_abs 3) h_b3 (abs_nonneg _) (by norm_num)
    have s1 := abs_add_le (partialDerivWithin SelfSimilarDoubleCone F β z₀)
      (z₀ 0 * iteratedPDWithin [β, 0] F z₀)
    have s2 := abs_add_le (partialDerivWithin SelfSimilarDoubleCone F β z₀ +
      z₀ 0 * iteratedPDWithin [β, 0] F z₀) (z₀ 2 * iteratedPDWithin [β, 2] F z₀)
    have s3 := abs_add_le (partialDerivWithin SelfSimilarDoubleCone F β z₀ +
      z₀ 0 * iteratedPDWithin [β, 0] F z₀ + z₀ 2 * iteratedPDWithin [β, 2] F z₀)
      (z₀ 3 * iteratedPDWithin [β, 3] F z₀)
    linarith
  have hb2_1b : ∀ β : Fin 4, β ≠ 1 → |iteratedPDWithin [1, β] F z₀| ≤ 7 * E_cap := by
    intro β hne
    simpa only [iteratedPDWithin_cons, iteratedPDWithin_nil, hcomm β 1] using hb2_b1 β hne
  have hb2_11 : |iteratedPDWithin [1, 1] F z₀| ≤ 48 * E_cap := by
    rw [heuler2 1, abs_neg]
    have t0 : |z₀ 0 * iteratedPDWithin [1, 0] F z₀| ≤ 14 * E_cap := by
      rw [abs_mul]; calc |z₀ 0| * |iteratedPDWithin [1, 0] F z₀|
        ≤ 2 * (7 * E_cap) := mul_le_mul (hz₀_abs 0) (hb2_1b 0 (by decide)) (abs_nonneg _) (by norm_num)
      _ = 14 * E_cap := by ring
    have t2 : |z₀ 2 * iteratedPDWithin [1, 2] F z₀| ≤ 14 * E_cap := by
      rw [abs_mul]; calc |z₀ 2| * |iteratedPDWithin [1, 2] F z₀|
        ≤ 2 * (7 * E_cap) := mul_le_mul (hz₀_abs 2) (hb2_1b 2 (by decide)) (abs_nonneg _) (by norm_num)
      _ = 14 * E_cap := by ring
    have t3 : |z₀ 3 * iteratedPDWithin [1, 3] F z₀| ≤ 14 * E_cap := by
      rw [abs_mul]; calc |z₀ 3| * |iteratedPDWithin [1, 3] F z₀|
        ≤ 2 * (7 * E_cap) := mul_le_mul (hz₀_abs 3) (hb2_1b 3 (by decide)) (abs_nonneg _) (by norm_num)
      _ = 14 * E_cap := by ring
    have s1 := abs_add_le (partialDerivWithin SelfSimilarDoubleCone F 1 z₀)
      (z₀ 0 * iteratedPDWithin [1, 0] F z₀)
    have s2 := abs_add_le (partialDerivWithin SelfSimilarDoubleCone F 1 z₀ +
      z₀ 0 * iteratedPDWithin [1, 0] F z₀) (z₀ 2 * iteratedPDWithin [1, 2] F z₀)
    have s3 := abs_add_le (partialDerivWithin SelfSimilarDoubleCone F 1 z₀ +
      z₀ 0 * iteratedPDWithin [1, 0] F z₀ + z₀ 2 * iteratedPDWithin [1, 2] F z₀)
      (z₀ 3 * iteratedPDWithin [1, 3] F z₀)
    linarith
  have hb_all_z₀ : ∀ I : List (Fin 4), I.length ≤ 2 → |iteratedPDWithin I F z₀| ≤ 48 * E_cap := by
    intro I hlen
    match I with
    | [] => simp; linarith
    | [α] => have h1 := hb1_all α; simp; linarith
    | [β, α] =>
      fin_cases β <;> fin_cases α
      · change |iteratedPDWithin [0, 0] F z₀| ≤ _; linarith [hb2_00]
      · change |iteratedPDWithin [0, 1] F z₀| ≤ _; linarith [hb2_b1 0 (by decide)]
      · change |iteratedPDWithin [0, 2] F z₀| ≤ _; linarith [hb2_02]
      · change |iteratedPDWithin [0, 3] F z₀| ≤ _; linarith [hb2_03]
      · change |iteratedPDWithin [1, 0] F z₀| ≤ _; linarith [hb2_1b 0 (by decide)]
      · change |iteratedPDWithin [1, 1] F z₀| ≤ _; exact hb2_11
      · change |iteratedPDWithin [1, 2] F z₀| ≤ _; linarith [hb2_1b 2 (by decide)]
      · change |iteratedPDWithin [1, 3] F z₀| ≤ _; linarith [hb2_1b 3 (by decide)]
      · change |iteratedPDWithin [2, 0] F z₀| ≤ _; linarith [hb2_20]
      · change |iteratedPDWithin [2, 1] F z₀| ≤ _; linarith [hb2_b1 2 (by decide)]
      · change |iteratedPDWithin [2, 2] F z₀| ≤ _; linarith [hb2_22]
      · change |iteratedPDWithin [2, 3] F z₀| ≤ _; linarith [hb2_23]
      · change |iteratedPDWithin [3, 0] F z₀| ≤ _; linarith [hb2_30]
      · change |iteratedPDWithin [3, 1] F z₀| ≤ _; linarith [hb2_b1 3 (by decide)]
      · change |iteratedPDWithin [3, 2] F z₀| ≤ _; linarith [hb2_32]
      · change |iteratedPDWithin [3, 3] F z₀| ≤ _; linarith [hb2_33]
    | _ :: _ :: _ :: _ => simp at hlen
  intro I hlen
  have hscale := iteratedPDWithin_smul_of_isZeroHomogOnCone hF (by norm_num) hHom I
    (le_trans hlen (by norm_num)) hx_cone hc₀_pos
  have hc₀_pow : c₀ ^ I.length ≤ 4 := by
    calc c₀ ^ I.length ≤ 2 ^ I.length := pow_le_pow_left₀ (le_of_lt hc₀_pos) hc₀_le2 _
      _ ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hlen
      _ = 4 := by norm_num
  rw [hscale, abs_mul, abs_of_pos (pow_pos hc₀_pos _)]
  have hz_bd := hb_all_z₀ I hlen
  calc c₀ ^ I.length * |iteratedPDWithin I F z₀|
      ≤ 4 * (48 * E_cap) :=
        mul_le_mul hc₀_pow hz_bd (abs_nonneg _) (by norm_num)
    _ ≤ (4 * 10 ^ 26 : ℝ) * ((h ^ 2)⁻¹ * J_int + h ^ 5 * M) := by
        dsimp only [E_cap]
        nlinarith [hE_nn]

/-! ## Part 3: Sequential 1D `(s, y₃, y₂) → (t, u, φ)` Integral Bound & `[0, 1]^3` Cauchy–Schwarz -/

/-- Elementary 1D Cauchy–Schwarz inequality `(∫_0^1 g)² ≤ ∫_0^1 g²` on `[0, 1]`. -/
theorem sq_integral_unit_le_integral_sq {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) :
    (∫ τ in (0 : ℝ)..1, g τ) ^ 2 ≤ ∫ τ in (0 : ℝ)..1, g τ ^ 2 := by
  let μ := ∫ τ in (0 : ℝ)..1, g τ
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  have hg_int : IntervalIntegrable g volume 0 1 := intervalIntegrable_of_continuousOn_Icc hle hg
  have hg2_int : IntervalIntegrable (fun τ => g τ ^ 2) volume 0 1 :=
    intervalIntegrable_of_continuousOn_Icc hle (hg.pow 2)
  have hsq_int : IntervalIntegrable (fun τ => (g τ - μ) ^ 2) volume 0 1 :=
    intervalIntegrable_of_continuousOn_Icc hle ((hg.sub continuousOn_const).pow 2)
  have hnn : 0 ≤ ∫ τ in (0 : ℝ)..1, (g τ - μ) ^ 2 :=
    intervalIntegral.integral_nonneg hle fun τ _ => sq_nonneg _
  have hexp : (fun τ => (g τ - μ) ^ 2) = fun τ => (g τ ^ 2 - 2 * μ * g τ) + μ ^ 2 := by
    funext τ; ring
  rw [hexp,
    intervalIntegral.integral_add (hg2_int.sub (hg_int.const_mul (2 * μ))) intervalIntegrable_const,
    intervalIntegral.integral_sub hg2_int (hg_int.const_mul (2 * μ)),
    intervalIntegral.integral_const_mul] at hnn
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hnn
  have hμ : ∫ τ in (0 : ℝ)..1, g τ = μ := rfl
  rw [hμ] at hnn ⊢
  nlinarith

/-- Nonnegative interval-extension helper: if `[a, b] ⊆ [A, B]` (`A ≤ a ≤ b ≤ B`) and `g ≥ 0` is
continuous on `[A, B]`, then `∫ y in a..b, g y ≤ ∫ y in A..B, g y`. -/
theorem integral_mono_subinterval_nonneg {g : ℝ → ℝ} {A a b B : ℝ}
    (hAa : A ≤ a) (hab : a ≤ b) (hbB : b ≤ B)
    (hg_cont : ContinuousOn g (Set.Icc A B))
    (hg_nn : ∀ y ∈ Set.Icc A B, 0 ≤ g y) :
    (∫ y in a..b, g y) ≤ ∫ y in A..B, g y := by
  have hint_all : ∀ u v : ℝ, A ≤ u → u ≤ v → v ≤ B → IntervalIntegrable g volume u v := by
    intro u v hAu huv hvB
    refine intervalIntegrable_of_continuousOn_Icc huv (hg_cont.mono ?_)
    intro y hy; exact ⟨le_trans hAu hy.1, le_trans hy.2 hvB⟩
  have h1 : 0 ≤ ∫ y in A..a, g y :=
    intervalIntegral.integral_nonneg hAa fun y hy => hg_nn y ⟨hy.1, le_trans hy.2 (le_trans hab hbB)⟩
  have h3 : 0 ≤ ∫ y in b..B, g y :=
    intervalIntegral.integral_nonneg hbB fun y hy => hg_nn y ⟨le_trans hAa (le_trans hab hy.1), hy.2⟩
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_all A a le_rfl hAa (le_trans hab hbB)) (hint_all a b hAa hab hbB)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_all A b le_rfl (le_trans hAa hab) hbB) (hint_all b B (le_trans hAa hab) hbB le_rfl)
  linarith

/-- Linear 1D unit-ray change of variables into a bounding interval `[A, B]` for either sign
`σ = 1` or `σ = -1`. -/
theorem mul_integral_unit_ray_le_range {g : ℝ → ℝ} {a₀ σ h A B : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hh : 0 < h)
    (h0 : a₀ ∈ Set.Icc A B) (h1 : a₀ + σ * h ∈ Set.Icc A B)
    (hg_cont : ContinuousOn g (Set.Icc A B))
    (hg_nn : ∀ y ∈ Set.Icc A B, 0 ≤ g y) :
    h * (∫ τ in (0 : ℝ)..1, g (a₀ + σ * h * τ)) ≤ ∫ y in A..B, g y := by
  rcases hσ with rfl | rfl
  · have hrew : (fun τ : ℝ => g (a₀ + 1 * h * τ)) = fun τ => g (h * τ + a₀) := by
      funext τ; congr 1; ring
    rw [hrew]
    have hsmul := intervalIntegral.smul_integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1) h a₀
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hsmul
    rw [hsmul, add_comm h a₀]
    exact integral_mono_subinterval_nonneg h0.1 (by linarith) (by simpa using h1.2) hg_cont hg_nn
  · have hrew : (fun τ : ℝ => g (a₀ + (-1) * h * τ)) = fun τ => g ((-h) * τ + a₀) := by
      funext τ; congr 1; ring
    rw [hrew]
    have hsmul := intervalIntegral.smul_integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1) (-h) a₀
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hsmul
    have hsym := intervalIntegral.integral_symm (f := g) (μ := volume) a₀ (-h + a₀)
    have heq : h * (∫ τ in (0 : ℝ)..1, g (-h * τ + a₀)) = ∫ x in (a₀ - h)..a₀, g x := by
      have hab : -h + a₀ = a₀ - h := by ring
      rw [hab] at hsmul hsym
      linarith
    rw [heq]
    have h1' : a₀ - h ∈ Set.Icc A B := by convert h1 using 1; ring
    exact integral_mono_subinterval_nonneg h1'.1 (by linarith) h0.2 hg_cont hg_nn

theorem capSign0_eq_one_or_neg_one (s : ℝ) : capSign0 s = 1 ∨ capSign0 s = -1 := by
  unfold capSign0; split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem capSignOut_eq_one_or_neg_one (y : ℝ) : capSignOut y = 1 ∨ capSignOut y = -1 := by
  unfold capSignOut; split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem unitRadiusEmbed_add_two_pi (t u φ : ℝ) :
    unitRadiusEmbed t u (φ + 2 * Real.pi) = unitRadiusEmbed t u φ := by
  ext μ
  fin_cases μ <;> simp [unitRadiusEmbed, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem smul_unitRadiusEmbed_arctan_eq (t y₂ y₃ : ℝ) :
    let R := Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2)
    R • unitRadiusEmbed t (y₃ / R) (Real.arctan y₂) = fin4Select (R * t) 1 y₂ y₃ := by
  intro R
  have h12_pos : 0 < 1 + y₂ ^ 2 := by positivity
  have hR2_pos : 0 < 1 + y₂ ^ 2 + y₃ ^ 2 := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hrho_ne : Real.sqrt (1 + y₂ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h12_pos)
  have h1_sub : 1 - (y₃ / R) ^ 2 = (1 + y₂ ^ 2) / R ^ 2 := by
    have hR_sq : R ^ 2 = 1 + y₂ ^ 2 + y₃ ^ 2 := Real.sq_sqrt (le_of_lt hR2_pos)
    field_simp [hR_ne]
    linarith
  have hsqrt_sub : Real.sqrt (1 - (y₃ / R) ^ 2) = Real.sqrt (1 + y₂ ^ 2) / R := by
    rw [h1_sub, Real.sqrt_div (le_of_lt h12_pos), Real.sqrt_sq (le_of_lt hR_pos)]
  ext μ
  fin_cases μ
  · simp [unitRadiusEmbed]
  · change R * (Real.sqrt (1 - (y₃ / R) ^ 2) * Real.cos (Real.arctan y₂)) = 1
    rw [hsqrt_sub, Real.cos_arctan]
    field_simp [hR_ne, hrho_ne]
  · change R * (Real.sqrt (1 - (y₃ / R) ^ 2) * Real.sin (Real.arctan y₂)) = y₂
    rw [hsqrt_sub, Real.sin_arctan]
    field_simp [hR_ne, hrho_ne]
  · change R * (y₃ / R) = y₃
    exact mul_div_cancel₀ y₃ hR_ne

theorem hasDerivAt_u_of_y3 (y₂ y₃ : ℝ) :
    HasDerivAt (fun y : ℝ => y / Real.sqrt (1 + y₂ ^ 2 + y ^ 2))
      ((1 + y₂ ^ 2) / (Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2)) ^ 3) y₃ := by
  have hR2_pos : 0 < 1 + y₂ ^ 2 + y₃ ^ 2 := by positivity
  have hR_pos : 0 < Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2) := Real.sqrt_pos.mpr hR2_pos
  have hR_ne : Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2) ≠ 0 := ne_of_gt hR_pos
  have hpoly : HasDerivAt (fun y : ℝ => 1 + y₂ ^ 2 + y ^ 2) (2 * y₃) y₃ := by
    have h1 := ((hasDerivAt_pow 2 y₃).const_add (1 + y₂ ^ 2))
    simpa using h1
  have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (1 + y₂ ^ 2 + y ^ 2))
      (y₃ / Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2)) y₃ := by
    have h1 := hpoly.sqrt (ne_of_gt hR2_pos)
    refine h1.congr_deriv ?_
    field_simp [hR_ne]
  have hdiv := (hasDerivAt_id y₃).div hsqrt hR_ne
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2) ^ 2 = 1 + y₂ ^ 2 + y₃ ^ 2 :=
    Real.sq_sqrt (le_of_lt hR2_pos)
  dsimp only [id]
  field_simp [hR_ne]
  linarith [hsq]

/-- Step B of the `{y₁ = 1}` `L²` change-of-variables bound: `y₃ ↦ u = y₃ / √(1 + y₂² + y₃²)`. -/
theorem affineCap1_stepB_y3 {G_uφ : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ => G_uφ p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) (3 * Real.pi)))
    (hG_nn : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ, 0 ≤ G_uφ u φ)
    {y₂ : ℝ} (hy₂ : y₂ ∈ Set.Icc (-5 / 2 : ℝ) (5 / 2)) :
    (∫ y₃ in (-5 / 2 : ℝ)..(5 / 2),
      G_uφ (y₃ / Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2)) (Real.arctan y₂)) ≤
      64 * ∫ u in (-1 : ℝ)..1, G_uφ u (Real.arctan y₂) := by
  let box5 := Set.Icc (-5 / 2 : ℝ) (5 / 2)
  let uMap : ℝ → ℝ := fun y₃ => y₃ / Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2)
  let uMap' : ℝ → ℝ := fun y₃ => (1 + y₂ ^ 2) / (Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2)) ^ 3
  have hu_in : ∀ y₃ : ℝ, uMap y₃ ∈ Set.Icc (-1 : ℝ) 1 := by
    intro y₃
    have hRp : 0 < Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [Set.mem_Icc, le_div_iff₀ hRp, div_le_iff₀ hRp]
    have habs : |y₃| ≤ Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    rw [abs_le] at habs; constructor <;> linarith
  have hu_cont : Continuous uMap := by
    dsimp [uMap]
    exact continuous_id.div (Real.continuous_sqrt.comp (by fun_prop))
      fun y₃ => ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hu'_cont : Continuous uMap' := by
    dsimp [uMap']
    exact continuous_const.div ((Real.continuous_sqrt.comp (by fun_prop)).pow 3)
      fun y₃ => ne_of_gt (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3)
  have hatan_mem : Real.arctan y₂ ∈ Set.Icc (-Real.pi) (3 * Real.pi) := by
    have h1 := Real.neg_pi_div_two_lt_arctan y₂
    have h2 := Real.arctan_lt_pi_div_two y₂
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hGu_cont : ContinuousOn (fun u => G_uφ u (Real.arctan y₂)) (Set.Icc (-1 : ℝ) 1) :=
    hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun u hu => ⟨hu, hatan_mem⟩
  have hl_cont : ContinuousOn (fun y₃ => G_uφ (uMap y₃) (Real.arctan y₂)) box5 :=
    hGu_cont.comp hu_cont.continuousOn fun y₃ _ => hu_in y₃
  have hr_cont : ContinuousOn (fun y₃ => 64 * (G_uφ (uMap y₃) (Real.arctan y₂) * uMap' y₃)) box5 :=
    continuousOn_const.mul (hl_cont.mul hu'_cont.continuousOn)
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-5 / 2 : ℝ) ≤ 5 / 2)
    (intervalIntegrable_of_continuousOn_Icc (by norm_num) hl_cont)
    (intervalIntegrable_of_continuousOn_Icc (by norm_num) hr_cont) fun y₃ hy₃ => by
      have hR2_le16 : 1 + y₂ ^ 2 + y₃ ^ 2 ≤ 4 ^ 2 := by
        nlinarith [hy₂.1, hy₂.2, hy₃.1, hy₃.2]
      have hR_le4 : Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2) ≤ 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt hR2_le16
      have hR_pos : 0 < Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hcube_le : (Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2)) ^ 3 ≤ 64 := by
        calc (Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2)) ^ 3 ≤ 4 ^ 3 :=
              pow_le_pow_left₀ (le_of_lt hR_pos) hR_le4 3
          _ = 64 := by norm_num
      have hu'_ge : 1 ≤ 64 * uMap' y₃ := by
        dsimp [uMap']
        rw [mul_div_assoc', one_le_div (pow_pos hR_pos 3)]
        nlinarith [sq_nonneg y₂]
      have hG0 := hG_nn _ (hu_in y₃) (Real.arctan y₂)
      nlinarith
  rw [intervalIntegral.integral_const_mul] at hmono
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (-5 / 2 : ℝ)) (b := 5 / 2) (g := fun u => G_uφ u (Real.arctan y₂))
    hu_cont.continuousOn (fun y₃ _ => hasDerivAt_u_of_y3 y₂ y₃)
    (fun _ _ => by positivity)
  change (∫ x in (-5 / 2 : ℝ)..(5 / 2), G_uφ (uMap x) (Real.arctan y₂) * uMap' x) =
    ∫ u in uMap (-5 / 2)..uMap (5 / 2), G_uφ u (Real.arctan y₂) at hcov
  rw [hcov] at hmono
  have hu_ord : uMap (-5 / 2) ≤ uMap (5 / 2) := by
    have hm1 : uMap (-5 / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hp1 : 0 ≤ uMap (5 / 2) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    linarith
  have hsub_u := integral_mono_subinterval_nonneg (hu_in (-5 / 2)).1 hu_ord (hu_in (5 / 2)).2
    hGu_cont (fun u hu => hG_nn u hu _)
  linarith

private lemma continuousOn_w1_t_integral_sq {F : Spacetime4 → ℝ}
    (hF_c0 : ContinuousOn F SelfSimilarDoubleCone) :
    ContinuousOn
      (fun p : ℝ × ℝ => ∫ t in (-1 : ℝ)..1, F (unitRadiusEmbed t p.1 p.2) ^ 2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) (3 * Real.pi)) := by
  have hcomp : ContinuousOn
      (fun q : (ℝ × ℝ) × ℝ => F (unitRadiusEmbed q.2 q.1.1 q.1.2) ^ 2)
      ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) (3 * Real.pi)) ×ˢ Set.Icc (-1 : ℝ) 1) := by
    have hmap : Continuous (fun q : (ℝ × ℝ) × ℝ => unitRadiusEmbed q.2 q.1.1 q.1.2) :=
      continuous_unitRadiusEmbed.comp
        (continuous_snd.prodMk (continuous_fst.fst.prodMk continuous_fst.snd))
    exact (hF_c0.comp hmap.continuousOn fun q hq =>
      unitRadiusEmbed_mem_selfSimilarDoubleCone hq.2 hq.1.1 q.1.2).pow 2
  exact continuousOn_parametric_intervalIntegral (by norm_num : (-1 : ℝ) ≤ 1) hcomp

private lemma continuousOn_w1_u_integral_sq {F : Spacetime4 → ℝ}
    (hF_c0 : ContinuousOn F SelfSimilarDoubleCone) :
    ContinuousOn
      (fun φ : ℝ => ∫ u in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, F (unitRadiusEmbed t u φ) ^ 2)
      (Set.Icc (-Real.pi) (3 * Real.pi)) := by
  have hG := continuousOn_w1_t_integral_sq hF_c0
  let g : ℝ × ℝ → ℝ := fun p => ∫ t in (-1 : ℝ)..1, F (unitRadiusEmbed t p.1 p.2) ^ 2
  have hcomp : ContinuousOn (g ∘ fun p : ℝ × ℝ => (p.2, p.1))
      (Set.Icc (-Real.pi) (3 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1) :=
    hG.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp => ⟨hp.2, hp.1⟩
  exact continuousOn_parametric_intervalIntegral
    (f := fun φ u => g (u, φ)) (by norm_num : (-1 : ℝ) ≤ 1) hcomp

/-- Step C of the `{y₁ = 1}` `L²` change-of-variables bound: `y₂ ↦ φ = arctan y₂` into `w1L2Sq F`. -/
theorem affineCap1_stepC_y2 {F : Spacetime4 → ℝ}
    (hF_c0 : ContinuousOn F SelfSimilarDoubleCone) :
    let G_uφ : ℝ → ℝ → ℝ := fun u φ => ∫ t in (-1 : ℝ)..1, F (unitRadiusEmbed t u φ) ^ 2
    let H_φ : ℝ → ℝ := fun φ => ∫ u in (-1 : ℝ)..1, G_uφ u φ
    (∫ y₂ in (-5 / 2 : ℝ)..(5 / 2), H_φ (Real.arctan y₂)) ≤
      8 * ((2 * Real.pi) * w1L2Sq F) := by
  intro G_uφ H_φ
  let box5 := Set.Icc (-5 / 2 : ℝ) (5 / 2)
  let S_fn : ℝ → ℝ → ℝ → ℝ := fun t u φ => F (unitRadiusEmbed t u φ) ^ 2
  have hS_cube : ContOnCube S_fn := (ContOnCube.embed hF_c0).pow 2
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ => G_uφ p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) (3 * Real.pi)) :=
    continuousOn_w1_t_integral_sq hF_c0
  have hG_nn : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ, 0 ≤ G_uφ u φ :=
    fun _ _ _ => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hH_cont : ContinuousOn H_φ (Set.Icc (-Real.pi) (3 * Real.pi)) :=
    continuousOn_w1_u_integral_sq hF_c0
  have hH_nn : ∀ φ : ℝ, 0 ≤ H_φ φ := fun φ =>
    intervalIntegral.integral_nonneg (by norm_num) fun u hu => hG_nn u hu φ
  have hatan_in : ∀ y₂ : ℝ, Real.arctan y₂ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) :=
    fun y₂ => ⟨by linarith [Real.neg_pi_div_two_lt_arctan y₂], le_of_lt (Real.arctan_lt_pi_div_two y₂)⟩
  have hatan_in_big : ∀ y₂ : ℝ, Real.arctan y₂ ∈ Set.Icc (-Real.pi) (3 * Real.pi) := by
    intro y₂; have h1 := hatan_in y₂
    exact ⟨by linarith [Real.pi_pos, h1.1], by linarith [Real.pi_pos, h1.2]⟩
  have hl_cont : ContinuousOn (fun y₂ => H_φ (Real.arctan y₂)) box5 :=
    hH_cont.comp Real.continuous_arctan.continuousOn fun y₂ _ => hatan_in_big y₂
  have hr_cont : ContinuousOn (fun y₂ => 8 * (H_φ (Real.arctan y₂) * (1 + y₂ ^ 2)⁻¹)) box5 :=
    continuousOn_const.mul (hl_cont.mul (Continuous.inv₀ (by fun_prop) fun _ => by positivity).continuousOn)
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-5 / 2 : ℝ) ≤ 5 / 2)
    (intervalIntegrable_of_continuousOn_Icc (by norm_num) hl_cont)
    (intervalIntegrable_of_continuousOn_Icc (by norm_num) hr_cont) fun y₂ hy₂ => by
      have h12_le : 1 + y₂ ^ 2 ≤ 8 := by nlinarith [hy₂.1, hy₂.2]
      have hinv_ge : 1 ≤ 8 * (1 + y₂ ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact h12_le
      have hH0 := hH_nn (Real.arctan y₂)
      nlinarith
  rw [intervalIntegral.integral_const_mul] at hmono
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (-5 / 2 : ℝ)) (b := 5 / 2) (g := H_φ)
    Real.continuous_arctan.continuousOn (fun y₂ _ => Real.hasDerivAt_arctan y₂)
    (fun _ _ => by positivity)
  have hcov' : (∫ x in (-5 / 2 : ℝ)..(5 / 2), H_φ (Real.arctan x) * (1 + x ^ 2)⁻¹) =
      ∫ φ in Real.arctan (-5 / 2)..Real.arctan (5 / 2), H_φ φ := by
    simpa [Function.comp, one_div] using hcov
  rw [hcov'] at hmono
  have hH_half : ContinuousOn H_φ (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    hH_cont.mono fun φ hφ => ⟨by linarith [Real.pi_pos, hφ.1], by linarith [Real.pi_pos, hφ.2]⟩
  have hatan_ord : Real.arctan (-5 / 2) ≤ Real.arctan (5 / 2) :=
    Real.arctan_mono (by norm_num)
  have hsub_phi := integral_mono_subinterval_nonneg (hatan_in (-5 / 2)).1 hatan_ord
    (hatan_in (5 / 2)).2 hH_half (fun φ _ => hH_nn φ)
  have hH_per : ∀ φ : ℝ, H_φ (φ + 2 * Real.pi) = H_φ φ := by
    intro φ; dsimp [H_φ, G_uφ]
    simp_rw [unitRadiusEmbed_add_two_pi]
  have hint_big : ∀ a b : ℝ, -Real.pi ≤ a → a ≤ b → b ≤ 3 * Real.pi →
      IntervalIntegrable H_φ volume a b := by
    intro a b ha hab hb
    refine intervalIntegrable_of_continuousOn_Icc hab (hH_cont.mono ?_)
    intro φ hφ; exact ⟨le_trans ha hφ.1, le_trans hφ.2 hb⟩
  have hpi := Real.pi_pos
  have hsplit_pm := intervalIntegral.integral_add_adjacent_intervals
    (hint_big (-Real.pi / 2) 0 (by linarith) (by linarith) (by linarith))
    (hint_big 0 (Real.pi / 2) (by linarith) (by linarith) (by linarith))
  have hshift : (∫ φ in (-Real.pi / 2)..0, H_φ φ) =
      ∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), H_φ φ := by
    calc (∫ φ in (-Real.pi / 2)..0, H_φ φ)
        = ∫ φ in (-Real.pi / 2)..0, H_φ (φ + 2 * Real.pi) := by simp_rw [hH_per]
      _ = ∫ φ in (-Real.pi / 2 + 2 * Real.pi)..(0 + 2 * Real.pi), H_φ φ :=
          intervalIntegral.integral_comp_add_right H_φ (2 * Real.pi)
      _ = ∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), H_φ φ := by
          have e1 : -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 := by ring
          have e2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
          rw [e1, e2]
  have hmid_nn : 0 ≤ ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), H_φ φ :=
    intervalIntegral.integral_nonneg (by linarith) fun φ _ => hH_nn φ
  have hsplit_02_1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_big 0 (Real.pi / 2) (by linarith) (by linarith) (by linarith))
    (hint_big (Real.pi / 2) (3 * Real.pi / 2) (by linarith) (by linarith) (by linarith))
  have hsplit_02_2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_big 0 (3 * Real.pi / 2) (by linarith) (by linarith) (by linarith))
    (hint_big (3 * Real.pi / 2) (2 * Real.pi) (by linarith) (by linarith) (by linarith))
  have hphi_le_2pi : (∫ φ in (-Real.pi / 2)..(Real.pi / 2), H_φ φ) ≤
      ∫ φ in (0 : ℝ)..(2 * Real.pi), H_φ φ := by
    linarith
  have hw1_eq : (∫ φ in (0 : ℝ)..(2 * Real.pi), H_φ φ) = (2 * Real.pi) * w1L2Sq F := by
    unfold w1L2Sq
    rw [hS_cube.integral_sphereAvg_swap]
    unfold azimuthalAvg
    have hG_rect : ContinuousOn (fun p : ℝ × ℝ => G_uφ p.1 p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      hG_cont.mono fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hconst_pull :
        (∫ u in (-1 : ℝ)..1, (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), G_uφ u φ) =
        (1 / (2 * Real.pi)) * ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), G_uφ u φ :=
      intervalIntegral.integral_const_mul _ _
    change (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ u in (-1 : ℝ)..1, G_uφ u φ) =
      (2 * Real.pi) * ∫ u in (-1 : ℝ)..1,
        (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), G_uφ u φ
    rw [hconst_pull, ← mul_assoc, mul_one_div_cancel (ne_of_gt (by positivity : 0 < 2 * Real.pi)),
      one_mul, swap_intervalIntegral_of_continuousOn (by norm_num) (by positivity) hG_rect]
  linarith

/-- Step A of the `{y₁ = 1}` `L²` change-of-variables bound: `τ₀ ↦ t = s / R`. -/
private lemma affineCap1_stepA_t {F : Spacetime4 → ℝ}
    (hF_c1 : ContDiffOn ℝ 1 F SelfSimilarDoubleCone) (hHom : IsZeroHomogOnCone F)
    {z₀ : Spacetime4} (hz₀_cone : z₀ ∈ SelfSimilarDoubleCone) (hz1 : z₀ 1 = 1)
    (hz2_abs : |z₀ 2| ≤ 2) (hz3_abs : |z₀ 3| ≤ 2)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    {τ₂ τ₃ : ℝ} (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1) (hτ₃ : τ₃ ∈ Set.Icc (0 : ℝ) 1) :
    let y₂ := z₀ 2 + capSignOut (z₀ 2) * h * τ₂
    let y₃ := z₀ 3 + capSignOut (z₀ 3) * h * τ₃
    let R := Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2)
    h * (∫ τ₀ in (0 : ℝ)..1, F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2) ≤
      4 * (∫ t in (-1 : ℝ)..1, F (unitRadiusEmbed t (y₃ / R) (Real.arctan y₂)) ^ 2) := by
  intro y₂ y₃ R
  have hF_c0 : ContinuousOn F SelfSimilarDoubleCone := hF_c1.continuousOn
  have hy2_box : y₂ ∈ Set.Icc (-5 / 2 : ℝ) (5 / 2) := by
    dsimp [y₂]; rw [abs_le] at hz2_abs
    rcases capSignOut_eq_one_or_neg_one (z₀ 2) with hs | hs <;>
      (rw [hs]; constructor <;> nlinarith [hτ₂.1, hτ₂.2])
  have hy3_box : y₃ ∈ Set.Icc (-5 / 2 : ℝ) (5 / 2) := by
    dsimp [y₃]; rw [abs_le] at hz3_abs
    rcases capSignOut_eq_one_or_neg_one (z₀ 3) with hs | hs <;>
      (rw [hs]; constructor <;> nlinarith [hτ₃.1, hτ₃.2])
  have hR2_le16 : 1 + y₂ ^ 2 + y₃ ^ 2 ≤ 4 ^ 2 := by
    nlinarith [hy2_box.1, hy2_box.2, hy3_box.1, hy3_box.2]
  have hR_le4 : R ≤ 4 := by
    dsimp [R]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt hR2_le16
  have hR2_pos : 0 < 1 + y₂ ^ 2 + y₃ ^ 2 := by positivity
  have hR2_ge1 : 1 ≤ 1 + y₂ ^ 2 + y₃ ^ 2 := by linarith [sq_nonneg y₂, sq_nonneg y₃]
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  have hR_ge1 : 1 ≤ R := by dsimp [R]; simpa using Real.sqrt_le_sqrt hR2_ge1
  have hR_sq : R ^ 2 = 1 + y₂ ^ 2 + y₃ ^ 2 := Real.sq_sqrt (le_of_lt hR2_pos)
  have hR_ge_r0 : spatialRadiusSq z₀ ≤ R ^ 2 := by
    rw [hR_sq]; unfold spatialRadiusSq; rw [hz1]
    have hhτ2 : 0 ≤ h * τ₂ := mul_nonneg (le_of_lt hh0) hτ₂.1
    have hhτ3 : 0 ≤ h * τ₃ := mul_nonneg (le_of_lt hh0) hτ₃.1
    have h2 := capSignOut_sq_ge (z₀ 2) hhτ2
    have h3 := capSignOut_sq_ge (z₀ 3) hhτ3
    have e2 : y₂ = z₀ 2 + capSignOut (z₀ 2) * (h * τ₂) := by dsimp [y₂]; ring
    have e3 : y₃ = z₀ 3 + capSignOut (z₀ 3) * (h * τ₃) := by dsimp [y₃]; ring
    rw [e2, e3]; simp only [one_pow]; linarith [sq_nonneg (h * τ₂), sq_nonneg (h * τ₃)]
  have hs0_in : z₀ 0 ∈ Set.Icc (-R) R := by
    have hs2 : (z₀ 0) ^ 2 ≤ R ^ 2 := le_trans hz₀_cone.2 hR_ge_r0
    have habs : |z₀ 0| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hR_pos)]
      exact Real.sqrt_le_sqrt hs2
    exact abs_le.mp habs
  have hs1_in : z₀ 0 + capSign0 (z₀ 0) * h ∈ Set.Icc (-R) R := by
    have hs2 := capSign0_sq_le (le_trans hz₀_cone.2 hR_ge_r0) hR_ge1 (le_of_lt hh0) hh1
    have habs : |z₀ 0 + capSign0 (z₀ 0) * h| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hR_pos)]
      exact Real.sqrt_le_sqrt hs2
    exact abs_le.mp habs
  let gs : ℝ → ℝ := fun s => F (fin4Select s 1 y₂ y₃) ^ 2
  have hgs_cone : ∀ s ∈ Set.Icc (-R) R, fin4Select s 1 y₂ y₃ ∈ SelfSimilarDoubleCone := by
    intro s hs
    have hr2_eq : spatialRadiusSq (fin4Select s 1 y₂ y₃) = 1 + y₂ ^ 2 + y₃ ^ 2 := by
      unfold spatialRadiusSq
      simp only [fin4Select_one, fin4Select_two, fin4Select_three, one_pow]
    refine ⟨by rw [hr2_eq]; exact hR2_pos, ?_⟩
    change s ^ 2 ≤ spatialRadiusSq (fin4Select s 1 y₂ y₃)
    rw [hr2_eq, ← hR_sq]
    nlinarith [hs.1, hs.2]
  have hgs_cont : ContinuousOn gs (Set.Icc (-R) R) := by
    refine (hF_c0.comp ?_ hgs_cone).pow 2
    have hc : Continuous (fun s : ℝ => fin4Select s 1 y₂ y₃) := by
      rw [continuous_pi_iff]; intro μ; fin_cases μ
      · change Continuous (fun s : ℝ => s); exact continuous_id
      · change Continuous (fun _ : ℝ => (1 : ℝ)); exact continuous_const
      · change Continuous (fun _ : ℝ => y₂); exact continuous_const
      · change Continuous (fun _ : ℝ => y₃); exact continuous_const
    exact hc.continuousOn
  have hray := mul_integral_unit_ray_le_range (capSign0_eq_one_or_neg_one _) hh0
    hs0_in hs1_in hgs_cont (fun _ _ => sq_nonneg _)
  have hu_mem : y₃ / R ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, le_div_iff₀ hR_pos, div_le_iff₀ hR_pos]
    have habs : |y₃| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs]; dsimp [R]; exact Real.sqrt_le_sqrt (by nlinarith)
    rw [abs_le] at habs; constructor <;> linarith
  have hscale_s : (∫ s in (-R)..R, gs s) =
      R * (∫ t in (-1 : ℝ)..1, F (unitRadiusEmbed t (y₃ / R) (Real.arctan y₂)) ^ 2) := by
    have hsub := intervalIntegral.integral_comp_mul_left (f := gs) (a := (-1 : ℝ)) (b := 1)
      (ne_of_gt hR_pos)
    simp only [smul_eq_mul, mul_neg, mul_one] at hsub
    have heq_int : (∫ t in (-1 : ℝ)..1, gs (R * t)) =
        ∫ t in (-1 : ℝ)..1, F (unitRadiusEmbed t (y₃ / R) (Real.arctan y₂)) ^ 2 := by
      dsimp [gs]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hemb_cone := unitRadiusEmbed_mem_selfSimilarDoubleCone ht hu_mem (Real.arctan y₂)
      have hhom_eq := eq_of_isZeroHomogOnCone_smul hF_c1 hHom hemb_cone hR_pos
      have hsm := smul_unitRadiusEmbed_arctan_eq t y₂ y₃
      dsimp only [R] at hhom_eq
      rw [hsm] at hhom_eq
      rw [hhom_eq]
    have hmul_eq : R * (R⁻¹ * ∫ s in (-R)..R, gs s) = ∫ s in (-R)..R, gs s := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hR_pos), one_mul]
    rw [← hmul_eq, ← hsub, heq_int]
  have hG_nn : 0 ≤ ∫ t in (-1 : ℝ)..1, F (unitRadiusEmbed t (y₃ / R) (Real.arctan y₂)) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  calc h * (∫ τ₀ in (0 : ℝ)..1, F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2)
      = h * (∫ τ₀ in (0 : ℝ)..1, gs (z₀ 0 + capSign0 (z₀ 0) * h * τ₀)) := rfl
    _ ≤ ∫ s in (-R)..R, gs s := hray
    _ = R * (∫ t in (-1 : ℝ)..1, F (unitRadiusEmbed t (y₃ / R) (Real.arctan y₂)) ^ 2) := hscale_s
    _ ≤ 4 * (∫ t in (-1 : ℝ)..1, F (unitRadiusEmbed t (y₃ / R) (Real.arctan y₂)) ^ 2) :=
        mul_le_mul_of_nonneg_right hR_le4 hG_nn

/-- Combined `(τ₀, τ₃) → (t, u)` inner `L²` bound on the affine `{y₁ = 1}` cube. -/
private lemma affineCap1_inner_y3_le {F : Spacetime4 → ℝ}
    (hF_c1 : ContDiffOn ℝ 1 F SelfSimilarDoubleCone) (hHom : IsZeroHomogOnCone F)
    {z₀ : Spacetime4} (hz₀_cone : z₀ ∈ SelfSimilarDoubleCone) (hz1 : z₀ 1 = 1)
    (hz2_abs : |z₀ 2| ≤ 2) (hz3_abs : |z₀ 3| ≤ 2)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    {τ₂ : ℝ} (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1) :
    h ^ 2 * (∫ τ₃ in (0 : ℝ)..1, ∫ τ₀ in (0 : ℝ)..1,
      F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2) ≤
      256 * (∫ u in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1,
        F (unitRadiusEmbed t u (Real.arctan (z₀ 2 + capSignOut (z₀ 2) * h * τ₂))) ^ 2) := by
  have hF_c0 : ContinuousOn F SelfSimilarDoubleCone := hF_c1.continuousOn
  let cube := Set.Icc (0 : ℝ) 1
  let box5 := Set.Icc (-5 / 2 : ℝ) (5 / 2)
  have hle01 : (0 : ℝ) ≤ 1 := by norm_num
  have hemb_cont : Continuous (fun p : ℝ × ℝ × ℝ => affineCap1Embed z₀ h p.1 p.2.1 p.2.2) := by
    rw [continuous_pi_iff]; intro μ; fin_cases μ <;> (simp [affineCap1Embed]; fun_prop)
  let G_uφ : ℝ → ℝ → ℝ := fun u φ => ∫ t in (-1 : ℝ)..1, F (unitRadiusEmbed t u φ) ^ 2
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ => G_uφ p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) (3 * Real.pi)) :=
    continuousOn_w1_t_integral_sq hF_c0
  have hG_nn : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ, 0 ≤ G_uφ u φ :=
    fun _ _ _ => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  let y₂ := z₀ 2 + capSignOut (z₀ 2) * h * τ₂
  have hy2_b : y₂ ∈ box5 := by
    dsimp [y₂, box5]; rw [abs_le] at hz2_abs
    rcases capSignOut_eq_one_or_neg_one (z₀ 2) with hs | hs <;>
      (rw [hs]; constructor <;> nlinarith [hτ₂.1, hτ₂.2])
  have hy3_in : z₀ 3 ∈ box5 ∧ z₀ 3 + capSignOut (z₀ 3) * h ∈ box5 := by
    dsimp [box5]; rw [abs_le] at hz3_abs
    rcases capSignOut_eq_one_or_neg_one (z₀ 3) with hs | hs <;>
      (rw [hs]; refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  have hl_c : ContinuousOn
      (fun τ₃ => h * ∫ τ₀ in (0 : ℝ)..1, F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2) cube := by
    let f0 : ℝ → ℝ → ℝ := fun τ₃ τ₀ => F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2
    have hf0 : ContinuousOn (fun p : ℝ × ℝ => f0 p.1 p.2) (cube ×ˢ cube) := by
      refine (hF_c0.comp ?_ ?_).pow 2
      · exact (hemb_cont.comp (continuous_snd.prodMk
          (continuous_const.prodMk continuous_fst))).continuousOn
      · rintro ⟨τ₃, τ₀⟩ ⟨h3, h0⟩
        exact (affineCap1Embed_mem_cone hz₀_cone hz1 hh0 hh1 h0 hτ₂ h3).1
    exact continuousOn_const.mul (continuousOn_parametric_intervalIntegral (f := f0) hle01 hf0)
  have hr_y3_c : ContinuousOn
      (fun y₃ => G_uφ (y₃ / Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2)) (Real.arctan y₂)) box5 := by
    have hatan_m : Real.arctan y₂ ∈ Set.Icc (-Real.pi) (3 * Real.pi) := by
      have a1 := Real.neg_pi_div_two_lt_arctan y₂
      have a2 := Real.arctan_lt_pi_div_two y₂
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    let uPair : ℝ → ℝ × ℝ := fun y₃ =>
      (y₃ / Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2), Real.arctan y₂)
    have huPair_cont : ContinuousOn uPair box5 :=
      ((continuous_id.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))
        fun y₃ => ne_of_gt (Real.sqrt_pos.mpr (by dsimp only [Pi.add_apply]; positivity))).prodMk
        continuous_const).continuousOn
    have hcomp : ContinuousOn ((fun p : ℝ × ℝ => G_uφ p.1 p.2) ∘ uPair) box5 :=
      hG_cont.comp huPair_cont fun y₃ _ => by
        refine ⟨?_, hatan_m⟩
        have hRp : 0 < Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        rw [Set.mem_Icc, le_div_iff₀ hRp, div_le_iff₀ hRp]
        have habs : |y₃| ≤ Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
        rw [abs_le] at habs; constructor <;> linarith
    exact hcomp
  have hr_c : ContinuousOn
      (fun τ₃ => 4 * G_uφ ((z₀ 3 + capSignOut (z₀ 3) * h * τ₃) /
        Real.sqrt (1 + y₂ ^ 2 + (z₀ 3 + capSignOut (z₀ 3) * h * τ₃) ^ 2)) (Real.arctan y₂))
      cube := by
    have haff3 : ContinuousOn (fun τ₃ : ℝ => z₀ 3 + capSignOut (z₀ 3) * h * τ₃) cube :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    refine continuousOn_const.mul (hr_y3_c.comp haff3 fun τ₃ hτ₃ => ?_)
    dsimp [box5]; rw [abs_le] at hz3_abs
    rcases capSignOut_eq_one_or_neg_one (z₀ 3) with hs | hs <;>
      (rw [hs]; constructor <;> nlinarith [hτ₃.1, hτ₃.2])
  have hm1 := intervalIntegral.integral_mono_on hle01
    (intervalIntegrable_of_continuousOn_Icc hle01 hl_c)
    (intervalIntegrable_of_continuousOn_Icc hle01 hr_c)
    (fun _ hτ₃ => affineCap1_stepA_t hF_c1 hHom hz₀_cone hz1 hz2_abs hz3_abs hh0 hh1 hτ₂ hτ₃)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm1
  have hray3 := mul_integral_unit_ray_le_range (capSignOut_eq_one_or_neg_one _) hh0
    hy3_in.1 hy3_in.2 hr_y3_c fun y₃ _ => by
      refine hG_nn _ ?_ _
      have hRp : 0 < Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [Set.mem_Icc, le_div_iff₀ hRp, div_le_iff₀ hRp]
      have habs : |y₃| ≤ Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      rw [abs_le] at habs; constructor <;> linarith
  have hm1' := mul_le_mul_of_nonneg_left hm1 (le_of_lt hh0)
  have hB := affineCap1_stepB_y3 hG_cont hG_nn hy2_b
  calc h ^ 2 * (∫ τ₃ in (0 : ℝ)..1, ∫ τ₀ in (0 : ℝ)..1,
          F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2)
      = h * (h * ∫ τ₃ in (0 : ℝ)..1, ∫ τ₀ in (0 : ℝ)..1,
          F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2) := by ring
    _ ≤ h * (4 * ∫ τ₃ in (0 : ℝ)..1,
          G_uφ ((z₀ 3 + capSignOut (z₀ 3) * h * τ₃) /
            Real.sqrt (1 + y₂ ^ 2 + (z₀ 3 + capSignOut (z₀ 3) * h * τ₃) ^ 2))
            (Real.arctan y₂)) := hm1'
    _ = 4 * (h * ∫ τ₃ in (0 : ℝ)..1,
          G_uφ ((z₀ 3 + capSignOut (z₀ 3) * h * τ₃) /
            Real.sqrt (1 + y₂ ^ 2 + (z₀ 3 + capSignOut (z₀ 3) * h * τ₃) ^ 2))
            (Real.arctan y₂)) := by ring
    _ ≤ 4 * ∫ y₃ in (-5 / 2 : ℝ)..(5 / 2),
          G_uφ (y₃ / Real.sqrt (1 + y₂ ^ 2 + y₃ ^ 2)) (Real.arctan y₂) :=
        mul_le_mul_of_nonneg_left hray3 (by norm_num)
    _ ≤ 4 * (64 * ∫ u in (-1 : ℝ)..1, G_uφ u (Real.arctan y₂)) :=
        mul_le_mul_of_nonneg_left hB (by norm_num)
    _ = 256 * ∫ u in (-1 : ℝ)..1, G_uφ u (Real.arctan y₂) := by ring

/-- Sequential 1D `(τ₀, τ₃, τ₂) → (t, u, φ)` `L²` bound on the affine `{y₁ = 1}` cube. -/
theorem affineCap1_l2_le_w1L2Sq {F : Spacetime4 → ℝ} {M : ℝ}
    (hF : BoundedCkWithinRec 7 F M) (hHom : IsZeroHomogOnCone F)
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) (hx1 : 1 / 2 ≤ x 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    let z₀ := (x 1)⁻¹ • x
    h ^ 3 * (∫ τ₀ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1,
      F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2) ≤
      20000 * w1L2Sq F := by
  intro z₀
  have hx_cone : x ∈ SelfSimilarDoubleCone :=
    unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
  have hx1_pos : 0 < x 1 := by linarith
  have hc₀_pos : 0 < (x 1)⁻¹ := inv_pos.mpr hx1_pos
  have hz₀_cone : z₀ ∈ SelfSimilarDoubleCone := smul_mem_selfSimilarDoubleCone hx_cone hc₀_pos
  have hz1 : z₀ 1 = 1 := by dsimp [z₀]; exact inv_mul_cancel₀ (ne_of_gt hx1_pos)
  have hz23_sq : z₀ 2 ^ 2 + z₀ 3 ^ 2 ≤ 3 := by
    have hr2 := hx.1; unfold spatialRadiusSq at hr2
    have hc₀_le2 : (x 1)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hx1_pos two_pos]; norm_num at hx1 ⊢; linarith
    dsimp [z₀]
    have hsum : x 2 ^ 2 + x 3 ^ 2 ≤ 3 / 4 := by nlinarith
    calc ((x 1)⁻¹ * x 2) ^ 2 + ((x 1)⁻¹ * x 3) ^ 2
        = ((x 1)⁻¹) ^ 2 * (x 2 ^ 2 + x 3 ^ 2) := by ring
      _ ≤ 2 ^ 2 * (3 / 4) :=
          mul_le_mul (pow_le_pow_left₀ (le_of_lt hc₀_pos) hc₀_le2 2) hsum (by positivity) (by norm_num)
      _ = 3 := by norm_num
  have hz2_abs : |z₀ 2| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z₀ 3)]
  have hz3_abs : |z₀ 3| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z₀ 2)]
  have hF_c1 : ContDiffOn ℝ 1 F SelfSimilarDoubleCone := (hF.of_le (by norm_num)).contDiffOn
  have hF_c0 : ContinuousOn F SelfSimilarDoubleCone := hF_c1.continuousOn
  let cube := Set.Icc (0 : ℝ) 1
  let box5 := Set.Icc (-5 / 2 : ℝ) (5 / 2)
  have hle01 : (0 : ℝ) ≤ 1 := by norm_num
  have hemb_cont : Continuous (fun p : ℝ × ℝ × ℝ => affineCap1Embed z₀ h p.1 p.2.1 p.2.2) := by
    rw [continuous_pi_iff]; intro μ; fin_cases μ <;> (simp [affineCap1Embed]; fun_prop)
  have hF3_cont : ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ => F (affineCap1Embed z₀ h p.1.1 p.1.2 p.2) ^ 2)
      ((cube ×ˢ cube) ×ˢ cube) := by
    refine (hF_c0.comp ?_ ?_).pow 2
    · exact (hemb_cont.comp (continuous_fst.fst.prodMk
        (continuous_fst.snd.prodMk continuous_snd))).continuousOn
    · rintro ⟨⟨τ₀, τ₂⟩, τ₃⟩ ⟨⟨h0, h2⟩, h3⟩
      exact (affineCap1Embed_mem_cone hz₀_cone hz1 hh0 hh1 h0 h2 h3).1
  have hint3_cont : ContinuousOn
      (fun p : ℝ × ℝ => ∫ τ₃ in (0 : ℝ)..1, F (affineCap1Embed z₀ h p.1 p.2 τ₃) ^ 2)
      (cube ×ˢ cube) :=
    continuousOn_parametric_intervalIntegral hle01 hF3_cont
  have hswap1 :
      (∫ τ₀ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1,
        F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2) =
      ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1, ∫ τ₀ in (0 : ℝ)..1,
        F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2 := by
    rw [swap_intervalIntegral_of_continuousOn hle01 hle01 hint3_cont]
    refine intervalIntegral.integral_congr fun τ₂ hτ₂ => ?_
    rw [Set.uIcc_of_le hle01] at hτ₂
    have hslice : ContinuousOn
        (fun q : ℝ × ℝ => F (affineCap1Embed z₀ h q.1 τ₂ q.2) ^ 2) (cube ×ˢ cube) :=
      hF3_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
        fun q hq => ⟨⟨hq.1, hτ₂⟩, hq.2⟩
    exact swap_intervalIntegral_of_continuousOn hle01 hle01 hslice
  rw [hswap1]
  let G_uφ : ℝ → ℝ → ℝ := fun u φ => ∫ t in (-1 : ℝ)..1, F (unitRadiusEmbed t u φ) ^ 2
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ => G_uφ p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) (3 * Real.pi)) :=
    continuousOn_w1_t_integral_sq hF_c0
  have hG_nn : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ, 0 ≤ G_uφ u φ :=
    fun _ _ _ => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  let H_φ : ℝ → ℝ := fun φ => ∫ u in (-1 : ℝ)..1, G_uφ u φ
  have hH_cont : ContinuousOn H_φ (Set.Icc (-Real.pi) (3 * Real.pi)) :=
    continuousOn_w1_u_integral_sq hF_c0
  have hH_nn : ∀ φ : ℝ, 0 ≤ H_φ φ := fun φ =>
    intervalIntegral.integral_nonneg (by norm_num) fun u hu => hG_nn u hu φ
  have hy2_in : z₀ 2 ∈ box5 ∧ z₀ 2 + capSignOut (z₀ 2) * h ∈ box5 := by
    dsimp [box5]; rw [abs_le] at hz2_abs
    rcases capSignOut_eq_one_or_neg_one (z₀ 2) with hs | hs <;>
      (rw [hs]; refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  have hinner_le : ∀ τ₂ ∈ cube,
      h ^ 2 * (∫ τ₃ in (0 : ℝ)..1, ∫ τ₀ in (0 : ℝ)..1,
        F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2) ≤
        256 * H_φ (Real.arctan (z₀ 2 + capSignOut (z₀ 2) * h * τ₂)) :=
    fun _ hτ₂ => affineCap1_inner_y3_le hF_c1 hHom hz₀_cone hz1 hz2_abs hz3_abs hh0 hh1 hτ₂
  have hl2_c : ContinuousOn
      (fun τ₂ => h ^ 2 * ∫ τ₃ in (0 : ℝ)..1, ∫ τ₀ in (0 : ℝ)..1,
        F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2) cube := by
    let f2 : (ℝ × ℝ) → ℝ → ℝ := fun q τ₀ => F (affineCap1Embed z₀ h τ₀ q.1 q.2) ^ 2
    have hf2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => f2 p.1 p.2) ((cube ×ˢ cube) ×ˢ cube) := by
      refine (hF_c0.comp ?_ ?_).pow 2
      · exact (hemb_cont.comp (continuous_snd.prodMk
          (continuous_fst.fst.prodMk continuous_fst.snd))).continuousOn
      · rintro ⟨⟨τ₂, τ₃⟩, τ₀⟩ ⟨⟨h2, h3⟩, h0⟩
        exact (affineCap1Embed_mem_cone hz₀_cone hz1 hh0 hh1 h0 h2 h3).1
    have hf1 : ContinuousOn (fun q : ℝ × ℝ => ∫ τ₀ in (0 : ℝ)..1, f2 q τ₀) (cube ×ˢ cube) :=
      continuousOn_parametric_intervalIntegral (f := f2) hle01 hf2
    exact continuousOn_const.mul
      (continuousOn_parametric_intervalIntegral
        (f := fun τ₂ τ₃ => ∫ τ₀ in (0 : ℝ)..1, f2 (τ₂, τ₃) τ₀) hle01 hf1)
  have hr_y2_c : ContinuousOn (fun y₂ => H_φ (Real.arctan y₂)) box5 :=
    hH_cont.comp Real.continuous_arctan.continuousOn fun y₂ _ => by
      have a1 := Real.neg_pi_div_two_lt_arctan y₂
      have a2 := Real.arctan_lt_pi_div_two y₂
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hr2_c : ContinuousOn
      (fun τ₂ => 256 * H_φ (Real.arctan (z₀ 2 + capSignOut (z₀ 2) * h * τ₂))) cube := by
    let aff2 : ℝ → ℝ := fun τ₂ => z₀ 2 + capSignOut (z₀ 2) * h * τ₂
    have haff2 : ContinuousOn aff2 cube :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have hcomp : ContinuousOn ((fun y₂ => H_φ (Real.arctan y₂)) ∘ aff2) cube :=
      hr_y2_c.comp haff2 fun τ₂ hτ₂ => by
        dsimp [aff2, box5]; rw [abs_le] at hz2_abs
        have hht1 : 0 ≤ h * τ₂ := mul_nonneg (le_of_lt hh0) hτ₂.1
        have hht2 : h * τ₂ ≤ 1 / 2 := by
          simpa using mul_le_mul hh1 hτ₂.2 hτ₂.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rcases capSignOut_eq_one_or_neg_one (z₀ 2) with hs | hs <;>
          (rw [hs]; constructor <;> linarith)
    exact continuousOn_const.mul hcomp
  have hm2 := intervalIntegral.integral_mono_on hle01
    (intervalIntegrable_of_continuousOn_Icc hle01 hl2_c)
    (intervalIntegrable_of_continuousOn_Icc hle01 hr2_c) hinner_le
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm2
  have hray2 := mul_integral_unit_ray_le_range (capSignOut_eq_one_or_neg_one _) hh0
    hy2_in.1 hy2_in.2 hr_y2_c (fun _ _ => hH_nn _)
  have hm2' := mul_le_mul_of_nonneg_left hm2 (le_of_lt hh0)
  have hC := affineCap1_stepC_y2 hF_c0
  have hw1_nn : 0 ≤ w1L2Sq F := w1L2Sq_nonneg hF_c0
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  calc h ^ 3 * (∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1, ∫ τ₀ in (0 : ℝ)..1,
          F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2)
      = h * (h ^ 2 * ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1, ∫ τ₀ in (0 : ℝ)..1,
          F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2) := by ring
    _ ≤ h * (256 * ∫ τ₂ in (0 : ℝ)..1,
          H_φ (Real.arctan (z₀ 2 + capSignOut (z₀ 2) * h * τ₂))) := hm2'
    _ = 256 * (h * ∫ τ₂ in (0 : ℝ)..1,
          H_φ (Real.arctan (z₀ 2 + capSignOut (z₀ 2) * h * τ₂))) := by ring
    _ ≤ 256 * ∫ y₂ in (-5 / 2 : ℝ)..(5 / 2), H_φ (Real.arctan y₂) :=
        mul_le_mul_of_nonneg_left hray2 (by norm_num)
    _ ≤ 256 * (8 * ((2 * Real.pi) * w1L2Sq F)) := mul_le_mul_of_nonneg_left hC (by norm_num)
    _ ≤ 256 * (8 * ((2 * 4) * w1L2Sq F)) := by gcongr
    _ ≤ 20000 * w1L2Sq F := by linarith

/-! ## Part 4: `{x₁ ≥ 1/2}` `L²`–`C⁷` Cap Bound and 6-Cap `SO(3)` Coverage -/

private lemma cube_l1_sq_le_l2 {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2)
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1)) :
    (∫ τ₀ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1, |G τ₀ τ₂ τ₃|) ^ 2 ≤
      ∫ τ₀ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1, G τ₀ τ₂ τ₃ ^ 2 := by
  have hle01 : (0 : ℝ) ≤ 1 := by norm_num
  let cube := Set.Icc (0 : ℝ) 1
  have habs_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => |G p.1.1 p.1.2 p.2|)
      ((cube ×ˢ cube) ×ˢ cube) := ContinuousOn.abs hG
  have hsq_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2 ^ 2)
      ((cube ×ˢ cube) ×ˢ cube) := hG.pow 2
  have ha3_cont : ContinuousOn
      (fun q : ℝ × ℝ => ∫ τ₃ in (0 : ℝ)..1, |G q.1 q.2 τ₃|) (cube ×ˢ cube) :=
    continuousOn_parametric_intervalIntegral
      (f := fun (q : ℝ × ℝ) τ₃ => |G q.1 q.2 τ₃|) hle01 habs_cont
  have hs3_cont : ContinuousOn
      (fun q : ℝ × ℝ => ∫ τ₃ in (0 : ℝ)..1, G q.1 q.2 τ₃ ^ 2) (cube ×ˢ cube) :=
    continuousOn_parametric_intervalIntegral
      (f := fun (q : ℝ × ℝ) τ₃ => G q.1 q.2 τ₃ ^ 2) hle01 hsq_cont
  have ha2_cont : ContinuousOn
      (fun τ₀ => ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1, |G τ₀ τ₂ τ₃|) cube :=
    continuousOn_parametric_intervalIntegral
      (f := fun τ₀ τ₂ => ∫ τ₃ in (0 : ℝ)..1, |G τ₀ τ₂ τ₃|) hle01 ha3_cont
  have hs2_cont : ContinuousOn
      (fun τ₀ => ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1, G τ₀ τ₂ τ₃ ^ 2) cube :=
    continuousOn_parametric_intervalIntegral
      (f := fun τ₀ τ₂ => ∫ τ₃ in (0 : ℝ)..1, G τ₀ τ₂ τ₃ ^ 2) hle01 hs3_cont
  have hcs_inner : ∀ τ₀ ∈ cube, ∀ τ₂ ∈ cube,
      (∫ τ₃ in (0 : ℝ)..1, |G τ₀ τ₂ τ₃|) ^ 2 ≤ ∫ τ₃ in (0 : ℝ)..1, G τ₀ τ₂ τ₃ ^ 2 := by
    intro τ₀ h0 τ₂ h2
    have hc : ContinuousOn (fun τ₃ => |G τ₀ τ₂ τ₃|) cube :=
      habs_cont.comp ((continuous_const (y := (τ₀, τ₂))).prodMk continuous_id).continuousOn
        fun _ h3 => ⟨⟨h0, h2⟩, h3⟩
    simpa only [sq_abs] using sq_integral_unit_le_integral_sq hc
  have hcs_mid : ∀ τ₀ ∈ cube,
      (∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1, |G τ₀ τ₂ τ₃|) ^ 2 ≤
        ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1, G τ₀ τ₂ τ₃ ^ 2 := by
    intro τ₀ h0
    have hc2 : ContinuousOn (fun τ₂ => ∫ τ₃ in (0 : ℝ)..1, |G τ₀ τ₂ τ₃|) cube :=
      ha3_cont.comp ((continuous_const (y := τ₀)).prodMk continuous_id).continuousOn
        fun _ h2 => ⟨h0, h2⟩
    have hs2 : ContinuousOn (fun τ₂ => ∫ τ₃ in (0 : ℝ)..1, G τ₀ τ₂ τ₃ ^ 2) cube :=
      hs3_cont.comp ((continuous_const (y := τ₀)).prodMk continuous_id).continuousOn
        fun _ h2 => ⟨h0, h2⟩
    exact le_trans (sq_integral_unit_le_integral_sq hc2)
      (intervalIntegral.integral_mono_on hle01
        (intervalIntegrable_of_continuousOn_Icc hle01 (hc2.pow 2))
        (intervalIntegrable_of_continuousOn_Icc hle01 hs2)
        (fun τ₂ h2 => hcs_inner τ₀ h0 τ₂ h2))
  exact le_trans (sq_integral_unit_le_integral_sq ha2_cont)
    (intervalIntegral.integral_mono_on hle01
      (intervalIntegrable_of_continuousOn_Icc hle01 (ha2_cont.pow 2))
      (intervalIntegrable_of_continuousOn_Icc hle01 hs2_cont) hcs_mid)

/-- Combining the `{x₁ ≥ 1/2}` `L¹`–`C⁷` IBP bound, 3D Cauchy–Schwarz on `[0, 1]³`, and the
`L²` change-of-variables bound gives the `{x₁ ≥ 1/2}` cap `C²` interpolation inequality. -/
theorem abs_iteratedPDWithin_x1_cap_le_w1L2Sq {F : Spacetime4 → ℝ} {M : ℝ}
    (hF : BoundedCkWithinRec 7 F M) (hHom : IsZeroHomogOnCone F)
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) (hx1 : 1 / 2 ≤ x 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (I : List (Fin 4)) (hI : I.length ≤ 2) :
    |iteratedPDWithin I F x| ≤ (6 * 10 ^ 28 : ℝ) *
      ((h ^ 2)⁻¹ * (Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq F) + h ^ 5 * M) := by
  let z₀ := (x 1)⁻¹ • x
  let J_int := ∫ τ₀ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1,
    |F (affineCap1Embed z₀ h τ₀ τ₂ τ₃)|
  let L2_cube := ∫ τ₀ in (0 : ℝ)..1, ∫ τ₂ in (0 : ℝ)..1, ∫ τ₃ in (0 : ℝ)..1,
    F (affineCap1Embed z₀ h τ₀ τ₂ τ₃) ^ 2
  have hx_cone : x ∈ SelfSimilarDoubleCone :=
    unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
  have hx1_pos : 0 < x 1 := by linarith
  have hz₀_cone : z₀ ∈ SelfSimilarDoubleCone :=
    smul_mem_selfSimilarDoubleCone hx_cone (inv_pos.mpr hx1_pos)
  have hz1 : z₀ 1 = 1 := by dsimp [z₀]; exact inv_mul_cancel₀ (ne_of_gt hx1_pos)
  have hF_c0 : ContinuousOn F SelfSimilarDoubleCone :=
    (hF.of_le (by norm_num : 0 ≤ 7)).contDiffOn.continuousOn
  have hle01 : (0 : ℝ) ≤ 1 := by norm_num
  let cube := Set.Icc (0 : ℝ) 1
  have hemb_cont : Continuous (fun p : ℝ × ℝ × ℝ => affineCap1Embed z₀ h p.1 p.2.1 p.2.2) := by
    rw [continuous_pi_iff]; intro μ; fin_cases μ <;> (simp [affineCap1Embed]; fun_prop)
  have hG_cont : ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ => F (affineCap1Embed z₀ h p.1.1 p.1.2 p.2))
      ((cube ×ˢ cube) ×ˢ cube) := by
    refine hF_c0.comp ?_ ?_
    · exact (hemb_cont.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).continuousOn
    · rintro ⟨⟨τ₀, τ₂⟩, τ₃⟩ ⟨⟨h0, h2⟩, h3⟩
      exact (affineCap1Embed_mem_cone hz₀_cone hz1 hh0 hh1 h0 h2 h3).1
  have hJ_sq_le : J_int ^ 2 ≤ L2_cube :=
    cube_l1_sq_le_l2 (G := fun τ₀ τ₂ τ₃ => F (affineCap1Embed z₀ h τ₀ τ₂ τ₃)) hG_cont
  have hl2_bound : h ^ 3 * L2_cube ≤ 20000 * w1L2Sq F :=
    affineCap1_l2_le_w1L2Sq hF hHom hx hx1 hh0 hh1
  have hh3_pos : 0 < h ^ 3 := pow_pos hh0 3
  have hw1_nn : 0 ≤ w1L2Sq F := w1L2Sq_nonneg hF_c0
  have hJ_nn : 0 ≤ J_int :=
    intervalIntegral.integral_nonneg hle01 fun _ _ =>
      intervalIntegral.integral_nonneg hle01 fun _ _ =>
        intervalIntegral.integral_nonneg hle01 fun _ _ => abs_nonneg _
  have hJ_sq_w1 : J_int ^ 2 ≤ (h ^ 3)⁻¹ * (20000 * w1L2Sq F) := by
    have hmul : h ^ 3 * J_int ^ 2 ≤ 20000 * w1L2Sq F :=
      le_trans (mul_le_mul_of_nonneg_left hJ_sq_le (le_of_lt hh3_pos)) hl2_bound
    calc J_int ^ 2 = (h ^ 3)⁻¹ * (h ^ 3 * J_int ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hh3_pos), one_mul]
      _ ≤ (h ^ 3)⁻¹ * (20000 * w1L2Sq F) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hh3_pos))
  have hJ_le : J_int ≤ 150 * ((Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq F)) := by
    have hsq := Real.sqrt_le_sqrt hJ_sq_w1
    rw [Real.sqrt_sq hJ_nn, Real.sqrt_mul (inv_nonneg.mpr (le_of_lt hh3_pos)),
      Real.sqrt_inv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 20000)] at hsq
    have h20000 : Real.sqrt 20000 ≤ 150 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 150)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hr_nn : 0 ≤ (Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq F) := by positivity
    calc J_int ≤ (Real.sqrt (h ^ 3))⁻¹ * (Real.sqrt 20000 * Real.sqrt (w1L2Sq F)) := hsq
      _ = Real.sqrt 20000 * ((Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq F)) := by ring
      _ ≤ 150 * ((Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq F)) :=
          mul_le_mul_of_nonneg_right h20000 hr_nn
  have hl1 := abs_iteratedPDWithin_x1_cap_le_l1 hF hHom hx hx1 hh0 hh1 I hI
  have hM_nn : 0 ≤ M := hF.nonneg
  have hh2_inv_nn : 0 ≤ (h ^ 2)⁻¹ := by positivity
  have hterm1 : (h ^ 2)⁻¹ * J_int ≤
      150 * ((h ^ 2)⁻¹ * (Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq F)) := by
    calc (h ^ 2)⁻¹ * J_int
        ≤ (h ^ 2)⁻¹ * (150 * ((Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq F))) :=
            mul_le_mul_of_nonneg_left hJ_le hh2_inv_nn
      _ = 150 * ((h ^ 2)⁻¹ * (Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq F)) := by ring
  calc |iteratedPDWithin I F x|
      ≤ (4 * 10 ^ 26 : ℝ) * ((h ^ 2)⁻¹ * J_int + h ^ 5 * M) := hl1
    _ ≤ (4 * 10 ^ 26 : ℝ) *
          (150 * ((h ^ 2)⁻¹ * (Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq F)) + h ^ 5 * M) := by
        gcongr
    _ ≤ (6 * 10 ^ 28 : ℝ) *
          ((h ^ 2)⁻¹ * (Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq F) + h ^ 5 * M) := by
        have hA : 0 ≤ (h ^ 2)⁻¹ * (Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq F) := by positivity
        have hB : 0 ≤ h ^ 5 * M := by positivity
        nlinarith

/-! ### Signed Coordinate Permutations and Zero-Blowup `C^k` Invariance -/

/-- A signed permutation of the spatial coordinates `(x₁, x₂, x₃)` fixing `x₀ = t`. -/
structure SignedCoordPerm where
  perm : Equiv.Perm (Fin 4)
  perm_zero : perm 0 = 0
  sgn : Fin 4 → ℝ
  sgn_zero : sgn 0 = 1
  sgn_sq : ∀ μ, sgn μ ^ 2 = 1

namespace SignedCoordPerm

def apply (P : SignedCoordPerm) (x : Spacetime4) : Spacetime4 :=
  fun μ => P.sgn μ * x (P.perm μ)

def inv (P : SignedCoordPerm) : SignedCoordPerm where
  perm := P.perm.symm
  perm_zero := by simpa using congrArg P.perm.symm P.perm_zero.symm
  sgn := fun μ => P.sgn (P.perm.symm μ)
  sgn_zero := by
    have h0 : P.perm.symm 0 = 0 := by simpa using congrArg P.perm.symm P.perm_zero.symm
    rw [h0, P.sgn_zero]
  sgn_sq := fun μ => P.sgn_sq (P.perm.symm μ)

lemma apply_inv (P : SignedCoordPerm) (x : Spacetime4) : P.apply (P.inv.apply x) = x := by
  ext μ; simp only [apply, inv, Equiv.symm_apply_apply]
  have hs := P.sgn_sq μ
  calc P.sgn μ * (P.sgn μ * x μ) = P.sgn μ ^ 2 * x μ := by ring
    _ = 1 * x μ := by rw [hs]
    _ = x μ := one_mul _

lemma inv_apply (P : SignedCoordPerm) (x : Spacetime4) : P.inv.apply (P.apply x) = x := by
  ext μ; simp only [apply, inv, Equiv.apply_symm_apply]
  have hs := P.sgn_sq (P.perm.symm μ)
  calc P.sgn (P.perm.symm μ) * (P.sgn (P.perm.symm μ) * x μ)
      = P.sgn (P.perm.symm μ) ^ 2 * x μ := by ring
    _ = 1 * x μ := by rw [hs]
    _ = x μ := one_mul _

lemma apply_smul (P : SignedCoordPerm) (c : ℝ) (x : Spacetime4) :
    P.apply (c • x) = c • P.apply x := by
  ext μ; simp only [apply, Pi.smul_apply, smul_eq_mul]; ring

lemma apply_basisVec (P : SignedCoordPerm) (ν : Fin 4) :
    P.apply (Pi.single ν (1 : ℝ)) = P.sgn (P.perm.symm ν) • Pi.single (P.perm.symm ν) (1 : ℝ) := by
  ext μ; simp only [apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : P.perm μ = ν
  · have h' : μ = P.perm.symm ν := by rw [← h, Equiv.symm_apply_apply]
    subst h'; simp [Equiv.apply_symm_apply]
  · have h' : μ ≠ P.perm.symm ν := fun heq => h (by rw [heq, Equiv.apply_symm_apply])
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

def clm (P : SignedCoordPerm) : Spacetime4 →L[ℝ] Spacetime4 :=
  LinearMap.toContinuousLinearMap
    { toFun := P.apply
      map_add' := fun x y => by ext μ; simp only [apply, Pi.add_apply]; ring
      map_smul' := fun c x => by ext μ; simp only [apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

lemma spatialRadiusSq_apply (P : SignedCoordPerm) (x : Spacetime4) :
    spatialRadiusSq (P.apply x) = spatialRadiusSq x := by
  have hsum : ∀ y : Spacetime4,
      spatialRadiusSq y = (∑ μ : Fin 4, y μ ^ 2) - y 0 ^ 2 := by
    intro y; unfold spatialRadiusSq
    rw [Fin.sum_univ_four]; ring
  rw [hsum (P.apply x), hsum x]
  have h0 : P.apply x 0 = x 0 := by simp [apply, P.perm_zero, P.sgn_zero]
  rw [h0]
  have htot : (∑ μ : Fin 4, P.apply x μ ^ 2) = ∑ μ : Fin 4, x μ ^ 2 := by
    calc (∑ μ : Fin 4, P.apply x μ ^ 2)
        = ∑ μ : Fin 4, P.sgn μ ^ 2 * x (P.perm μ) ^ 2 := by
            refine Finset.sum_congr rfl fun μ _ => ?_; simp only [apply]; ring
      _ = ∑ μ : Fin 4, x (P.perm μ) ^ 2 := by
            refine Finset.sum_congr rfl fun μ _ => ?_; rw [P.sgn_sq μ, one_mul]
      _ = ∑ μ : Fin 4, x μ ^ 2 := Equiv.sum_comp P.perm (fun μ => x μ ^ 2)
  rw [htot]

lemma mem_cone (P : SignedCoordPerm) {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    P.apply x ∈ SelfSimilarDoubleCone := by
  refine ⟨?_, ?_⟩
  · rw [P.spatialRadiusSq_apply]; exact hx.1
  · rw [P.spatialRadiusSq_apply]; simp only [apply, P.perm_zero, P.sgn_zero, one_mul]; exact hx.2

lemma mem_unitSlice (P : SignedCoordPerm) {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) :
    P.apply x ∈ UnitRadiusDoubleConeSlice := by
  refine ⟨?_, ?_⟩
  · rw [P.spatialRadiusSq_apply]; exact hx.1
  · simp only [apply, P.perm_zero, P.sgn_zero, one_mul]; exact hx.2

lemma partialDerivWithin_comp (P : SignedCoordPerm) {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone) (ν : Fin 4)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    partialDerivWithin SelfSimilarDoubleCone (F ∘ P.apply) ν x =
      P.sgn (P.perm.symm ν) *
        partialDerivWithin SelfSimilarDoubleCone F (P.perm.symm ν) (P.apply x) := by
  unfold partialDerivWithin
  have hdiffF : DifferentiableWithinAt ℝ F SelfSimilarDoubleCone (P.apply x) :=
    hF.differentiableOn (by norm_num) (P.apply x) (P.mem_cone hx)
  have hdiffP : DifferentiableWithinAt ℝ P.clm SelfSimilarDoubleCone x :=
    P.clm.differentiableAt.differentiableWithinAt
  have hcomp : fderivWithin ℝ (F ∘ P.apply) SelfSimilarDoubleCone x =
      (fderivWithin ℝ F SelfSimilarDoubleCone (P.apply x)).comp P.clm := by
    have h1 := fderivWithin_comp x hdiffF hdiffP
      (fun y hy => P.mem_cone hy) (uniqueDiffOn_selfSimilarDoubleCone x hx)
    have h2 : fderivWithin ℝ P.apply SelfSimilarDoubleCone x = P.clm :=
      P.clm.hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_selfSimilarDoubleCone x hx)
    rw [h2] at h1
    exact h1
  rw [hcomp]
  change fderivWithin ℝ F SelfSimilarDoubleCone (P.apply x) (P.apply (Pi.single ν 1)) = _
  rw [P.apply_basisVec, map_smul, smul_eq_mul]

lemma isZeroHomogOnCone_comp (P : SignedCoordPerm) {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone)
    (hHom : IsZeroHomogOnCone F) : IsZeroHomogOnCone (F ∘ P.apply) := by
  intro x hx
  calc ∑ α : Fin 4, x α * partialDerivWithin SelfSimilarDoubleCone (F ∘ P.apply) α x
      = ∑ α : Fin 4, P.apply x (P.perm.symm α) *
          partialDerivWithin SelfSimilarDoubleCone F (P.perm.symm α) (P.apply x) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [P.partialDerivWithin_comp hF α hx]
          simp only [apply, Equiv.apply_symm_apply]
          ring
    _ = ∑ β : Fin 4, P.apply x β *
          partialDerivWithin SelfSimilarDoubleCone F β (P.apply x) :=
          Equiv.sum_comp P.perm.symm
            (fun β => P.apply x β * partialDerivWithin SelfSimilarDoubleCone F β (P.apply x))
    _ = 0 := hHom (P.apply x) (P.mem_cone hx)

lemma abs_sgn (P : SignedCoordPerm) (μ : Fin 4) : |P.sgn μ| = 1 := by
  have h := P.sgn_sq μ
  have h2 : |P.sgn μ| ^ 2 = 1 ^ 2 := by rw [sq_abs, h]; norm_num
  have hpos : |P.sgn μ| = 1 ∨ |P.sgn μ| = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp h2
  rcases hpos with h1 | hneg
  · exact h1
  · linarith [abs_nonneg (P.sgn μ)]

lemma boundedCkWithinRec_comp (P : SignedCoordPerm) :
    ∀ {k : ℕ} {F : Spacetime4 → ℝ} {M : ℝ},
      BoundedCkWithinRec k F M → BoundedCkWithinRec k (F ∘ P.apply) M
  | 0, F, M, ⟨hC0, hB0⟩ => by
      refine ⟨hC0.comp P.clm.contDiff.contDiffOn (fun y hy => P.mem_cone hy), fun x hx => ?_⟩
      exact hB0 (P.apply x) (P.mem_unitSlice hx)
  | k + 1, F, M, ⟨hCk1, hB0, hD⟩ => by
      refine ⟨hCk1.comp P.clm.contDiff.contDiffOn (fun y hy => P.mem_cone hy),
        fun x hx => hB0 (P.apply x) (P.mem_unitSlice hx), fun ν => ?_⟩
      have hF1 : ContDiffOn ℝ 1 F SelfSimilarDoubleCone :=
        hCk1.of_le (by exact_mod_cast Nat.succ_pos k)
      have hrec := P.boundedCkWithinRec_comp (hD (P.perm.symm ν))
      have hrec_smul := hrec.const_mul (P.sgn (P.perm.symm ν))
      have hB_eq : |P.sgn (P.perm.symm ν)| * M = M := by rw [P.abs_sgn, one_mul]
      rw [hB_eq] at hrec_smul
      exact hrec_smul.congr fun x hx => (P.partialDerivWithin_comp hF1 ν hx).symm

private lemma contDiffOn_iteratedPDWithin :
    ∀ (I : List (Fin 4)) {k : ℕ} {F : Spacetime4 → ℝ},
      ContDiffOn ℝ ((k + I.length : ℕ) : WithTop ℕ∞) F SelfSimilarDoubleCone →
      ContDiffOn ℝ (k : WithTop ℕ∞) (iteratedPDWithin I F) SelfSimilarDoubleCone
  | [], _, _, hF => by simpa using hF
  | α :: I, k, F, hF => by
      have hsub : ContDiffOn ℝ (((k + 1) + I.length : ℕ) : WithTop ℕ∞) F SelfSimilarDoubleCone := by
        have hlen : (k + 1) + I.length = k + (α :: I).length := by simp [List.length_cons]; omega
        rw [hlen]; exact hF
      exact contDiffOn_partialDerivWithin_succ (n := k) (contDiffOn_iteratedPDWithin I hsub) α

lemma iteratedPDWithin_comp (P : SignedCoordPerm) :
    ∀ (I : List (Fin 4)) {F : Spacetime4 → ℝ},
      ContDiffOn ℝ (I.length : WithTop ℕ∞) F SelfSimilarDoubleCone →
      ∃ s : ℝ, |s| = 1 ∧ ∀ x ∈ SelfSimilarDoubleCone,
        iteratedPDWithin I (F ∘ P.apply) x =
          s * iteratedPDWithin (I.map P.perm.symm) F (P.apply x)
  | [], _, _ => ⟨1, by norm_num, fun _ _ => by simp⟩
  | ν :: rest, F, hF => by
      have hF_rest_cd : ContDiffOn ℝ (rest.length : WithTop ℕ∞) F SelfSimilarDoubleCone :=
        hF.of_le (by simp)
      obtain ⟨s, hs, hEq⟩ := P.iteratedPDWithin_comp rest hF_rest_cd
      have hG_c1 : ContDiffOn ℝ 1 (iteratedPDWithin (rest.map P.perm.symm) F)
          SelfSimilarDoubleCone := by
        have hlen : (1 + (rest.map P.perm.symm).length : ℕ) = (ν :: rest).length := by
          simp; omega
        exact contDiffOn_iteratedPDWithin (rest.map P.perm.symm) (k := 1) (hlen ▸ hF)
      refine ⟨s * P.sgn (P.perm.symm ν), by rw [abs_mul, hs, P.abs_sgn, one_mul], fun x hx => ?_⟩
      simp only [iteratedPDWithin_cons, List.map_cons]
      rw [partialDerivWithin_cone_congr hEq hx ν]
      have hGP_c1 : ContDiffOn ℝ 1
          (fun y => iteratedPDWithin (rest.map P.perm.symm) F (P.apply y))
          SelfSimilarDoubleCone :=
        hG_c1.comp P.clm.contDiff.contDiffOn (fun y hy => P.mem_cone hy)
      rw [partialDerivWithin_cone_mul_fn contDiffOn_const hGP_c1 ν x hx,
        partialDerivWithin_const, zero_mul, zero_add]
      change s * partialDerivWithin SelfSimilarDoubleCone
          (iteratedPDWithin (rest.map P.perm.symm) F ∘ P.apply) ν x = _
      rw [P.partialDerivWithin_comp hG_c1 ν hx]
      ring

lemma abs_iteratedPDWithin_comp (P : SignedCoordPerm) (I : List (Fin 4))
    {F : Spacetime4 → ℝ} (hF : ContDiffOn ℝ (I.length : WithTop ℕ∞) F SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    |iteratedPDWithin I (F ∘ P.apply) x| =
      |iteratedPDWithin (I.map P.perm.symm) F (P.apply x)| := by
  obtain ⟨s, hs, hEq⟩ := P.iteratedPDWithin_comp I hF
  rw [hEq x hx, abs_mul, hs, one_mul]

end SignedCoordPerm

/-! ### `SO(3)` `w1L2Sq` Invariance (`rotZ` and `rotY`) -/

/-- Spatial rotation around the `x₃`-axis by angle `θ`. -/
noncomputable def rotZ (θ : ℝ) (x : Spacetime4) : Spacetime4 :=
  fin4Select (x 0)
    (Real.cos θ * x 1 - Real.sin θ * x 2)
    (Real.sin θ * x 1 + Real.cos θ * x 2)
    (x 3)

lemma rotZ_unitRadiusEmbed (θ t u φ : ℝ) :
    rotZ θ (unitRadiusEmbed t u φ) = unitRadiusEmbed t u (φ + θ) := by
  ext μ; fin_cases μ <;>
    simp [rotZ, unitRadiusEmbed, fin4Select, Real.cos_add, Real.sin_add] <;> ring

theorem w1L2Sq_comp_rotZ {F : Spacetime4 → ℝ} (hF_c0 : ContinuousOn F SelfSimilarDoubleCone)
    (θ : ℝ) : w1L2Sq (F ∘ rotZ θ) = w1L2Sq F := by
  unfold w1L2Sq sphereAvg azimuthalAvg
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
  refine congrArg ((1 / (2 * Real.pi)) * ·) ?_
  let f : ℝ → ℝ := fun φ => F (unitRadiusEmbed t u φ) ^ 2
  have hcongr : (∫ φ in (0 : ℝ)..(2 * Real.pi), (F ∘ rotZ θ) (unitRadiusEmbed t u φ) ^ 2) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), f (φ + θ) := by
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [Function.comp_apply, rotZ_unitRadiusEmbed, f]
  have hcont : Continuous f := by
    have hco : ContinuousOn f Set.univ :=
      (hF_c0.comp (continuous_unitRadiusEmbed.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
        fun φ _ => unitRadiusEmbed_mem_selfSimilarDoubleCone ht hu φ).pow 2
    exact continuousOn_univ.mp hco
  have hper : ∀ φ : ℝ, f (φ + 2 * Real.pi) = f φ := fun φ => by
    dsimp [f]; rw [unitRadiusEmbed_add_two_pi]
  have h1 : (∫ φ in (0 : ℝ)..θ, f φ) + ∫ φ in θ..(2 * Real.pi + θ), f φ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi + θ), f φ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have h2 : (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ) +
      ∫ φ in (2 * Real.pi)..(2 * Real.pi + θ), f φ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi + θ), f φ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have h3 : (∫ φ in (2 * Real.pi)..(2 * Real.pi + θ), f φ) = ∫ φ in (0 : ℝ)..θ, f φ := by
    have hshift := intervalIntegral.integral_comp_add_right f (2 * Real.pi) (a := (0 : ℝ)) (b := θ)
    rw [zero_add, add_comm θ (2 * Real.pi)] at hshift
    rw [← hshift]
    exact intervalIntegral.integral_congr fun φ _ => hper φ
  rw [hcongr, intervalIntegral.integral_comp_add_right f θ, zero_add]
  change ∫ φ in θ..(2 * Real.pi + θ), f φ = ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ
  linarith

/-- Spatial rotation in the `(x₁, x₃)`-plane (around the `x₂`-axis) by angle `θ`. -/
noncomputable def rotY (θ : ℝ) (x : Spacetime4) : Spacetime4 :=
  fin4Select (x 0)
    (Real.cos θ * x 1 + Real.sin θ * x 3)
    (x 2)
    (-Real.sin θ * x 1 + Real.cos θ * x 3)

noncomputable def rotYCLM (θ : ℝ) : Spacetime4 →L[ℝ] Spacetime4 :=
  LinearMap.toContinuousLinearMap
    { toFun := rotY θ
      map_add' := fun x y => by
        ext μ; fin_cases μ <;> simp [rotY] <;> ring
      map_smul' := fun c x => by
        ext μ; fin_cases μ <;> simp [rotY] <;> ring }

lemma spatialRadiusSq_rotY (θ : ℝ) (x : Spacetime4) :
    spatialRadiusSq (rotY θ x) = spatialRadiusSq x := by
  unfold spatialRadiusSq rotY
  simp only [fin4Select_one, fin4Select_two, fin4Select_three]
  have hcs := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]

lemma rotY_mem_cone (θ : ℝ) {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    rotY θ x ∈ SelfSimilarDoubleCone := by
  refine ⟨?_, ?_⟩
  · rw [spatialRadiusSq_rotY]; exact hx.1
  · rw [spatialRadiusSq_rotY]; simp only [rotY, fin4Select_zero]; exact hx.2

lemma rotY_so3Gen_one (θ : ℝ) (x : Spacetime4) :
    rotY θ (so3Gen 1 x) = so3Gen 1 (rotY θ x) := by
  ext μ; fin_cases μ <;> (simp [rotY, so3Gen_one_apply]; try ring)

lemma hasDerivAt_rotY (θ : ℝ) (x : Spacetime4) :
    HasDerivAt (fun α => rotY α x) (so3Gen 1 (rotY θ x)) θ := by
  rw [hasDerivAt_pi]; intro μ; fin_cases μ
  · change HasDerivAt (fun α => rotY α x 0) (so3Gen 1 (rotY θ x) 0) θ
    simp only [rotY, fin4Select_zero, so3Gen_one_apply]
    exact hasDerivAt_const θ (x 0)
  · change HasDerivAt (fun α => rotY α x 1) (so3Gen 1 (rotY θ x) 1) θ
    simp only [rotY, fin4Select_one, fin4Select_three, so3Gen_one_apply]
    have h1 := ((Real.hasDerivAt_cos θ).mul_const (x 1)).add
      ((Real.hasDerivAt_sin θ).mul_const (x 3))
    convert h1 using 1
  · change HasDerivAt (fun α => rotY α x 2) (so3Gen 1 (rotY θ x) 2) θ
    simp only [rotY, fin4Select_two, so3Gen_one_apply]
    exact hasDerivAt_const θ (x 2)
  · change HasDerivAt (fun α => rotY α x 3) (so3Gen 1 (rotY θ x) 3) θ
    simp only [rotY, fin4Select_one, fin4Select_three, so3Gen_one_apply]
    have h1 := (((Real.hasDerivAt_sin θ).neg).mul_const (x 1)).add
      ((Real.hasDerivAt_cos θ).mul_const (x 3))
    convert h1 using 1; ring

lemma hasDerivAt_comp_rotY_sq {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone)
    (θ : ℝ) {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    HasDerivAt (fun α => F (rotY α x) ^ 2)
      (so3DerivWithin 1 (fun y => F (rotY θ y) ^ 2) x) θ := by
  have hF2 : ContDiffOn ℝ 1 (fun y => F y ^ 2) SelfSimilarDoubleCone := hF.pow 2
  have hdiff2 : DifferentiableWithinAt ℝ (fun y => F y ^ 2) SelfSimilarDoubleCone (rotY θ x) :=
    hF2.differentiableOn (by norm_num) (rotY θ x) (rotY_mem_cone θ hx)
  have hchain : HasDerivAt (fun α => F (rotY α x) ^ 2)
      (fderivWithin ℝ (fun y => F y ^ 2) SelfSimilarDoubleCone (rotY θ x)
        (so3Gen 1 (rotY θ x))) θ := by
    have h1 := hdiff2.hasFDerivWithinAt.comp_hasDerivWithinAt θ
      ((hasDerivAt_rotY θ x).hasDerivWithinAt (s := Set.univ))
      (fun α _ => rotY_mem_cone α hx)
    rw [hasDerivWithinAt_univ] at h1
    exact h1
  have hso3 : so3DerivWithin 1 (fun y => F (rotY θ y) ^ 2) x =
      fderivWithin ℝ (fun y => F y ^ 2) SelfSimilarDoubleCone (rotY θ x)
        (so3Gen 1 (rotY θ x)) := by
    unfold so3DerivWithin partialDerivWithin
    have hlin : ∑ α : Fin 4, so3Gen 1 x α *
        fderivWithin ℝ (fun y => F (rotY θ y) ^ 2) SelfSimilarDoubleCone x (Pi.single α 1) =
        fderivWithin ℝ (fun y => F (rotY θ y) ^ 2) SelfSimilarDoubleCone x (so3Gen 1 x) := by
      have hdecomp : so3Gen 1 x = ∑ α : Fin 4, so3Gen 1 x α • Pi.single α (1 : ℝ) := by
        ext μ; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecomp, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hlin]
    have hcomp : fderivWithin ℝ (fun y => F (rotY θ y) ^ 2) SelfSimilarDoubleCone x =
        (fderivWithin ℝ (fun y => F y ^ 2) SelfSimilarDoubleCone (rotY θ x)).comp (rotYCLM θ) := by
      have h1 := fderivWithin_comp x hdiff2 (rotYCLM θ).differentiableAt.differentiableWithinAt
        (fun y hy => rotY_mem_cone θ hy) (uniqueDiffOn_selfSimilarDoubleCone x hx)
      have h2 : fderivWithin ℝ (rotY θ) SelfSimilarDoubleCone x = rotYCLM θ :=
        (rotYCLM θ).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_selfSimilarDoubleCone x hx)
      rw [h2] at h1
      exact h1
    rw [hcomp]
    change fderivWithin ℝ (fun y => F y ^ 2) SelfSimilarDoubleCone (rotY θ x)
      (rotY θ (so3Gen 1 x)) = _
    rw [rotY_so3Gen_one]
  rw [hso3]; exact hchain

lemma continuous_rotY_prod : Continuous (fun p : ℝ × Spacetime4 => rotY p.1 p.2) := by
  rw [continuous_pi_iff]; intro μ; fin_cases μ <;> (simp [rotY]; fun_prop)

private lemma continuousOn_so3Deriv_rotY_sq {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone) :
    ContinuousOn
      (fun p : ℝ × Spacetime4 => so3DerivWithin 1 (fun y => F (rotY p.1 y) ^ 2) p.2)
      (Set.univ ×ˢ SelfSimilarDoubleCone) := by
  have hF2 : ContDiffOn ℝ 1 (fun y => F y ^ 2) SelfSimilarDoubleCone := hF.pow 2
  have heq : ∀ p ∈ Set.univ ×ˢ SelfSimilarDoubleCone,
      so3DerivWithin 1 (fun y => F (rotY p.1 y) ^ 2) p.2 =
        so3DerivWithin 1 (fun y => F y ^ 2) (rotY p.1 p.2) := by
    intro p hp
    have h1 := hasDerivAt_comp_rotY_sq hF p.1 hp.2
    have h2 : HasDerivAt (fun α => F (rotY α p.2) ^ 2)
        (so3DerivWithin 1 (fun y => F y ^ 2) (rotY p.1 p.2)) p.1 := by
      have hdiff2 : DifferentiableWithinAt ℝ (fun y => F y ^ 2) SelfSimilarDoubleCone
          (rotY p.1 p.2) := hF2.differentiableOn (by norm_num) _ (rotY_mem_cone p.1 hp.2)
      have hc := hdiff2.hasFDerivWithinAt.comp_hasDerivWithinAt p.1
        ((hasDerivAt_rotY p.1 p.2).hasDerivWithinAt (s := Set.univ))
        (fun α _ => rotY_mem_cone α hp.2)
      rw [hasDerivWithinAt_univ] at hc
      have hval : so3DerivWithin 1 (fun y => F y ^ 2) (rotY p.1 p.2) =
          fderivWithin ℝ (fun y => F y ^ 2) SelfSimilarDoubleCone (rotY p.1 p.2)
            (so3Gen 1 (rotY p.1 p.2)) := by
        unfold so3DerivWithin partialDerivWithin
        have hdecomp : so3Gen 1 (rotY p.1 p.2) =
            ∑ α : Fin 4, so3Gen 1 (rotY p.1 p.2) α • Pi.single α (1 : ℝ) := by
          ext μ; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hdecomp, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_; rw [map_smul, smul_eq_mul]
      rw [hval]
      exact hc
    exact h1.unique h2
  refine ContinuousOn.congr ?_ heq
  exact (contDiffOn_so3DerivWithin (n := 0) 1 hF2).continuousOn.comp
    continuous_rotY_prod.continuousOn fun p hp => rotY_mem_cone p.1 hp.2

private lemma hasDerivAt_intervalIntegral_of_cont_bound
    {g g' : ℝ → ℝ → ℝ} {a b α₀ ε B : ℝ} (hab : a ≤ b) (hε_pos : 0 < ε)
    (hg_cont : ∀ β, ContinuousOn (g β) (Set.Icc a b))
    (hg'_cont : ContinuousOn (g' α₀) (Set.Icc a b))
    (hbound : ∀ t ∈ Set.Icc a b, ∀ β ∈ Metric.ball α₀ ε, |g' β t| ≤ B)
    (hderiv : ∀ t ∈ Set.Icc a b, ∀ β ∈ Metric.ball α₀ ε, HasDerivAt (fun γ => g γ t) (g' β t) β) :
    HasDerivAt (fun β => ∫ t in a..b, g β t) (∫ t in a..b, g' α₀ t) α₀ := by
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := g) (F' := g') (bound := fun _ => B) (a := a) (b := b) (x₀ := α₀)
    (Metric.ball_mem_nhds α₀ hε_pos)
    (Filter.Eventually.of_forall fun β => by
      rw [Set.uIoc_of_le hab]
      exact (intervalIntegrable_of_continuousOn_Icc hab (hg_cont β)).1.aestronglyMeasurable)
    (intervalIntegrable_of_continuousOn_Icc hab (hg_cont α₀))
    (by
      rw [Set.uIoc_of_le hab]
      exact (intervalIntegrable_of_continuousOn_Icc hab hg'_cont).1.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht => by
      rw [Set.uIoc_of_le hab] at ht
      intro β hβ
      simpa [Real.norm_eq_abs] using hbound t ⟨le_of_lt ht.1, ht.2⟩ β hβ)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht β hβ => by
      rw [Set.uIoc_of_le hab] at ht
      exact hderiv t ⟨le_of_lt ht.1, ht.2⟩ β hβ)
  exact hdiff.2

private lemma continuous_unitRadiusEmbed_phi (s u : ℝ) :
    Continuous (fun φ : ℝ => unitRadiusEmbed s u φ) :=
  continuous_unitRadiusEmbed.comp
    ((continuous_const (y := s)).prodMk ((continuous_const (y := u)).prodMk continuous_id))

private lemma continuousOn_slice_snd {D : ℝ × Spacetime4 → ℝ}
    (hD : ContinuousOn D (Set.univ ×ˢ SelfSimilarDoubleCone)) (β : ℝ) :
    ContinuousOn (fun y => D (β, y)) SelfSimilarDoubleCone :=
  hD.comp ((continuous_const (y := β)).prodMk continuous_id).continuousOn
    fun _ hy => ⟨Set.mem_univ _, hy⟩

private lemma abs_azimuthalAvg_le_of_le {g : ℝ → ℝ} {B : ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hB : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |g φ| ≤ B) :
    |azimuthalAvg g| ≤ B := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold azimuthalAvg
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := g) hpi
  have h2 := intervalIntegral.integral_mono_on hpi
    (intervalIntegrable_of_continuousOn_Icc hpi hg.abs)
    intervalIntegrable_const hB
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  have habs_int : |∫ φ in (0 : ℝ)..(2 * Real.pi), g φ| ≤ (2 * Real.pi) * B := le_trans h1 h2
  calc (1 / (2 * Real.pi)) * |∫ φ in (0 : ℝ)..(2 * Real.pi), g φ|
      ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * B) :=
          mul_le_mul_of_nonneg_left habs_int (by positivity)
    _ = B := by field_simp

private lemma hasDerivAt_azimuthalAvg_rotY_sq {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone)
    {s u α₀ α B : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hα : α ∈ Metric.ball α₀ 1)
    (hD_cont : ContinuousOn
      (fun p : ℝ × Spacetime4 => so3DerivWithin 1 (fun y => F (rotY p.1 y) ^ 2) p.2)
      (Set.univ ×ˢ SelfSimilarDoubleCone))
    (hB : ∀ β ∈ Set.Icc (α₀ - 1) (α₀ + 1), ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      |so3DerivWithin 1 (fun y => F (rotY β y) ^ 2) (unitRadiusEmbed s u φ)| ≤ B) :
    HasDerivAt (fun β => azimuthalAvg (fun φ => F (rotY β (unitRadiusEmbed s u φ)) ^ 2))
      (azimuthalAvg (fun φ =>
        so3DerivWithin 1 (fun y => F (rotY α y) ^ 2) (unitRadiusEmbed s u φ))) α := by
  unfold azimuthalAvg; dsimp only
  refine HasDerivAt.const_mul (1 / (2 * Real.pi)) ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hα
  let ε := min (α₀ + 1 - α) (α - (α₀ - 1))
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hball : Metric.ball α ε ⊆ Set.Icc (α₀ - 1) (α₀ + 1) := fun β hβ => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hβ
    exact ⟨by linarith [min_le_right (α₀ + 1 - α) (α - (α₀ - 1))],
      by linarith [min_le_left (α₀ + 1 - α) (α - (α₀ - 1))]⟩
  refine hasDerivAt_intervalIntegral_of_cont_bound
    (g := fun β φ => F (rotY β (unitRadiusEmbed s u φ)) ^ 2)
    (g' := fun β φ => so3DerivWithin 1 (fun y => F (rotY β y) ^ 2) (unitRadiusEmbed s u φ))
    (B := B) (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hε_pos ?_ ?_ ?_ ?_
  · intro β
    exact ((hF.continuousOn.comp (rotYCLM β).continuous.continuousOn
      fun _ hy => rotY_mem_cone β hy).comp
      (continuous_unitRadiusEmbed_phi s u).continuousOn
      fun φ _ => unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ).pow 2
  · exact (continuousOn_slice_snd hD_cont α).comp
      (continuous_unitRadiusEmbed_phi s u).continuousOn
      fun φ _ => unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  · intro φ hφ β hβ; exact hB β (hball hβ) φ hφ
  · intro φ _ β _
    exact hasDerivAt_comp_rotY_sq hF β (unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ)

private lemma exists_bound_so3Deriv_rotY_sq {F : Spacetime4 → ℝ}
    {s α₀ : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hD_cont : ContinuousOn
      (fun p : ℝ × Spacetime4 => so3DerivWithin 1 (fun y => F (rotY p.1 y) ^ 2) p.2)
      (Set.univ ×ˢ SelfSimilarDoubleCone)) :
    ∃ B : ℝ, ∀ α ∈ Set.Icc (α₀ - 1) (α₀ + 1), ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        |so3DerivWithin 1 (fun y => F (rotY α y) ^ 2) (unitRadiusEmbed s u φ)| ≤ B := by
  let K := (Set.Icc (α₀ - 1) (α₀ + 1) ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let emb : (ℝ × ℝ) × ℝ → ℝ × Spacetime4 := fun q => (q.1.1, unitRadiusEmbed s q.1.2 q.2)
  have hemb_cont : Continuous emb :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_unitRadiusEmbed.comp
      ((continuous_const (y := s)).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hD_K : ContinuousOn
      ((fun p : ℝ × Spacetime4 => so3DerivWithin 1 (fun y => F (rotY p.1 y) ^ 2) p.2) ∘ emb) K :=
    hD_cont.comp hemb_cont.continuousOn fun q hq =>
      ⟨Set.mem_univ _, unitRadiusEmbed_mem_selfSimilarDoubleCone hs hq.1.2 q.2⟩
  obtain ⟨C_D, hC_D⟩ := hK_comp.exists_bound_of_continuousOn hD_K
  exact ⟨max C_D 0, fun α hα u hu φ hφ =>
    le_trans (by simpa [Real.norm_eq_abs, emb] using hC_D ((α, u), φ) ⟨⟨hα, hu⟩, hφ⟩)
      (le_max_left _ _)⟩

private lemma continuousOn_azimuthalAvg_embed_slice {G : Spacetime4 → ℝ}
    (hG : ContinuousOn G SelfSimilarDoubleCone) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    ContinuousOn (fun u => azimuthalAvg (fun φ => G (unitRadiusEmbed s u φ)))
      (Set.Icc (-1 : ℝ) 1) :=
  (ContOnCube.embed hG).continuousOn_azimuthalAvg.comp
    ((continuous_const (y := s)).prodMk continuous_id).continuousOn fun _ hu => ⟨hs, hu⟩

private lemma hasDerivAt_sphereAvg_rotY_sq {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone)
    {s α₀ : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hD_cont : ContinuousOn
      (fun p : ℝ × Spacetime4 => so3DerivWithin 1 (fun y => F (rotY p.1 y) ^ 2) p.2)
      (Set.univ ×ˢ SelfSimilarDoubleCone)) :
    HasDerivAt (fun α => sphereAvg (fun t u φ => F (rotY α (unitRadiusEmbed t u φ)) ^ 2) s)
      (sphereAvg (fun t u φ =>
        so3DerivWithin 1 (fun y => F (rotY α₀ y) ^ 2) (unitRadiusEmbed t u φ)) s) α₀ := by
  obtain ⟨B, hB_D⟩ := exists_bound_so3Deriv_rotY_sq hs hD_cont (α₀ := α₀)
  unfold sphereAvg; dsimp only
  refine hasDerivAt_intervalIntegral_of_cont_bound
    (g := fun β u => azimuthalAvg (fun φ => F (rotY β (unitRadiusEmbed s u φ)) ^ 2))
    (g' := fun β u => azimuthalAvg (fun φ =>
      so3DerivWithin 1 (fun y => F (rotY β y) ^ 2) (unitRadiusEmbed s u φ)))
    (B := B) (by norm_num : (-1 : ℝ) ≤ 1) zero_lt_one ?_ ?_ ?_ ?_
  · intro β
    exact continuousOn_azimuthalAvg_embed_slice
      ((hF.continuousOn.comp (rotYCLM β).continuous.continuousOn
        fun _ hy => rotY_mem_cone β hy).pow 2) hs
  · exact continuousOn_azimuthalAvg_embed_slice
      (continuousOn_slice_snd hD_cont α₀) hs
  · intro u hu β hβ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hβ
    have hβ_in : β ∈ Set.Icc (α₀ - 1) (α₀ + 1) := ⟨by linarith, by linarith⟩
    refine abs_azimuthalAvg_le_of_le ?_ (fun φ hφ => hB_D β hβ_in u hu φ hφ)
    exact (continuousOn_slice_snd hD_cont β).comp
      (continuous_unitRadiusEmbed_phi s u).continuousOn
      fun φ _ => unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
  · intro u hu β hβ
    exact hasDerivAt_azimuthalAvg_rotY_sq hF hs hu hβ hD_cont
      (fun γ hγ φ hφ => hB_D γ hγ u hu φ hφ)

theorem w1L2Sq_comp_rotY {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone) (θ : ℝ) :
    w1L2Sq (F ∘ rotY θ) = w1L2Sq F := by
  have hD_cont := continuousOn_so3Deriv_rotY_sq hF
  have hsphere_const : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      sphereAvg (fun t u φ => F (rotY θ (unitRadiusEmbed t u φ)) ^ 2) s =
        sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) s := by
    intro s hs
    let Ψ : ℝ → ℝ := fun α =>
      sphereAvg (fun t u φ => F (rotY α (unitRadiusEmbed t u φ)) ^ 2) s
    have hΨ_deriv : ∀ α₀ : ℝ, HasDerivAt Ψ 0 α₀ := by
      intro α₀
      have hsp := hasDerivAt_sphereAvg_rotY_sq hF hs hD_cont (α₀ := α₀)
      have hzero : sphereAvg (fun t u φ =>
          so3DerivWithin 1 (fun y => F (rotY α₀ y) ^ 2) (unitRadiusEmbed t u φ)) s = 0 :=
        sphereAvg_so3DerivWithin_eq_zero 1
          ((hF.comp (rotYCLM α₀).contDiff.contDiffOn fun y hy => rotY_mem_cone α₀ hy).pow 2) s hs
      rw [hzero] at hsp; exact hsp
    have hconst := is_const_of_deriv_eq_zero (fun α => (hΨ_deriv α).differentiableAt)
      (fun α => (hΨ_deriv α).deriv) θ 0
    have hrot0 : ∀ x : Spacetime4, rotY 0 x = x := by
      intro x; ext μ; fin_cases μ <;> simp [rotY]
    simpa [Ψ, hrot0] using hconst
  unfold w1L2Sq
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
  exact hsphere_const s hs

/-! ### 6-Cap Global `W₁` `L²`–`C⁷` Interpolation Theorem -/

private def permPos1 : SignedCoordPerm where
  perm := Equiv.refl (Fin 4)
  perm_zero := rfl
  sgn := fun _ => 1
  sgn_zero := rfl
  sgn_sq := fun _ => by norm_num

private def permNeg1 : SignedCoordPerm where
  perm := Equiv.refl (Fin 4)
  perm_zero := rfl
  sgn := fin4Select 1 (-1) (-1) 1
  sgn_zero := rfl
  sgn_sq := fun μ => by fin_cases μ <;> norm_num [fin4Select]

private def permPos2 : SignedCoordPerm where
  perm := Equiv.swap 1 2
  perm_zero := by decide
  sgn := fin4Select 1 1 (-1) 1
  sgn_zero := rfl
  sgn_sq := fun μ => by fin_cases μ <;> norm_num [fin4Select]

private def permNeg2 : SignedCoordPerm where
  perm := Equiv.swap 1 2
  perm_zero := by decide
  sgn := fin4Select 1 (-1) 1 1
  sgn_zero := rfl
  sgn_sq := fun μ => by fin_cases μ <;> norm_num [fin4Select]

private def permPos3 : SignedCoordPerm where
  perm := Equiv.swap 1 3
  perm_zero := by decide
  sgn := fin4Select 1 1 1 (-1)
  sgn_zero := rfl
  sgn_sq := fun μ => by fin_cases μ <;> norm_num [fin4Select]

private def permNeg3 : SignedCoordPerm where
  perm := Equiv.swap 1 3
  perm_zero := by decide
  sgn := fin4Select 1 (-1) 1 1
  sgn_zero := rfl
  sgn_sq := fun μ => by fin_cases μ <;> norm_num [fin4Select]

private lemma permPos1_apply : permPos1.apply = rotZ 0 := by
  ext x μ; fin_cases μ <;> simp [SignedCoordPerm.apply, permPos1, rotZ, fin4Select]

private lemma permNeg1_apply : permNeg1.apply = rotZ Real.pi := by
  ext x μ; fin_cases μ <;> simp [SignedCoordPerm.apply, permNeg1, rotZ, fin4Select]

private lemma permPos2_apply : permPos2.apply = rotZ (-Real.pi / 2) := by
  ext x μ; fin_cases μ <;>
    simp [SignedCoordPerm.apply, permPos2, rotZ, fin4Select, Equiv.swap_apply_of_ne_of_ne,
      neg_div, Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma permNeg2_apply : permNeg2.apply = rotZ (Real.pi / 2) := by
  ext x μ; fin_cases μ <;>
    simp [SignedCoordPerm.apply, permNeg2, rotZ, fin4Select, Equiv.swap_apply_of_ne_of_ne,
      Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma permPos3_apply : permPos3.apply = rotY (Real.pi / 2) := by
  ext x μ; fin_cases μ <;>
    simp [SignedCoordPerm.apply, permPos3, rotY, fin4Select, Equiv.swap_apply_of_ne_of_ne,
      Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma permNeg3_apply : permNeg3.apply = rotY (-Real.pi / 2) := by
  ext x μ; fin_cases μ <;>
    simp [SignedCoordPerm.apply, permNeg3, rotY, fin4Select, Equiv.swap_apply_of_ne_of_ne,
      neg_div, Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma abs_iteratedPDWithin_via_perm (P : SignedCoordPerm)
    {F : Spacetime4 → ℝ} {M : ℝ}
    (hF : BoundedCkWithinRec 7 F M) (hHom : IsZeroHomogOnCone F)
    (hw1_eq : w1L2Sq (F ∘ P.apply) = w1L2Sq F)
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) (hx1 : 1 / 2 ≤ P.inv.apply x 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (I : List (Fin 4)) (hI : I.length ≤ 2) :
    |iteratedPDWithin I F x| ≤ (6 * 10 ^ 28 : ℝ) *
      ((h ^ 2)⁻¹ * (Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq F) + h ^ 5 * M) := by
  let y := P.inv.apply x
  have hy_slice : y ∈ UnitRadiusDoubleConeSlice := P.inv.mem_unitSlice hx
  have hy_cone : y ∈ SelfSimilarDoubleCone :=
    unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy_slice
  have hP_y : P.apply y = x := P.apply_inv x
  have hJ_len : (I.map P.perm).length ≤ 2 := by simpa using hI
  have hF1 : ContDiffOn ℝ 1 F SelfSimilarDoubleCone :=
    (hF.of_le (by norm_num : 1 ≤ 7)).contDiffOn
  have hF_cI : ContDiffOn ℝ ((I.map P.perm).length : WithTop ℕ∞) F SelfSimilarDoubleCone :=
    (hF.of_le (by omega)).contDiffOn
  have heq_pd := P.abs_iteratedPDWithin_comp (I.map P.perm) hF_cI hy_cone
  have hmap_id : (I.map P.perm).map P.perm.symm = I := by
    rw [List.map_map]; simp [Function.comp_def]
  rw [hmap_id, hP_y] at heq_pd
  rw [← heq_pd, ← hw1_eq]
  exact abs_iteratedPDWithin_x1_cap_le_w1L2Sq (P.boundedCkWithinRec_comp hF)
    (P.isZeroHomogOnCone_comp hF1 hHom) hy_slice hx1 hh0 hh1 (I.map P.perm) hJ_len

/-- **Global 3D `L²(W₁)`–`C⁷(W₁)` Interpolation Theorem**:
For any 0-homogeneous `C⁷` scalar `F` on `SelfSimilarDoubleCone` with `BoundedCkWithinRec 7 F M`,
every multi-index `I` of length `≤ 2`, every point `x ∈ W₁`, and every step `h ∈ (0, 1/2]`:
`|∂^I F(x)| ≤ 6 · 10²⁸ · (h⁻² · (h³)^{-1/2} · √(w1L2Sq F) + h⁵ · M)`. -/
theorem w1_c2_interpolation_of_l2_and_c7 {F : Spacetime4 → ℝ} {M : ℝ}
    (hF : BoundedCkWithinRec 7 F M) (hHom : IsZeroHomogOnCone F)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice)
    (I : List (Fin 4)) (hI : I.length ≤ 2) :
    |iteratedPDWithin I F x| ≤ (6 * 10 ^ 28 : ℝ) *
      ((h ^ 2)⁻¹ * (Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq F) + h ^ 5 * M) := by
  have hF1 : ContDiffOn ℝ 1 F SelfSimilarDoubleCone :=
    (hF.of_le (by norm_num : 1 ≤ 7)).contDiffOn
  have hF0 : ContinuousOn F SelfSimilarDoubleCone := hF1.continuousOn
  have hcap : 1 / 2 ≤ x 1 ∨ 1 / 2 ≤ -x 1 ∨ 1 / 2 ≤ x 2 ∨ 1 / 2 ≤ -x 2 ∨
      1 / 2 ≤ x 3 ∨ 1 / 2 ≤ -x 3 := by
    have hr := hx.1; unfold spatialRadiusSq at hr
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h1p, h1n, h2p, h2n, h3p, h3n⟩
    nlinarith
  rcases hcap with h1p | h1n | h2p | h2n | h3p | h3n
  · exact abs_iteratedPDWithin_x1_cap_le_w1L2Sq hF hHom hx h1p hh0 hh1 I hI
  · exact abs_iteratedPDWithin_via_perm permNeg1 hF hHom
      (by rw [permNeg1_apply]; exact w1L2Sq_comp_rotZ hF0 Real.pi)
      hx (by simpa [SignedCoordPerm.inv, SignedCoordPerm.apply, permNeg1, fin4Select] using h1n)
      hh0 hh1 I hI
  · exact abs_iteratedPDWithin_via_perm permNeg2 hF hHom
      (by rw [permNeg2_apply]; exact w1L2Sq_comp_rotZ hF0 (Real.pi / 2))
      hx (by simpa [SignedCoordPerm.inv, SignedCoordPerm.apply, permNeg2, fin4Select] using h2p)
      hh0 hh1 I hI
  · exact abs_iteratedPDWithin_via_perm permPos2 hF hHom
      (by rw [permPos2_apply]; exact w1L2Sq_comp_rotZ hF0 (-Real.pi / 2))
      hx (by simpa [SignedCoordPerm.inv, SignedCoordPerm.apply, permPos2, fin4Select] using h2n)
      hh0 hh1 I hI
  · exact abs_iteratedPDWithin_via_perm permNeg3 hF hHom
      (by rw [permNeg3_apply]; exact w1L2Sq_comp_rotY hF1 (-Real.pi / 2))
      hx (by simpa [SignedCoordPerm.inv, SignedCoordPerm.apply, permNeg3, fin4Select] using h3p)
      hh0 hh1 I hI
  · exact abs_iteratedPDWithin_via_perm permPos3 hF hHom
      (by rw [permPos3_apply]; exact w1L2Sq_comp_rotY hF1 (Real.pi / 2))
      hx (by simpa [SignedCoordPerm.inv, SignedCoordPerm.apply, permPos3, fin4Select] using h3n)
      hh0 hh1 I hI

end

end TruthMines.SelfSimilarVacuumTwist
