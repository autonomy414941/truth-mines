module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import TruthMines.Core.MeasureTheory.GaugeTheory.ParityStarCoverAndDifferentialDS
public import TruthMines.Core.MeasureTheory.GaugeTheory.CrossoverDoublingAndPerturbedSeamCollapse

/-!
# Common-Box Variational Derivatives, `(SSB)` Scalar-Cancelling Descent, and Collar-Shielded Band Stability

This module establishes four foundational components of the finite-volume crossover and
multi-scale bridge for 4D `SU(2)` lattice Yang–Mills theory:

1. **`(SSB)` Multi-Scale Scalar-Cancelling Doubling Descent & Spectral Ratio Envelope**:
   Formalizes the ball-invariant step `(SSB)` proposition (`S6d`): any volume-balanced
   linear combination of log-partition functions (including the 4D matched-aspect pair
   `(3s, 4s, 4s, 4s)` with weight `+2` vs `(6s, 4s, 4s, 4s)` with weight `-1`, and equal-volume
   two-flux comparisons) cancels the step-dependent extensive free-energy scalar `v` identically
   at every dyadic doubling step, summing `k` steps of dyadic winding errors into a convergent
   geometric envelope `≤ M₀ exp(-c R_w) / (1 - 16 exp(-c R_w))` independent of step count `k`.
   Also proves the global multi-mode spectral lower envelope `(1 + m)² / (1 + m²)` for
   `(1 + ∑ xᵢ)² / (1 + ∑ xᵢ²)` alongside an explicit rational witness refuting naive
   coordinatewise monotonicity when `∑ xᵢ > 1`.

2. **Exact Finite-Volume Log-Partition & One-Shape Doubling-Excess Derivatives on `Lattice4DWilson`**:
   Differentiates `partitionFunction N L` and `doublingLogExcess N L₁ L₂` directly on
   `Lattice4DWilson`, proving `d/dβ log Z(N, L, β) = -𝔼_{μ_β}[S_W(1)]` and, on `SU(2)` (`N = 2`)
   for volume-doubled pairs `|Plaq(L₂)| = 2 |Plaq(L₁)|` (specifically `oneShapeShort L = (L, 2L, 2L, 2L)`
   vs `oneShapeLong L = (2L, 2L, 2L, 2L)`), `A_L'(β) = 48 L⁴ (ū_short(L, β) - ū_long(L, β))`.

3. **Common-Box Markov-Shielded Variational Identity, Dual Nested-Box Monotonicity, Lateral
   `32 L⁶` Popoviciu Repair, and Neutral-to-Electric-Flux `61 / 1000` Bound**:
   Proves the common-interior Radon–Nikodym variational identity
   `𝔼_{P'}[E₀] - 𝔼_P[E₀] = 𝔼_P[(f_B - 𝔼_P[E₀]) r_B]`, the dual outward `L²` monotonicity of
   nested Markov-shielded boxes (`Var(f_{B₂}) ≤ Var(f_{B₁})` via shrinking exterior σ-algebras
   and `𝔼[r_{B₁}²] ≤ 𝔼[r_{B₂}²] ≤ 𝔼[(R - 1)²]` via growing interior σ-algebras), the `L²`
   midpoint-projection proof of `𝔼[(h_x - g_x)²] ≤ δ_lat² / 4`, the spectral triple-moment bound
   `Z_L Z_{3L} / Z_{2L}² ≤ exp(A_L)`, the neutral-to-electric-flux bound `4 F_L < 61 / 1000` for
   `0 ≤ A_L ≤ 3 / 200` (with two-state `(197/200, 3/200)` sharpness), and the `(ℤ/60ℤ)³`
   `cos(3π/5)` first-row grid counterexample.

4. **Collar-Shielded Kantorovich–Bhattacharyya Bound, Sine-Hellinger Triangle Inequality &
   `RT-49` Extensive-Variance Resolution**:
   Proves the Kantorovich square-root chord bound `BC(q₀, q) ≥ 2 (c₋ c₊)^{1/4} / (√c₋ + √c₊)`
   and `H(q₀, q) ≤ (√c₊ - √c₋) / (√c₊ + √c₋)` for any conditional interior free-energy ratio
   `c₋ ≤ u(B) ≤ c₊`, combines it with the unconditional Hilbert-space sine-Hellinger triangle
   inequality `H(P₁, P₃) ≤ H(P₁, P₂) + H(P₂, P₃)` and `posterior_band_sqrt_stability`, and
   eliminates the extensive `O(|Λ_int| ε²)` Monte Carlo Jensen loss of unshielded posterior
   sampling (`RT-49`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set Real
open scoped BigOperators ENNReal InnerProductSpace

/-! ## Section 1: `(SSB)` Scalar-Cancelling Doubling Descent & Spectral Ratio Envelope -/

/-- The lattice volume `∏ μ, (s μ : ℝ)` of a `d`-dimensional torus shape `s : Fin d → ℕ`. -/
def torusVolumeReal {d : ℕ} (s : Fin d → ℕ) : ℝ :=
  ∏ μ : Fin d, (s μ : ℝ)

theorem torusVolumeReal_nonneg {d : ℕ} (s : Fin d → ℕ) :
    0 ≤ torusVolumeReal s := by
  unfold torusVolumeReal
  exact Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)

/-- Doubling every side of a `d`-dimensional torus scales its volume by `2^d`. -/
theorem torusVolumeReal_double {d : ℕ} (s : Fin d → ℕ) :
    torusVolumeReal (fun μ => 2 * s μ) = (2 : ℝ) ^ d * torusVolumeReal s := by
  unfold torusVolumeReal
  calc
    (∏ μ : Fin d, ((2 * s μ : ℕ) : ℝ))
      = ∏ μ : Fin d, ((2 : ℝ) * (s μ : ℝ)) := by
          refine Finset.prod_congr rfl (fun μ _ => ?_)
          push_cast
          ring
    _ = (∏ _μ : Fin d, (2 : ℝ)) * (∏ μ : Fin d, (s μ : ℝ)) := Finset.prod_mul_distrib
    _ = (2 : ℝ) ^ d * (∏ μ : Fin d, (s μ : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A weighted finite family of `d`-dimensional torus shapes is volume-balanced if
`∑ a ∈ idx, w a * torusVolumeReal (shape a) = 0`. -/
def IsVolumeBalanced {ι : Type*} {d : ℕ} (idx : Finset ι) (w : ι → ℝ)
    (shape : ι → Fin d → ℕ) : Prop :=
  ∑ a ∈ idx, w a * torusVolumeReal (shape a) = 0

/-- Volume balance is preserved under dyadic rescaling of all torus shapes. -/
theorem IsVolumeBalanced.double {ι : Type*} {d : ℕ} {idx : Finset ι} {w : ι → ℝ}
    {shape : ι → Fin d → ℕ} (hbal : IsVolumeBalanced idx w shape) :
    IsVolumeBalanced idx w (fun a μ => 2 * shape a μ) := by
  unfold IsVolumeBalanced at hbal ⊢
  calc
    (∑ a ∈ idx, w a * torusVolumeReal (fun μ => 2 * shape a μ))
      = ∑ a ∈ idx, (2 : ℝ) ^ d * (w a * torusVolumeReal (shape a)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [torusVolumeReal_double]
          ring
    _ = (2 : ℝ) ^ d * (∑ a ∈ idx, w a * torusVolumeReal (shape a)) := by
          rw [← Finset.mul_sum]
    _ = 0 := by rw [hbal, mul_zero]

/-- Matched-aspect 4D short shape `(3s, 4s, 4s, 4s)`. -/
def matchedShort4D (s : ℕ) : Fin 4 → ℕ := ![3 * s, 4 * s, 4 * s, 4 * s]

/-- Matched-aspect 4D long shape `(6s, 4s, 4s, 4s)`. -/
def matchedLong4D (s : ℕ) : Fin 4 → ℕ := ![6 * s, 4 * s, 4 * s, 4 * s]

theorem torusVolumeReal_matchedShort4D (s : ℕ) :
    torusVolumeReal (matchedShort4D s) = 192 * (s : ℝ) ^ 4 := by
  unfold torusVolumeReal matchedShort4D
  rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

theorem torusVolumeReal_matchedLong4D (s : ℕ) :
    torusVolumeReal (matchedLong4D s) = 384 * (s : ℝ) ^ 4 := by
  unfold torusVolumeReal matchedLong4D
  rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

/-- The 4D matched-aspect log-partition functional `2 log Z(3s,4s,4s,4s) - log Z(6s,4s,4s,4s)`
is volume-balanced (`2 * 192 s⁴ - 1 * 384 s⁴ = 0`) for every scale `s : ℕ`. -/
theorem matchedAspect4D_isVolumeBalanced (s : ℕ) :
    IsVolumeBalanced (Finset.univ : Finset (Fin 2))
      ![(2 : ℝ), (-1 : ℝ)] ![matchedShort4D s, matchedLong4D s] := by
  unfold IsVolumeBalanced
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [torusVolumeReal_matchedShort4D, torusVolumeReal_matchedLong4D]
  ring

/-- Any equal-shape two-sector comparison (such as twisted vs untwisted flux on the same torus `s`)
with weights `(+1, -1)` is volume-balanced. -/
theorem twoSectorEqualShape_isVolumeBalanced {d : ℕ} (s : Fin d → ℕ) :
    IsVolumeBalanced (Finset.univ : Finset (Fin 2))
      ![(1 : ℝ), (-1 : ℝ)] ![s, s] := by
  unfold IsVolumeBalanced
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Exact single-step `(SSB)` common-scalar cancellation:
if `logZ_fine a = v * torusVolumeReal (coarseShape a) + θ a + logZ_coarse a` for all `a ∈ idx`
with the same scalar `v` across shapes, and `(idx, w, coarseShape)` is volume-balanced, then `v`
cancels identically from `∑ a ∈ idx, w a * logZ_fine a`. -/
theorem ssb_oneStep_scalar_cancellation {ι : Type*} {d : ℕ}
    (idx : Finset ι) (w : ι → ℝ) (coarseShape : ι → Fin d → ℕ)
    (hbal : IsVolumeBalanced idx w coarseShape)
    (logZ_fine logZ_coarse θ : ι → ℝ) (v : ℝ)
    (hstep : ∀ a ∈ idx,
      logZ_fine a = v * torusVolumeReal (coarseShape a) + θ a + logZ_coarse a) :
    (∑ a ∈ idx, w a * logZ_fine a) =
      (∑ a ∈ idx, w a * logZ_coarse a) + (∑ a ∈ idx, w a * θ a) := by
  calc
    (∑ a ∈ idx, w a * logZ_fine a)
      = ∑ a ∈ idx, w a * (v * torusVolumeReal (coarseShape a) + θ a + logZ_coarse a) := by
          refine Finset.sum_congr rfl (fun a ha => ?_)
          rw [hstep a ha]
    _ = v * (∑ a ∈ idx, w a * torusVolumeReal (coarseShape a)) +
        (∑ a ∈ idx, w a * logZ_coarse a) + (∑ a ∈ idx, w a * θ a) := by
          simp only [mul_add, Finset.sum_add_distrib]
          have hv : (∑ a ∈ idx, w a * (v * torusVolumeReal (coarseShape a))) =
              v * (∑ a ∈ idx, w a * torusVolumeReal (coarseShape a)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => by ring)
          rw [hv]
          ring
    _ = (∑ a ∈ idx, w a * logZ_coarse a) + (∑ a ∈ idx, w a * θ a) := by
          rw [hbal, mul_zero, zero_add]

/-- Elementary exponential growth lower bound `i + 1 ≤ 2^i` for all `i : ℕ`, used to dominate
dyadic winding tails `16^i exp(-c 2^i R_w)` by a pure geometric series. -/
theorem nat_add_one_le_two_pow (i : ℕ) : i + 1 ≤ 2 ^ i := by
  induction i with
  | zero => simp
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega

/-- Convergent geometric envelope for the `k`-step `(SSB)` dyadic 4D winding error sum:
for `0 ≤ M₀`, `0 ≤ c`, `0 ≤ R_w`, and `16 * exp (-c * R_w) < 1`,
`∑ i ∈ range k, M₀ * 16^i * exp (-c * 2^i * R_w) ≤ M₀ * exp (-c * R_w) / (1 - 16 * exp (-c * R_w))`
uniformly for all step counts `k : ℕ`. -/
theorem ssb_dyadic_winding_sum_le {M₀ c R_w : ℝ} (hM : 0 ≤ M₀) (hc : 0 ≤ c) (hR : 0 ≤ R_w)
    (hconv : 16 * Real.exp (-c * R_w) < 1) (k : ℕ) :
    (∑ i ∈ Finset.range k, M₀ * (16 : ℝ) ^ i * Real.exp (-c * ((2 : ℝ) ^ i * R_w))) ≤
      M₀ * Real.exp (-c * R_w) / (1 - 16 * Real.exp (-c * R_w)) := by
  set q : ℝ := 16 * Real.exp (-c * R_w)
  have hq_nonneg : 0 ≤ q := by positivity
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hconv
  have hterm : ∀ i : ℕ,
      M₀ * (16 : ℝ) ^ i * Real.exp (-c * ((2 : ℝ) ^ i * R_w)) ≤
        (M₀ * Real.exp (-c * R_w)) * q ^ i := by
    intro i
    have hpow_nat : ((i + 1 : ℕ) : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := by
      exact_mod_cast nat_add_one_le_two_pow i
    have hpow : (i : ℝ) + 1 ≤ (2 : ℝ) ^ i := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hpow_nat
    have hexp_arg : -c * ((2 : ℝ) ^ i * R_w) ≤ -c * (((i : ℝ) + 1) * R_w) := by
      have hmul : c * (((i : ℝ) + 1) * R_w) ≤ c * ((2 : ℝ) ^ i * R_w) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hR) hc
      linarith
    have hexp_le : Real.exp (-c * ((2 : ℝ) ^ i * R_w)) ≤
        Real.exp (-c * R_w) * (Real.exp (-c * R_w)) ^ i := by
      calc
        Real.exp (-c * ((2 : ℝ) ^ i * R_w))
          ≤ Real.exp (-c * (((i : ℝ) + 1) * R_w)) := Real.exp_le_exp.mpr hexp_arg
        _ = Real.exp ((-c * R_w) + (i : ℝ) * (-c * R_w)) := by
              congr 1; ring
        _ = Real.exp (-c * R_w) * Real.exp ((i : ℝ) * (-c * R_w)) := Real.exp_add _ _
        _ = Real.exp (-c * R_w) * (Real.exp (-c * R_w)) ^ i := by
              rw [← Real.exp_nat_mul]
    calc
      M₀ * (16 : ℝ) ^ i * Real.exp (-c * ((2 : ℝ) ^ i * R_w))
        ≤ M₀ * (16 : ℝ) ^ i * (Real.exp (-c * R_w) * (Real.exp (-c * R_w)) ^ i) := by
            exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (M₀ * Real.exp (-c * R_w)) * (16 * Real.exp (-c * R_w)) ^ i := by
            rw [mul_pow]; ring
      _ = (M₀ * Real.exp (-c * R_w)) * q ^ i := rfl
  calc
    (∑ i ∈ Finset.range k, M₀ * (16 : ℝ) ^ i * Real.exp (-c * ((2 : ℝ) ^ i * R_w)))
      ≤ ∑ i ∈ Finset.range k, (M₀ * Real.exp (-c * R_w)) * q ^ i :=
          Finset.sum_le_sum (fun i _ => hterm i)
    _ = (M₀ * Real.exp (-c * R_w)) * (∑ i ∈ Finset.range k, q ^ i) := by
          rw [← Finset.mul_sum]
    _ ≤ (M₀ * Real.exp (-c * R_w)) * (1 / (1 - q)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [le_div_iff₀ h1q_pos]
          have hgeom : (∑ i ∈ Finset.range k, q ^ i) * (1 - q) = 1 - q ^ k := by
            have h1 := geom_sum_mul q k
            linarith
          have hqk : 0 ≤ q ^ k := pow_nonneg hq_nonneg k
          linarith
    _ = M₀ * Real.exp (-c * R_w) / (1 - q) := by ring

/-- Multi-step `(SSB)` 4D matched-aspect descent theorem (Blueprint `S6d`):
Suppose at levels `i = 0, ..., k` (`s_i = 2^i * R_w`), the level-`i` log-partition functions
`logZ_short i` (on `(3 s_i, 4 s_i, 4 s_i, 4 s_i)`) and `logZ_long i` (on `(6 s_i, 4 s_i, 4 s_i, 4 s_i)`)
satisfy the `(SSB)` step relation from level `i + 1` down to level `i` with step-dependent scalar
`v i` (identical on short and long tori at step `i`, arbitrary across `i`) and winding errors
`|θ_short i| ≤ C * (192 * s_i^4) * exp (-c * (3 * s_i))` and
`|θ_long i| ≤ C * (384 * s_i^4) * exp (-c * (3 * s_i))`.
Then every scalar `v i` cancels identically across all `k` doublings, and for `16 * exp (-3 * c * R_w) < 1`:
`2 * logZ_short k - logZ_long k ≤ (2 * logZ_short 0 - logZ_long 0) +
  (768 * C * R_w^4 * exp (-3 * c * R_w)) / (1 - 16 * exp (-3 * c * R_w))`. -/
theorem ssb_kStep_matchedAspect_descent
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (R_w k : ℕ)
    (hconv : 16 * Real.exp (-(3 * c) * (R_w : ℝ)) < 1)
    (logZ_short logZ_long : ℕ → ℝ) (v θ_short θ_long : ℕ → ℝ)
    (hstep_short : ∀ i < k,
      logZ_short (i + 1) =
        v i * torusVolumeReal (matchedShort4D (2 ^ i * R_w)) + θ_short i + logZ_short i)
    (hstep_long : ∀ i < k,
      logZ_long (i + 1) =
        v i * torusVolumeReal (matchedLong4D (2 ^ i * R_w)) + θ_long i + logZ_long i)
    (herr_short : ∀ i < k,
      |θ_short i| ≤ C * torusVolumeReal (matchedShort4D (2 ^ i * R_w)) *
        Real.exp (-c * (3 * ((2 ^ i * R_w : ℕ) : ℝ))))
    (herr_long : ∀ i < k,
      |θ_long i| ≤ C * torusVolumeReal (matchedLong4D (2 ^ i * R_w)) *
        Real.exp (-c * (3 * ((2 ^ i * R_w : ℕ) : ℝ)))) :
    2 * logZ_short k - logZ_long k ≤
      (2 * logZ_short 0 - logZ_long 0) +
        (768 * C * (R_w : ℝ) ^ 4) * Real.exp (-(3 * c) * (R_w : ℝ)) /
          (1 - 16 * Real.exp (-(3 * c) * (R_w : ℝ))) := by
  have htelesc : ∀ m ≤ k,
      2 * logZ_short m - logZ_long m =
        (2 * logZ_short 0 - logZ_long 0) +
          ∑ i ∈ Finset.range m, (2 * θ_short i - θ_long i) := by
    intro m hm
    induction m with
    | zero => simp
    | succ n ih =>
      have hn : n < k := Nat.lt_of_succ_le hm
      have hbal := matchedAspect4D_isVolumeBalanced (2 ^ n * R_w)
      unfold IsVolumeBalanced at hbal
      rw [Fin.sum_univ_two] at hbal
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hbal
      rw [Finset.sum_range_succ, ← add_assoc, ← ih (Nat.le_of_succ_le hm)]
      rw [hstep_short n hn, hstep_long n hn]
      have hv_zero : 2 * (v n * torusVolumeReal (matchedShort4D (2 ^ n * R_w))) -
          v n * torusVolumeReal (matchedLong4D (2 ^ n * R_w)) = 0 := by
        have hlin : 2 * (v n * torusVolumeReal (matchedShort4D (2 ^ n * R_w))) -
            v n * torusVolumeReal (matchedLong4D (2 ^ n * R_w)) =
          v n * (2 * torusVolumeReal (matchedShort4D (2 ^ n * R_w)) +
            (-1) * torusVolumeReal (matchedLong4D (2 ^ n * R_w))) := by ring
        rw [hlin, hbal, mul_zero]
      linarith
  rw [htelesc k le_rfl]
  have hsum_err : (∑ i ∈ Finset.range k, (2 * θ_short i - θ_long i)) ≤
      ∑ i ∈ Finset.range k,
        (768 * C * (R_w : ℝ) ^ 4) * (16 : ℝ) ^ i *
          Real.exp (-(3 * c) * ((2 : ℝ) ^ i * (R_w : ℝ))) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hik : i < k := Finset.mem_range.mp hi
    have hs := herr_short i hik
    have hl := herr_long i hik
    have habs : 2 * θ_short i - θ_long i ≤ 2 * |θ_short i| + |θ_long i| := by
      have h1 : θ_short i ≤ |θ_short i| := le_abs_self _
      have h2 : -θ_long i ≤ |θ_long i| := neg_le_abs _
      linarith
    have hvol_s : torusVolumeReal (matchedShort4D (2 ^ i * R_w)) =
        192 * (16 : ℝ) ^ i * (R_w : ℝ) ^ 4 := by
      rw [torusVolumeReal_matchedShort4D]
      push_cast
      have hp : ((2 : ℝ) ^ i) ^ 4 = (16 : ℝ) ^ i := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc
        192 * ((2 : ℝ) ^ i * (R_w : ℝ)) ^ 4
          = 192 * (((2 : ℝ) ^ i) ^ 4 * (R_w : ℝ) ^ 4) := by ring
        _ = 192 * (16 : ℝ) ^ i * (R_w : ℝ) ^ 4 := by rw [hp]; ring
    have hvol_l : torusVolumeReal (matchedLong4D (2 ^ i * R_w)) =
        384 * (16 : ℝ) ^ i * (R_w : ℝ) ^ 4 := by
      rw [torusVolumeReal_matchedLong4D]
      push_cast
      have hp : ((2 : ℝ) ^ i) ^ 4 = (16 : ℝ) ^ i := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc
        384 * ((2 : ℝ) ^ i * (R_w : ℝ)) ^ 4
          = 384 * (((2 : ℝ) ^ i) ^ 4 * (R_w : ℝ) ^ 4) := by ring
        _ = 384 * (16 : ℝ) ^ i * (R_w : ℝ) ^ 4 := by rw [hp]; ring
    have hexp_eq : Real.exp (-c * (3 * ((2 ^ i * R_w : ℕ) : ℝ))) =
        Real.exp (-(3 * c) * ((2 : ℝ) ^ i * (R_w : ℝ))) := by
      congr 1
      push_cast
      ring
    rw [hvol_s, hexp_eq] at hs
    rw [hvol_l, hexp_eq] at hl
    linarith
  have hgeom := ssb_dyadic_winding_sum_le
    (M₀ := 768 * C * (R_w : ℝ) ^ 4) (c := 3 * c) (R_w := (R_w : ℝ))
    (by positivity) (by positivity) (Nat.cast_nonneg R_w) hconv k
  linarith

/-- Global multi-mode spectral lower envelope for `Z(s)² / Z(2s)`:
for any finite family of normalized excited transfer weights `x : ι → ℝ` with `0 ≤ x i ≤ 1` on `s`,
if at least one excited mode `i₀ ∈ s` satisfies `m ≤ x i₀` (`0 ≤ m ≤ 1`), then regardless of how
many additional modes are present in `s`,
`(1 + m)² / (1 + m²) ≤ (1 + ∑ i ∈ s, x i)² / (1 + ∑ i ∈ s, (x i)²)`. -/
theorem spectral_doubling_ratio_ge_of_mode_lb {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {x : ι → ℝ} {i₀ : ι} {m : ℝ}
    (hi₀ : i₀ ∈ s) (hm0 : 0 ≤ m) (_hm1 : m ≤ 1)
    (hxi₀ : m ≤ x i₀) (hx_bounds : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    (1 + m) ^ 2 / (1 + m ^ 2) ≤
      (1 + ∑ i ∈ s, x i) ^ 2 / (1 + ∑ i ∈ s, (x i) ^ 2) := by
  set t := s.erase i₀
  set Y := ∑ i ∈ t, x i
  set Y2 := ∑ i ∈ t, (x i) ^ 2
  have hx0_le1 : x i₀ ≤ 1 := (hx_bounds i₀ hi₀).2
  have hx0_nonneg : 0 ≤ x i₀ := (hx_bounds i₀ hi₀).1
  have hY_nonneg : 0 ≤ Y := Finset.sum_nonneg (fun i hi => (hx_bounds i (Finset.mem_of_mem_erase hi)).1)
  have hY2_nonneg : 0 ≤ Y2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hY2_le_Y : Y2 ≤ Y := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    obtain ⟨h0, h1⟩ := hx_bounds i (Finset.mem_of_mem_erase hi)
    nlinarith
  have hsum1 : (∑ i ∈ s, x i) = x i₀ + Y := by
    rw [← Finset.add_sum_erase s x hi₀]
  have hsum2 : (∑ i ∈ s, (x i) ^ 2) = (x i₀) ^ 2 + Y2 := by
    rw [← Finset.add_sum_erase s (fun i => (x i) ^ 2) hi₀]
  rw [hsum1, hsum2]
  have hden_m : 0 < 1 + m ^ 2 := by positivity
  have hden_r : 0 < 1 + ((x i₀) ^ 2 + Y2) := by positivity
  rw [div_le_div_iff₀ hden_m hden_r]
  -- Step 1: `(1 + m)² * (1 + x₀² + Y₂) ≤ (1 + m)² * (1 + x₀² + Y)` since `Y₂ ≤ Y`.
  -- Step 2: `(1 + m)² * (1 + x₀² + Y) ≤ (1 + x₀ + Y)² * (1 + m²)`.
  have hdiff : (1 + (x i₀ + Y)) ^ 2 * (1 + m ^ 2) - (1 + m) ^ 2 * (1 + ((x i₀) ^ 2 + Y)) =
      2 * (x i₀ - m) * (1 - m * x i₀) +
        Y * ((1 - m) ^ 2 + 2 * x i₀ * (1 + m ^ 2) + Y * (1 + m ^ 2)) := by
    ring
  have hterm1 : 0 ≤ 2 * (x i₀ - m) * (1 - m * x i₀) := by
    have hmx : m * x i₀ ≤ 1 := by nlinarith
    nlinarith
  have hterm2 : 0 ≤ Y * ((1 - m) ^ 2 + 2 * x i₀ * (1 + m ^ 2) + Y * (1 + m ^ 2)) := by
    refine mul_nonneg hY_nonneg ?_
    positivity
  have hY2_step : (1 + m) ^ 2 * (1 + ((x i₀) ^ 2 + Y2)) ≤
      (1 + m) ^ 2 * (1 + ((x i₀) ^ 2 + Y)) := by
    nlinarith
  linarith

/-- Rational counterexample showing `(1 + ∑ xᵢ)² / (1 + ∑ xᵢ²)` is **not** coordinatewise
monotone increasing in individual modes `xᵢ ∈ [0, 1]` when `∑ xᵢ > 1`:
decreasing `x₀` from `1` to `9/10` (with `x₁ = x₂ = 1/2`) strictly increases the ratio from
`18/5 = 3.6` to `841/231 ≈ 3.64069`. -/
theorem spectral_doubling_ratio_nonmonotone_witness :
    let x_hi : Fin 3 → ℝ := ![(1 : ℝ), 1 / 2, 1 / 2]
    let x_lo : Fin 3 → ℝ := ![(9 : ℝ) / 10, 1 / 2, 1 / 2]
    (∀ i, 0 ≤ x_lo i ∧ x_lo i ≤ x_hi i ∧ x_hi i ≤ 1) ∧
      (1 + ∑ i : Fin 3, x_hi i) ^ 2 / (1 + ∑ i : Fin 3, (x_hi i) ^ 2) <
        (1 + ∑ i : Fin 3, x_lo i) ^ 2 / (1 + ∑ i : Fin 3, (x_lo i) ^ 2) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> norm_num
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

/-! ## Section 2: Exact Finite-Volume Log-Partition & Doubling-Excess Derivatives on `Lattice4DWilson` -/

/-- Exact `β`-derivative of `partitionFunction N L`:
`d/dβ Z_{N,L}(β) = -(∫ U, wilsonAction 1 U ∂(wilsonMeasure N L β)) * Z_{N,L}(β)`. -/
theorem hasDerivAt_partitionFunction (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) :
    HasDerivAt (partitionFunction N L)
      (-(∫ U, wilsonAction 1 U ∂(wilsonMeasure N L β)) * partitionFunction N L β) β := by
  let G : ℝ → GaugeConfig N L → ℝ := fun b U => boltzmannWeight b U
  let G' : ℝ → GaugeConfig N L → ℝ := fun b U => (-wilsonAction 1 U) * boltzmannWeight b U
  have hG_joint : Continuous (Function.uncurry G) := by
    dsimp only [Function.uncurry, G, boltzmannWeight]
    have hact : Continuous (fun p : ℝ × GaugeConfig N L => wilsonAction p.1 p.2) := by
      have heq : (fun p : ℝ × GaugeConfig N L => wilsonAction p.1 p.2) =
          fun p => p.1 * wilsonAction 1 p.2 := by
        funext ⟨b, U⟩
        unfold wilsonAction
        simp only [one_mul]
      rw [heq]
      exact continuous_fst.mul ((continuous_wilsonAction 1).comp continuous_snd)
    exact Real.continuous_exp.comp hact.neg
  have hG'_joint : Continuous (Function.uncurry G') :=
    ((continuous_wilsonAction 1).neg.comp continuous_snd).mul hG_joint
  have hK : IsCompact (Metric.closedBall β 1 ×ˢ (univ : Set (GaugeConfig N L))) :=
    (ProperSpace.isCompact_closedBall β 1).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG'_joint.continuousOn
  have hG_c (b : ℝ) : Continuous (G b) :=
    hG_joint.comp (continuous_const.prodMk continuous_id)
  have hDG (U : GaugeConfig N L) (b : ℝ) : HasDerivAt (fun t => G t U) (G' b U) b := by
    dsimp only [G, G', boltzmannWeight]
    have hact_mul : ∀ t : ℝ, wilsonAction t U = t * wilsonAction 1 U := by
      intro t; unfold wilsonAction; simp only [one_mul]
    have hfun : (fun t : ℝ => Real.exp (-wilsonAction t U)) =
        fun t => Real.exp (-(t * wilsonAction 1 U)) := by
      funext t; rw [hact_mul t]
    rw [hfun]
    have hd0 : HasDerivAt (fun t : ℝ => t * wilsonAction 1 U) (wilsonAction 1 U) b := by
      simpa only [one_mul] using (hasDerivAt_id' b).mul_const (wilsonAction 1 U)
    have hd1 : HasDerivAt (fun t : ℝ => -(t * wilsonAction 1 U)) (-wilsonAction 1 U) b :=
      hd0.neg
    have hexp := hd1.exp
    have heq : Real.exp (-(b * wilsonAction 1 U)) * (-wilsonAction 1 U) =
        (-wilsonAction 1 U) * Real.exp (-wilsonAction b U) := by
      rw [← hact_mul b]; ring
    simpa only [heq] using hexp
  have hint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := configHaar N L) (F := G) (F' := G') (s := Metric.ball β 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds β zero_lt_one)
    (Eventually.of_forall fun b => (hG_c b).aestronglyMeasurable)
    ((hG_c β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hG'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun U b hb => hC (b, U) ⟨Metric.ball_subset_closedBall hb, mem_univ U⟩)
    (integrable_const C)
    (Eventually.of_forall fun U b _ => hDG U b)).2
  change HasDerivAt (partitionFunction N L)
    (∫ U : GaugeConfig N L, (-wilsonAction 1 U) * boltzmannWeight β U ∂(configHaar N L)) β at hint
  convert hint using 1
  have hZ_ne : partitionFunction N L β ≠ 0 := (partitionFunction_pos N L β).ne'
  rw [integral_wilsonMeasure, wilsonExpectation]
  have hneg : (∫ U : GaugeConfig N L, (-wilsonAction 1 U) * boltzmannWeight β U ∂(configHaar N L)) =
      -(∫ U : GaugeConfig N L, wilsonAction 1 U * boltzmannWeight β U ∂(configHaar N L)) := by
    have hp : (fun U : GaugeConfig N L => (-wilsonAction 1 U) * boltzmannWeight β U) =
        fun U => -(wilsonAction 1 U * boltzmannWeight β U) := by funext U; ring
    rw [hp, integral_neg]
  rw [hneg]
  field_simp [hZ_ne]

/-- Exact `β`-derivative of the finite-volume log-partition function on `Lattice4DWilson`:
`d/dβ log Z_{N,L}(β) = -∫ U, wilsonAction 1 U ∂(wilsonMeasure N L β)`. -/
theorem hasDerivAt_log_partitionFunction (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) :
    HasDerivAt (fun b : ℝ => Real.log (partitionFunction N L b))
      (-(∫ U, wilsonAction 1 U ∂(wilsonMeasure N L β))) β := by
  have hZ_ne : partitionFunction N L β ≠ 0 := (partitionFunction_pos N L β).ne'
  have hd := (hasDerivAt_partitionFunction N (L := L) β).log hZ_ne
  convert hd using 1
  field_simp [hZ_ne]

/-- The finite-volume doubling log-partition excess
`A_{L₁, L₂}(β) := log Z_{N, L₁}(β) - (1/2) log Z_{N, L₂}(β)`. -/
noncomputable def doublingLogExcess (N : ℕ) (L₁ L₂ : Fin 4 → ℕ)
    [∀ μ, NeZero (L₁ μ)] [∀ μ, NeZero (L₂ μ)] (β : ℝ) : ℝ :=
  Real.log (partitionFunction N L₁ β) - (1 / 2 : ℝ) * Real.log (partitionFunction N L₂ β)

/-- Exact `β`-derivative of `doublingLogExcess N L₁ L₂`:
`A'_{L₁, L₂}(β) = (1/2) 𝔼_{μ_{L₂}}[S_W(1)] - 𝔼_{μ_{L₁}}[S_W(1)]`. -/
theorem hasDerivAt_doublingLogExcess (N : ℕ) (L₁ L₂ : Fin 4 → ℕ)
    [∀ μ, NeZero (L₁ μ)] [∀ μ, NeZero (L₂ μ)] (β : ℝ) :
    HasDerivAt (doublingLogExcess N L₁ L₂)
      ((1 / 2 : ℝ) * (∫ U, wilsonAction 1 U ∂(wilsonMeasure N L₂ β)) -
        (∫ U, wilsonAction 1 U ∂(wilsonMeasure N L₁ β))) β := by
  unfold doublingLogExcess
  have h1 := hasDerivAt_log_partitionFunction N (L := L₁) β
  have h2 := (hasDerivAt_log_partitionFunction N (L := L₂) β).const_mul (1 / 2 : ℝ)
  convert h1.sub h2 using 1
  ring

/-- Mean normalized `SU(2)` plaquette trace
`ū(L, β) := |Plaq(L)|⁻¹ * ∫ totalPlaquetteTrace ∂(wilsonMeasure 2 L β)`. -/
noncomputable def su2MeanPlaquette (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  ((Fintype.card (Plaquette4D L) : ℝ)⁻¹) *
    (∫ U, totalPlaquetteTrace U ∂(wilsonMeasure 2 L β))

/-- For any volume-doubled 4D `SU(2)` torus pair (`|Plaq(L₂)| = 2 * |Plaq(L₁)|`), the constant
plaquette-count terms in `wilsonAction 1` cancel identically and
`A'_{L₁, L₂}(β) = ∫ totalPlaquetteTrace ∂μ_{L₁} - (1/2) ∫ totalPlaquetteTrace ∂μ_{L₂}
                = |Plaq(L₁)| * (ū(L₁, β) - ū(L₂, β))`. -/
theorem su2_hasDerivAt_doublingLogExcess_of_card_eq_two_mul
    (L₁ L₂ : Fin 4 → ℕ) [∀ μ, NeZero (L₁ μ)] [∀ μ, NeZero (L₂ μ)]
    (hcard : Fintype.card (Plaquette4D L₂) = 2 * Fintype.card (Plaquette4D L₁)) (β : ℝ) :
    HasDerivAt (doublingLogExcess 2 L₁ L₂)
      ((Fintype.card (Plaquette4D L₁) : ℝ) *
        (su2MeanPlaquette L₁ β - su2MeanPlaquette L₂ β)) β := by
  have hd := hasDerivAt_doublingLogExcess 2 L₁ L₂ β
  convert hd using 1
  have hact_eq : ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      (∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β)) =
        (Fintype.card (Plaquette4D L) : ℝ) -
          (∫ U, totalPlaquetteTrace U ∂(wilsonMeasure 2 L β)) := by
    intro L hL
    have hpt : (fun U : GaugeConfig 2 L => wilsonAction 1 U) =
        fun U => (Fintype.card (Plaquette4D L) : ℝ) - totalPlaquetteTrace U :=
      funext wilsonAction_one_eq_card_sub_totalPlaquetteTrace
    have hint_tr : Integrable (totalPlaquetteTrace (L := L)) (wilsonMeasure 2 L β) :=
      continuous_totalPlaquetteTrace.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hpt, integral_sub (integrable_const _) hint_tr]
    simp [Measure.real, measure_univ]
  rw [hact_eq L₁, hact_eq L₂]
  have hcard_pos_nat : ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)], 0 < Fintype.card (Plaquette4D L) := by
    intro L hL
    rw [card_plaquette4D_eq_six_mul_site4D]
    have hsite_pos : 0 < Fintype.card (Site4D L) := by
      unfold Site4D
      rw [Fintype.card_pi]
      exact Finset.prod_pos (fun μ _ => by rw [ZMod.card]; exact Nat.pos_of_ne_zero (NeZero.ne (L μ)))
    omega
  have hcard_pos₁ : (Fintype.card (Plaquette4D L₁) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (hcard_pos_nat L₁))
  have hcard_real : (Fintype.card (Plaquette4D L₂) : ℝ) =
      2 * (Fintype.card (Plaquette4D L₁) : ℝ) := by exact_mod_cast hcard
  unfold su2MeanPlaquette
  rw [hcard_real]
  field_simp [hcard_pos₁]
  ring

/-- The one-shape short torus `(L, 2L, 2L, 2L)` of `one-shape-exit.md`. -/
def oneShapeShort (L : ℕ) : Fin 4 → ℕ := ![L, 2 * L, 2 * L, 2 * L]

/-- The one-shape doubled torus `(2L, 2L, 2L, 2L)` of `one-shape-exit.md`. -/
def oneShapeLong (L : ℕ) : Fin 4 → ℕ := ![2 * L, 2 * L, 2 * L, 2 * L]

instance instNeZeroOneShapeShort (L : ℕ) [NeZero L] (μ : Fin 4) :
    NeZero (oneShapeShort L μ) := by
  fin_cases μ
  · change NeZero L; infer_instance
  · exact ⟨Nat.mul_ne_zero (by decide) (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero (by decide) (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero (by decide) (NeZero.ne L)⟩

instance instNeZeroOneShapeLong (L : ℕ) [NeZero L] (μ : Fin 4) :
    NeZero (oneShapeLong L μ) := by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero (by decide) (NeZero.ne L)⟩

theorem card_plaquette4D_oneShapeShort (L : ℕ) [NeZero L] :
    Fintype.card (Plaquette4D (oneShapeShort L)) = 48 * L ^ 4 := by
  rw [card_plaquette4D_eq_six_mul_site4D]
  have hsite : Fintype.card (Site4D (oneShapeShort L)) = 8 * L ^ 4 := by
    unfold Site4D
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    rw [Fin.prod_univ_four]
    simp only [oneShapeShort, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hsite]
  ring

theorem card_plaquette4D_oneShapeLong (L : ℕ) [NeZero L] :
    Fintype.card (Plaquette4D (oneShapeLong L)) = 96 * L ^ 4 := by
  rw [card_plaquette4D_eq_six_mul_site4D]
  have hsite : Fintype.card (Site4D (oneShapeLong L)) = 16 * L ^ 4 := by
    unfold Site4D
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    rw [Fin.prod_univ_four]
    simp only [oneShapeLong, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hsite]
  ring

/-- Exact `one-shape-exit.md` derivative identity on `Lattice4DWilson`:
for `A_L(β) = log Z_2((L,2L,2L,2L), β) - (1/2) log Z_2((2L,2L,2L,2L), β)`,
`A_L'(β) = 48 L⁴ * (ū((L,2L,2L,2L), β) - ū((2L,2L,2L,2L), β))`. -/
theorem su2_hasDerivAt_oneShape_doublingLogExcess (L : ℕ) [NeZero L] (β : ℝ) :
    HasDerivAt (doublingLogExcess 2 (oneShapeShort L) (oneShapeLong L))
      ((48 * (L : ℝ) ^ 4) *
        (su2MeanPlaquette (oneShapeShort L) β - su2MeanPlaquette (oneShapeLong L) β)) β := by
  have hcard : Fintype.card (Plaquette4D (oneShapeLong L)) =
      2 * Fintype.card (Plaquette4D (oneShapeShort L)) := by
    rw [card_plaquette4D_oneShapeLong, card_plaquette4D_oneShapeShort]
    ring
  have hd := su2_hasDerivAt_doublingLogExcess_of_card_eq_two_mul
    (oneShapeShort L) (oneShapeLong L) hcard β
  convert hd using 1
  rw [card_plaquette4D_oneShapeShort]
  push_cast
  ring

/-! ## Section 3: Common-Box Markov-Shielded Variational Bound, Dual Nested-Box Monotonicity, Lateral `32 L⁶` Popoviciu Repair, and Electric-Flux Gate -/

/-- Nonnegative spectral triple-moment bound (`one-shape-exit.md` §§2, 5):
for any finite family of nonnegative half-period mode weights `a : ι → ℝ` (`a i = λ_i^L ≥ 0`),
with `Z_L = ∑ a i > 0`, `Z_{2L} = ∑ (a i)² > 0`, and `Z_{3L} = ∑ (a i)³`,
we have `Z_{3L} ≤ Z_{2L} * √Z_{2L}` and
`Z_L * Z_{3L} / Z_{2L}² - 1 ≤ exp (log Z_L - (1/2) log Z_{2L}) - 1`. -/
theorem spectral_triple_moment_le_exp_excess {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hZL : 0 < ∑ i ∈ s, a i) (hZ2L : 0 < ∑ i ∈ s, (a i) ^ 2) :
    let Z_L := ∑ i ∈ s, a i
    let Z_2L := ∑ i ∈ s, (a i) ^ 2
    let Z_3L := ∑ i ∈ s, (a i) ^ 3
    Z_3L ≤ Z_2L * Real.sqrt Z_2L ∧
      Z_L * Z_3L / Z_2L ^ 2 - 1 ≤
        Real.exp (Real.log Z_L - (1 / 2 : ℝ) * Real.log Z_2L) - 1 := by
  intro Z_L Z_2L Z_3L
  have hZ3_le : Z_3L ≤ Z_2L * Real.sqrt Z_2L := by
    calc
      Z_3L = ∑ i ∈ s, (a i) ^ 2 * a i := by
        refine Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ ∑ i ∈ s, (a i) ^ 2 * Real.sqrt Z_2L := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hai_sq : (a i) ^ 2 ≤ Z_2L :=
          Finset.single_le_sum (fun j _ => sq_nonneg (a j)) hi
        have hai_le : a i ≤ Real.sqrt Z_2L := by
          rw [← Real.sqrt_sq (ha i hi)]
          exact Real.sqrt_le_sqrt hai_sq
        exact mul_le_mul_of_nonneg_left hai_le (sq_nonneg (a i))
      _ = Z_2L * Real.sqrt Z_2L := by rw [← Finset.sum_mul]
  refine ⟨hZ3_le, ?_⟩
  have hsqrt_pos : 0 < Real.sqrt Z_2L := Real.sqrt_pos.mpr hZ2L
  have hexp_eq : Real.exp (Real.log Z_L - (1 / 2 : ℝ) * Real.log Z_2L) =
      Z_L / Real.sqrt Z_2L := by
    rw [Real.exp_sub, Real.exp_log hZL]
    congr 1
    have hsq_exp : (Real.exp ((1 / 2 : ℝ) * Real.log Z_2L)) ^ 2 = Z_2L := by
      rw [sq, ← Real.exp_add]
      have hhalf : (1 / 2 : ℝ) * Real.log Z_2L + (1 / 2 : ℝ) * Real.log Z_2L =
          Real.log Z_2L := by ring
      rw [hhalf, Real.exp_log hZ2L]
    calc
      Real.exp ((1 / 2 : ℝ) * Real.log Z_2L)
        = Real.sqrt ((Real.exp ((1 / 2 : ℝ) * Real.log Z_2L)) ^ 2) :=
            (Real.sqrt_sq (Real.exp_pos _).le).symm
      _ = Real.sqrt Z_2L := by rw [hsq_exp]
  rw [hexp_eq]
  have hrat : Z_L * Z_3L / Z_2L ^ 2 ≤ Z_L / Real.sqrt Z_2L := by
    rw [div_le_div_iff₀ (pow_pos hZ2L 2) hsqrt_pos]
    have hmul1 : Z_L * Z_3L * Real.sqrt Z_2L ≤ Z_L * (Z_2L * Real.sqrt Z_2L) * Real.sqrt Z_2L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ3_le hZL.le) hsqrt_pos.le
    have hmul2 : Z_L * (Z_2L * Real.sqrt Z_2L) * Real.sqrt Z_2L = Z_L * Z_2L ^ 2 := by
      calc
        Z_L * (Z_2L * Real.sqrt Z_2L) * Real.sqrt Z_2L
          = Z_L * Z_2L * (Real.sqrt Z_2L * Real.sqrt Z_2L) := by ring
        _ = Z_L * Z_2L * Z_2L := by rw [Real.mul_self_sqrt hZ2L.le]
        _ = Z_L * Z_2L ^ 2 := by ring
    linarith
  linarith

/-- Helper expressing the squared `L²` norm of an `Lp ℝ 2 μ` element as its second-moment integral. -/
private theorem l2_norm_sq_eq_integral {α : Type*} {m₀ : MeasurableSpace α} {μ : Measure α}
    (u : Lp ℝ 2 μ) {g : α → ℝ} (hg : (u : α → ℝ) =ᵐ[μ] g) :
    ‖u‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hx
  simp [hx, sq]

/-- Tower-law `L²` second-moment monotonicity of conditional expectations:
for sub-σ-algebras `m₁ ≤ m₂ ≤ m₀` on a finite-measure space and `f ∈ L²(μ)`,
`∫ (μ[f | m₁])² ∂μ ≤ ∫ (μ[f | m₂])² ∂μ ≤ ∫ f² ∂μ`. -/
theorem condExp_l2_sq_mono {α : Type*} {m₁ m₂ m₀ : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, (μ[f | m₁] x) ^ 2 ∂μ ≤ ∫ x, (μ[f | m₂] x) ^ 2 ∂μ) ∧
      (∫ x, (μ[f | m₂] x) ^ 2 ∂μ ≤ ∫ x, (f x) ^ 2 ∂μ) := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have hf₂ : MemLp (μ[f | m₂]) 2 μ := hf.condExp (by norm_num)
  have htower : μ[μ[f | m₂] | m₁] =ᵐ[μ] μ[f | m₁] := condExp_condExp_of_le hm₁₂ hm₂
  set u : Lp ℝ 2 μ := hf.toLp f
  set u₂ : Lp ℝ 2 μ := hf₂.toLp (μ[f | m₂])
  set p₁ := condExpL2 ℝ ℝ hm₁ u₂
  set p₂ := condExpL2 ℝ ℝ hm₂ u
  have hp₁_ae : ((p₁ : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] μ[f | m₁] :=
    (hf₂.condExpL2_ae_eq_condExp hm₁).trans htower
  have hp₂_ae : ((p₂ : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] μ[f | m₂] :=
    hf.condExpL2_ae_eq_condExp hm₂
  have hnorm₁₂ : ‖(p₁ : Lp ℝ 2 μ)‖ ^ 2 ≤ ‖u₂‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_condExpL2_le hm₁ u₂) 2
  have hnorm₂ : ‖(p₂ : Lp ℝ 2 μ)‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_condExpL2_le hm₂ u) 2
  rw [l2_norm_sq_eq_integral (p₁ : Lp ℝ 2 μ) hp₁_ae,
      l2_norm_sq_eq_integral u₂ hf₂.coeFn_toLp] at hnorm₁₂
  rw [l2_norm_sq_eq_integral (p₂ : Lp ℝ 2 μ) hp₂_ae,
      l2_norm_sq_eq_integral u hf.coeFn_toLp] at hnorm₂
  exact ⟨hnorm₁₂, hnorm₂⟩

/-- Variance monotonicity of conditional expectations on a probability space:
for `m₁ ≤ m₂ ≤ m₀` and `f ∈ L²(μ)` with `m_f = ∫ f ∂μ`,
`∫ (μ[f | m₁] - m_f)² ∂μ ≤ ∫ (μ[f | m₂] - m_f)² ∂μ`. -/
theorem condExp_var_mono {α : Type*} {m₁ m₂ m₀ : MeasurableSpace α} {μ : Measure α}
    [IsProbabilityMeasure μ] (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    let m_f := ∫ x, f x ∂μ
    ∫ x, (μ[f | m₁] x - m_f) ^ 2 ∂μ ≤ ∫ x, (μ[f | m₂] x - m_f) ^ 2 ∂μ := by
  intro m_f
  set fc : α → ℝ := fun x => f x - m_f
  have hfc : MemLp fc 2 μ := hf.sub (memLp_const m_f)
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have hsub₁ : μ[fc | m₁] =ᵐ[μ] fun x => μ[f | m₁] x - m_f := by
    have h1 := condExp_sub (hf.integrable (by norm_num)) (integrable_const m_f) m₁
    filter_upwards [h1] with x hx
    simp only [Pi.sub_apply, condExp_const hm₁ m_f] at hx
    exact hx
  have hsub₂ : μ[fc | m₂] =ᵐ[μ] fun x => μ[f | m₂] x - m_f := by
    have h2 := condExp_sub (hf.integrable (by norm_num)) (integrable_const m_f) m₂
    filter_upwards [h2] with x hx
    simp only [Pi.sub_apply, condExp_const hm₂ m_f] at hx
    exact hx
  have hmono := (condExp_l2_sq_mono hm₁₂ hm₂ hfc).1
  have heq₁ : (∫ x, (μ[fc | m₁] x) ^ 2 ∂μ) = ∫ x, (μ[f | m₁] x - m_f) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hsub₁] with x hx; rw [hx]
  have heq₂ : (∫ x, (μ[fc | m₂] x) ^ 2 ∂μ) = ∫ x, (μ[f | m₂] x - m_f) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hsub₂] with x hx; rw [hx]
  linarith

/-- **Common-Box Markov-Shielded Variational Identity & Cauchy–Schwarz Bound**
(`one-shape-exit.md` §5 Eq. (1)):
Let `μ` be a probability measure, `m_B ≤ m₀` a box-boundary sub-σ-algebra, `E₀, R ∈ L²(μ)` with
`∫ R ∂μ = 1`, and suppose `E₀` has the same boundary-conditioned expectation under `R · μ` and `μ`
 in the integrated form `∫ E₀ * R ∂μ = ∫ μ[E₀ | m_B] * R ∂μ`.
Setting `f_B = μ[E₀ | m_B]`, `r_B = μ[R - 1 | m_B]`, and `m_E = ∫ E₀ ∂μ`:
1. `∫ E₀ * R ∂μ - m_E = ∫ (f_B - m_E) * r_B ∂μ`;
2. `|∫ E₀ * R ∂μ - m_E| ≤ √(∫ (f_B - m_E)² ∂μ) * √(∫ r_B² ∂μ)`;
3. `∫ r_B² ∂μ ≤ ∫ (R - 1)² ∂μ`. -/
theorem commonBox_markov_variational_bound {α : Type*} {m_B m₀ : MeasurableSpace α}
    {μ : Measure α} [IsProbabilityMeasure μ] (hm_B : m_B ≤ m₀)
    {E₀ R : α → ℝ} (hE : MemLp E₀ 2 μ) (hR : MemLp R 2 μ)
    (hR_mean : ∫ x, R x ∂μ = 1)
    (hmarkov : ∫ x, E₀ x * R x ∂μ = ∫ x, μ[E₀ | m_B] x * R x ∂μ) :
    let f_B := μ[E₀ | m_B]
    let r_B := μ[(fun x => R x - 1) | m_B]
    let m_E := ∫ x, E₀ x ∂μ
    (∫ x, E₀ x * R x ∂μ - m_E = ∫ x, (f_B x - m_E) * r_B x ∂μ) ∧
      (|∫ x, E₀ x * R x ∂μ - m_E| ≤
        Real.sqrt (∫ x, (f_B x - m_E) ^ 2 ∂μ) * Real.sqrt (∫ x, (r_B x) ^ 2 ∂μ)) ∧
      (∫ x, (r_B x) ^ 2 ∂μ ≤ ∫ x, (R x - 1) ^ 2 ∂μ) := by
  intro f_B r_B m_E
  have hf_B : MemLp f_B 2 μ := hE.condExp (by norm_num)
  have hRc : MemLp (fun x => R x - 1) 2 μ := hR.sub (memLp_const 1)
  have hf_mean : ∫ x, f_B x ∂μ = m_E := integral_condExp hm_B
  -- Step 1: Centering algebra `∫ f_B * R - m_E = ∫ (f_B - m_E) * (R - 1)`.
  have hcenter : ∫ x, f_B x * R x ∂μ - m_E = ∫ x, (f_B x - m_E) * (R x - 1) ∂μ := by
    have hi_fR : Integrable (fun x => f_B x * R x) μ := hf_B.integrable_mul hR
    have hi_f : Integrable f_B μ := hf_B.integrable (by norm_num)
    have hi_R : Integrable R μ := hR.integrable (by norm_num)
    have hi_mR : Integrable (fun x => m_E * R x) μ := hi_R.const_mul m_E
    have hi1 : Integrable (fun x => f_B x * R x - f_B x) μ := hi_fR.sub hi_f
    have hi2 : Integrable (fun x => m_E * R x - m_E) μ := hi_mR.sub (integrable_const m_E)
    have hpt : (fun x => (f_B x - m_E) * (R x - 1)) =
        fun x => (f_B x * R x - f_B x) - (m_E * R x - m_E) := by funext x; ring
    rw [hpt, integral_sub hi1 hi2, integral_sub hi_fR hi_f,
        integral_sub hi_mR (integrable_const m_E),
        integral_const_mul, hf_mean, hR_mean]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  -- Step 2: Orthogonal projection in `Lp ℝ 2 μ` via `condExpL2`.
  have hfc_lp : MemLp (fun x => f_B x - m_E) 2 μ := hf_B.sub (memLp_const m_E)
  set u_fc : Lp ℝ 2 μ := hfc_lp.toLp (fun x => f_B x - m_E)
  set u_Rc : Lp ℝ 2 μ := hRc.toLp (fun x => R x - 1)
  set p_fc := condExpL2 ℝ ℝ hm_B u_fc
  set p_Rc := condExpL2 ℝ ℝ hm_B u_Rc
  have hfc_meas : StronglyMeasurable[m_B] (fun x => f_B x - m_E) :=
    stronglyMeasurable_condExp.sub stronglyMeasurable_const
  have hp_fc_eq : (p_fc : Lp ℝ 2 μ) = u_fc := by
    rw [Lp.ext_iff]
    have h1 : ((p_fc : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] μ[(fun x => f_B x - m_E) | m_B] :=
      hfc_lp.condExpL2_ae_eq_condExp hm_B
    have h2 : μ[(fun x => f_B x - m_E) | m_B] = fun x => f_B x - m_E :=
      condExp_of_stronglyMeasurable hm_B hfc_meas (hfc_lp.integrable (by norm_num))
    exact h1.trans ( by rw [h2]; exact hfc_lp.coeFn_toLp.symm )
  have h_inner_lhs : ⟪u_fc, u_Rc⟫_ℝ = ∫ x, (f_B x - m_E) * (R x - 1) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfc_lp.coeFn_toLp, hRc.coeFn_toLp] with x hx1 hx2
    simp [u_fc, u_Rc, hx1, hx2, mul_comm]
  have hp_Rc_ae : ((p_Rc : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] r_B :=
    hRc.condExpL2_ae_eq_condExp hm_B
  have h_inner_rhs : ⟪u_fc, (p_Rc : Lp ℝ 2 μ)⟫_ℝ = ∫ x, (f_B x - m_E) * r_B x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfc_lp.coeFn_toLp, hp_Rc_ae] with x hx1 hx2
    simp [u_fc, hx1, hx2, mul_comm]
  have h_proj_id : ⟪u_fc, u_Rc⟫_ℝ = ⟪u_fc, (p_Rc : Lp ℝ 2 μ)⟫_ℝ := by
    calc
      ⟪u_fc, u_Rc⟫_ℝ = ⟪(p_fc : Lp ℝ 2 μ), u_Rc⟫_ℝ := by rw [hp_fc_eq]
      _ = ⟪u_fc, (p_Rc : Lp ℝ 2 μ)⟫_ℝ :=
            inner_condExpL2_left_eq_right (E := ℝ) (𝕜 := ℝ) hm_B
  have hid : ∫ x, E₀ x * R x ∂μ - m_E = ∫ x, (f_B x - m_E) * r_B x ∂μ := by
    rw [hmarkov, hcenter, ← h_inner_lhs, h_proj_id, h_inner_rhs]
  -- Step 3: Hilbert-space Cauchy–Schwarz and `L²` contraction.
  have hcs : |∫ x, E₀ x * R x ∂μ - m_E| ≤
      Real.sqrt (∫ x, (f_B x - m_E) ^ 2 ∂μ) * Real.sqrt (∫ x, (r_B x) ^ 2 ∂μ) := by
    rw [hid, ← h_inner_rhs]
    have habs := abs_real_inner_le_norm u_fc (p_Rc : Lp ℝ 2 μ)
    have hn1 : ‖u_fc‖ = Real.sqrt (∫ x, (f_B x - m_E) ^ 2 ∂μ) := by
      rw [← Real.sqrt_sq (norm_nonneg u_fc), l2_norm_sq_eq_integral u_fc hfc_lp.coeFn_toLp]
    have hn2 : ‖(p_Rc : Lp ℝ 2 μ)‖ = Real.sqrt (∫ x, (r_B x) ^ 2 ∂μ) := by
      rw [← Real.sqrt_sq (norm_nonneg (p_Rc : Lp ℝ 2 μ)),
          l2_norm_sq_eq_integral (p_Rc : Lp ℝ 2 μ) hp_Rc_ae]
    rw [← hn1, ← hn2]
    exact habs
  have hr_le : ∫ x, (r_B x) ^ 2 ∂μ ≤ ∫ x, (R x - 1) ^ 2 ∂μ := by
    have hnorm := pow_le_pow_left₀ (norm_nonneg (p_Rc : Lp ℝ 2 μ))
      (norm_condExpL2_le (E := ℝ) (𝕜 := ℝ) hm_B u_Rc) 2
    rw [l2_norm_sq_eq_integral (p_Rc : Lp ℝ 2 μ) hp_Rc_ae,
        l2_norm_sq_eq_integral u_Rc hRc.coeFn_toLp] at hnorm
    exact hnorm
  exact ⟨hid, hcs, hr_le⟩

/-- **Dual Nested-Box Outward `L²` Monotonicity under Markov Shielding** (`one-shape-exit.md` §5):
For nested boxes `B₁ ⊆ B₂`, Markov shielding identifies `f_{Bᵢ} = μ[E₀ | m_{Bᵢ}]` a.e. with
`μ[E₀ | m_extᵢ]` where the exterior σ-algebras shrink (`m_ext₂ ≤ m_ext₁ ≤ m₀`), and identifies
`r_{Bᵢ} = μ[R - 1 | m_{Bᵢ}]` a.e. with `μ[R - 1 | m_intᵢ]` where the interior σ-algebras grow
(`m_int₁ ≤ m_int₂ ≤ m₀`). Consequently, `Var(f_B)` decreases outwards while `𝔼[r_B²]` increases
outwards simultaneously. -/
theorem markovShielded_nestedBox_dual_monotonicity {α : Type*}
    {m_B₁ m_B₂ m_ext₁ m_ext₂ m_int₁ m_int₂ m₀ : MeasurableSpace α}
    {μ : Measure α} [IsProbabilityMeasure μ]
    (hm_ext₂₁ : m_ext₂ ≤ m_ext₁) (hm_ext₁ : m_ext₁ ≤ m₀)
    (hm_int₁₂ : m_int₁ ≤ m_int₂) (hm_int₂ : m_int₂ ≤ m₀)
    {E₀ R : α → ℝ} (hE : MemLp E₀ 2 μ) (hR : MemLp R 2 μ)
    (hf₁_shield : μ[E₀ | m_B₁] =ᵐ[μ] μ[E₀ | m_ext₁])
    (hf₂_shield : μ[E₀ | m_B₂] =ᵐ[μ] μ[E₀ | m_ext₂])
    (hr₁_shield : μ[(fun x => R x - 1) | m_B₁] =ᵐ[μ] μ[(fun x => R x - 1) | m_int₁])
    (hr₂_shield : μ[(fun x => R x - 1) | m_B₂] =ᵐ[μ] μ[(fun x => R x - 1) | m_int₂]) :
    let m_E := ∫ x, E₀ x ∂μ
    (∫ x, (μ[E₀ | m_B₂] x - m_E) ^ 2 ∂μ ≤ ∫ x, (μ[E₀ | m_B₁] x - m_E) ^ 2 ∂μ) ∧
      (∫ x, (μ[(fun x => R x - 1) | m_B₁] x) ^ 2 ∂μ ≤
        ∫ x, (μ[(fun x => R x - 1) | m_B₂] x) ^ 2 ∂μ) ∧
      (∫ x, (μ[(fun x => R x - 1) | m_B₂] x) ^ 2 ∂μ ≤ ∫ x, (R x - 1) ^ 2 ∂μ) := by
  intro m_E
  have hvar_ext := condExp_var_mono hm_ext₂₁ hm_ext₁ hE
  have heq_f₁ : (∫ x, (μ[E₀ | m_B₁] x - m_E) ^ 2 ∂μ) =
      ∫ x, (μ[E₀ | m_ext₁] x - m_E) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hf₁_shield] with x hx; rw [hx]
  have heq_f₂ : (∫ x, (μ[E₀ | m_B₂] x - m_E) ^ 2 ∂μ) =
      ∫ x, (μ[E₀ | m_ext₂] x - m_E) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂_shield] with x hx; rw [hx]
  have hRc : MemLp (fun x => R x - 1) 2 μ := hR.sub (memLp_const 1)
  obtain ⟨hr_int₁₂, hr_int₂⟩ := condExp_l2_sq_mono hm_int₁₂ hm_int₂ hRc
  have heq_r₁ : (∫ x, (μ[(fun x => R x - 1) | m_B₁] x) ^ 2 ∂μ) =
      ∫ x, (μ[(fun x => R x - 1) | m_int₁] x) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hr₁_shield] with x hx; rw [hx]
  have heq_r₂ : (∫ x, (μ[(fun x => R x - 1) | m_B₂] x) ^ 2 ∂μ) =
      ∫ x, (μ[(fun x => R x - 1) | m_int₂] x) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hr₂_shield] with x hx; rw [hx]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Equilibrium Lateral Popoviciu `δ_lat² / 4` Projection Bound**
(`one-shape-exit.md` §6 Item 2 `32 L⁶` repair):
Let `m_C ≤ m_D ≤ m₀` on a probability space `μ`, `F ∈ L²(μ)`, and suppose `F` lies a.e. between
`m_C`-strongly measurable functions `a, b ∈ L²(μ)` with `b x - a x ≤ δ_lat` a.e. (`0 ≤ δ_lat`).
Then for `g = μ[F | m_C]` and `h = μ[F | m_D]`:
`∫ (h - g)² ∂μ ≤ ∫ (F - g)² ∂μ ≤ δ_lat² / 4`. -/
theorem condExp_lateral_popoviciu_quarter {α : Type*} {m_C m_D m₀ : MeasurableSpace α}
    {μ : Measure α} [IsProbabilityMeasure μ] (hm_CD : m_C ≤ m_D) (hm_D : m_D ≤ m₀)
    {F a b : α → ℝ} {δ_lat : ℝ} (_hδ : 0 ≤ δ_lat)
    (hF : MemLp F 2 μ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (ha_meas : StronglyMeasurable[m_C] a) (hb_meas : StronglyMeasurable[m_C] b)
    (hbounds : ∀ᵐ x ∂μ, a x ≤ F x ∧ F x ≤ b x ∧ b x - a x ≤ δ_lat) :
    let g := μ[F | m_C]
    let h := μ[F | m_D]
    (∫ x, (h x - g x) ^ 2 ∂μ ≤ ∫ x, (F x - g x) ^ 2 ∂μ) ∧
      (∫ x, (F x - g x) ^ 2 ∂μ ≤ δ_lat ^ 2 / 4) := by
  intro g h
  have hm_C : m_C ≤ m₀ := hm_CD.trans hm_D
  have hg_lp : MemLp g 2 μ := hF.condExp (by norm_num)
  -- Part 1: `h - g =ᵐ μ[F - g | m_D]`, so `∫ (h - g)² ≤ ∫ (F - g)²` by `condExp_l2_sq_mono`.
  have hFg_lp : MemLp (fun x => F x - g x) 2 μ := hF.sub hg_lp
  have htower_g : μ[g | m_D] = g :=
    condExp_of_stronglyMeasurable hm_D (stronglyMeasurable_condExp.mono hm_CD)
      (hg_lp.integrable (by norm_num))
  have hdiff_ae : μ[(fun x => F x - g x) | m_D] =ᵐ[μ] fun x => h x - g x := by
    have h1 := condExp_sub (hF.integrable (by norm_num)) (hg_lp.integrable (by norm_num)) m_D
    filter_upwards [h1] with x hx
    simp only [Pi.sub_apply, htower_g] at hx
    exact hx
  have h1_le : ∫ x, (h x - g x) ^ 2 ∂μ ≤ ∫ x, (F x - g x) ^ 2 ∂μ := by
    have hmono := (condExp_l2_sq_mono hm_CD hm_D hFg_lp).2
    have heq_l : (∫ x, (μ[(fun x => F x - g x) | m_D] x) ^ 2 ∂μ) =
        ∫ x, (h x - g x) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hdiff_ae] with x hx; rw [hx]
    linarith
  -- Part 2: Orthogonal midpoint comparison `‖F - g‖_2² ≤ ‖F - (a + b)/2‖_2² ≤ δ_lat² / 4`.
  set mid : α → ℝ := fun x => (1 / 2 : ℝ) * (a x + b x)
  have hmid_lp : MemLp mid 2 μ := (ha.add hb).const_mul (1 / 2 : ℝ)
  have hmid_meas : StronglyMeasurable[m_C] mid :=
    (ha_meas.add hb_meas).const_mul (1 / 2 : ℝ)
  have hw_lp : MemLp (fun x => g x - mid x) 2 μ := hg_lp.sub hmid_lp
  have hw_meas : StronglyMeasurable[m_C] (fun x => g x - mid x) :=
    stronglyMeasurable_condExp.sub hmid_meas
  have hFm_lp : MemLp (fun x => F x - mid x) 2 μ := hF.sub hmid_lp
  set v_lp : Lp ℝ 2 μ := hFg_lp.toLp (fun x => F x - g x)
  set w_lp : Lp ℝ 2 μ := hw_lp.toLp (fun x => g x - mid x)
  set d_lp : Lp ℝ 2 μ := hFm_lp.toLp (fun x => F x - mid x)
  have hp_w : (condExpL2 ℝ ℝ hm_C w_lp : Lp ℝ 2 μ) = w_lp := by
    rw [Lp.ext_iff]
    have h1 : ((condExpL2 ℝ ℝ hm_C w_lp : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
        μ[(fun x => g x - mid x) | m_C] :=
      hw_lp.condExpL2_ae_eq_condExp hm_C
    have h2 : μ[(fun x => g x - mid x) | m_C] = fun x => g x - mid x :=
      condExp_of_stronglyMeasurable hm_C hw_meas (hw_lp.integrable (by norm_num))
    exact h1.trans (by rw [h2]; exact hw_lp.coeFn_toLp.symm)
  have hp_v : (condExpL2 ℝ ℝ hm_C v_lp : Lp ℝ 2 μ) = 0 := by
    rw [Lp.ext_iff]
    have h1 : ((condExpL2 ℝ ℝ hm_C v_lp : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
        μ[(fun x => F x - g x) | m_C] :=
      hFg_lp.condExpL2_ae_eq_condExp hm_C
    have h2 : μ[(fun x => F x - g x) | m_C] =ᵐ[μ] (0 : α → ℝ) := by
      have hs := condExp_sub (hF.integrable (by norm_num)) (hg_lp.integrable (by norm_num)) m_C
      have htg : μ[g | m_C] =ᵐ[μ] g := condExp_condExp_of_le le_rfl hm_C
      filter_upwards [hs, htg] with x hxs hxtg
      change μ[(fun x => F x - g x) | m_C] x = 0
      have hxs' : μ[(fun x => F x - g x) | m_C] x = g x - μ[g | m_C] x := hxs
      rw [hxs', hxtg, sub_self]
    exact (h1.trans h2).trans (Lp.coeFn_zero ℝ 2 μ).symm
  have horth : ⟪v_lp, w_lp⟫_ℝ = 0 := by
    calc
      ⟪v_lp, w_lp⟫_ℝ = ⟪v_lp, (condExpL2 ℝ ℝ hm_C w_lp : Lp ℝ 2 μ)⟫_ℝ := by rw [hp_w]
      _ = ⟪(condExpL2 ℝ ℝ hm_C v_lp : Lp ℝ 2 μ), w_lp⟫_ℝ :=
            (inner_condExpL2_left_eq_right (E := ℝ) (𝕜 := ℝ) hm_C).symm
      _ = 0 := by rw [hp_v, inner_zero_left]
  have hd_eq : d_lp = v_lp + w_lp := by
    rw [Lp.ext_iff]
    filter_upwards [hFm_lp.coeFn_toLp, Lp.coeFn_add v_lp w_lp,
        hFg_lp.coeFn_toLp, hw_lp.coeFn_toLp] with x hdx hadd hvx hwx
    change (d_lp : α → ℝ) x = ((v_lp + w_lp : Lp ℝ 2 μ) : α → ℝ) x
    rw [hdx, hadd, Pi.add_apply, hvx, hwx]
    ring
  have hpyth : ‖v_lp‖ ^ 2 ≤ ‖d_lp‖ ^ 2 := by
    rw [hd_eq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (v_lp + w_lp)]
    rw [inner_add_left, inner_add_right, inner_add_right, horth, real_inner_comm v_lp w_lp, horth]
    have hw_nn : 0 ≤ ⟪w_lp, w_lp⟫_ℝ := real_inner_self_nonneg
    linarith
  rw [l2_norm_sq_eq_integral v_lp hFg_lp.coeFn_toLp,
      l2_norm_sq_eq_integral d_lp hFm_lp.coeFn_toLp] at hpyth
  have hmid_bound : ∫ x, (F x - mid x) ^ 2 ∂μ ≤ δ_lat ^ 2 / 4 := by
    have h_ae_le : (fun x => (F x - mid x) ^ 2) ≤ᵐ[μ] fun _ => δ_lat ^ 2 / 4 := by
      filter_upwards [hbounds] with x ⟨hax, hbx, hwidth⟩
      dsimp only [mid]
      have habs_le : |F x - (1 / 2 : ℝ) * (a x + b x)| ≤ δ_lat / 2 := by
        rw [abs_le]
        constructor <;> linarith
      have hsq_le : (F x - (1 / 2 : ℝ) * (a x + b x)) ^ 2 ≤ (δ_lat / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      linarith
    have hint_lhs : Integrable (fun x => (F x - mid x) ^ 2) μ := by
      have hm : Integrable (fun x => (F x - mid x) * (F x - mid x)) μ :=
        hFm_lp.integrable_mul hFm_lp
      simpa only [sq] using hm
    calc
      (∫ x, (F x - mid x) ^ 2 ∂μ)
        ≤ ∫ _x, (δ_lat ^ 2 / 4) ∂μ :=
            integral_mono_ae hint_lhs (integrable_const _) h_ae_le
      _ = δ_lat ^ 2 / 4 := by
            simp [Measure.real, measure_univ]
  exact ⟨h1_le, le_trans hpyth hmid_bound⟩

/-- **Neutral-to-Electric-Flux `61 / 1000` Bound** (`one-shape-exit.md` §7):
Let `p ∈ [0, 1]` be the normalized neutral Perron weight at time `L` and `F_L` the probability of
an odd first electric bit (`0 ≤ F_L ≤ 1 - p`), with `p ≥ exp (-2 A_L)` and
`exp (-2 A_L) ≤ p² + (1 - p)²`. Whenever `0 ≤ A_L ≤ 3 / 200`:
`4 * F_L ≤ 2 * (1 - √(2 * exp (-2 * A_L) - 1)) < 61 / 1000`. -/
theorem oneShapeExit_electricFlux_lt_61_div_1000 {A_L p F_L : ℝ}
    (_hA_nn : 0 ≤ A_L) (hA_le : A_L ≤ 3 / 200)
    (_hF_nn : 0 ≤ F_L) (hF_le : F_L ≤ 1 - p)
    (hp_ge : Real.exp (-2 * A_L) ≤ p)
    (hsum_ge : Real.exp (-2 * A_L) ≤ p ^ 2 + (1 - p) ^ 2) :
    4 * F_L ≤ 2 * (1 - Real.sqrt (2 * Real.exp (-2 * A_L) - 1)) ∧
      2 * (1 - Real.sqrt (2 * Real.exp (-2 * A_L) - 1)) < 61 / 1000 := by
  have hexp_ge : (97 : ℝ) / 100 < Real.exp (-2 * A_L) := by
    have h1 : (97 : ℝ) / 100 < Real.exp (-3 / 100) := by
      have hlt := Real.add_one_lt_exp (show (-3 / 100 : ℝ) ≠ 0 by norm_num)
      linarith
    have h2 : Real.exp (-3 / 100) ≤ Real.exp (-2 * A_L) :=
      Real.exp_le_exp.mpr (by linarith)
    exact lt_of_lt_of_le h1 h2
  have hp_gt_half : (1 : ℝ) / 2 < p := by linarith
  have h2p_pos : 0 < 2 * p - 1 := by linarith
  have h2p_sq : 2 * Real.exp (-2 * A_L) - 1 ≤ (2 * p - 1) ^ 2 := by
    have hid : (2 * p - 1) ^ 2 = 2 * (p ^ 2 + (1 - p) ^ 2) - 1 := by ring
    linarith
  have hrad_pos : (94 : ℝ) / 100 < 2 * Real.exp (-2 * A_L) - 1 := by linarith
  have hsqrt_le : Real.sqrt (2 * Real.exp (-2 * A_L) - 1) ≤ 2 * p - 1 := by
    rw [← Real.sqrt_sq h2p_pos.le]
    exact Real.sqrt_le_sqrt h2p_sq
  have hpart1 : 4 * F_L ≤ 2 * (1 - Real.sqrt (2 * Real.exp (-2 * A_L) - 1)) := by
    linarith
  have hsqrt_gt : (1939 : ℝ) / 2000 < Real.sqrt (2 * Real.exp (-2 * A_L) - 1) := by
    have hsq_lt : ((1939 : ℝ) / 2000) ^ 2 < 2 * Real.exp (-2 * A_L) - 1 := by
      have hnum : ((1939 : ℝ) / 2000) ^ 2 < 94 / 100 := by norm_num
      exact lt_trans hnum hrad_pos
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1939 / 2000)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
  have hpart2 : 2 * (1 - Real.sqrt (2 * Real.exp (-2 * A_L) - 1)) < 61 / 1000 := by
    linarith
  exact ⟨hpart1, hpart2⟩

/-- Two-state sharpness witness `(p, F_L) = (197/200, 3/200)` (`one-shape-exit.md` §7):
satisfies `p² + (1 - p)² = 38818 / 40000 = 0.97045 > exp (-3/100)` with `4 * F_L = 3 / 50 = 60 / 1000`,
proving the square-root bound at `A_L = 3 / 200` strictly exceeds `60 / 1000`. -/
theorem oneShapeExit_electricFlux_twoState_sharpness :
    let p : ℝ := 197 / 200
    let F_L : ℝ := 3 / 200
    Real.exp (-3 / 100) < p ^ 2 + (1 - p) ^ 2 ∧
      4 * F_L = 60 / 1000 ∧
      (60 : ℝ) / 1000 < 2 * (1 - Real.sqrt (2 * Real.exp (-3 / 100) - 1)) := by
  dsimp only
  have hexp_pos_lb : (20609 : ℝ) / 20000 ≤ Real.exp (3 / 100) := by
    have hq := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 100) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hq
    linarith
  have hexp_lt : Real.exp (-3 / 100) < (197 / 200 : ℝ) ^ 2 + (1 - 197 / 200) ^ 2 := by
    rw [show (-3 / 100 : ℝ) = -(3 / 100 : ℝ) by norm_num, Real.exp_neg]
    have hinv : (Real.exp (3 / 100))⁻¹ ≤ ((20609 : ℝ) / 20000)⁻¹ :=
      inv_anti₀ (by norm_num) hexp_pos_lb
    have hrat : ((20609 : ℝ) / 20000)⁻¹ < (197 / 200 : ℝ) ^ 2 + (1 - 197 / 200) ^ 2 := by
      norm_num
    exact lt_of_le_of_lt hinv hrat
  refine ⟨hexp_lt, by norm_num, ?_⟩
  have hsq : 2 * Real.exp (-3 / 100) - 1 < ((194 : ℝ) / 200) ^ 2 := by
    have hp_id : ((194 : ℝ) / 200) ^ 2 =
        2 * ((197 / 200 : ℝ) ^ 2 + (1 - 197 / 200) ^ 2) - 1 := by norm_num
    linarith
  have hrad_nn : 0 ≤ 2 * Real.exp (-3 / 100) - 1 := by
    have h1 := Real.add_one_le_exp (-3 / 100)
    linarith
  have hsqrt_lt : Real.sqrt (2 * Real.exp (-3 / 100) - 1) < 194 / 200 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 194 / 200)]
    exact Real.sqrt_lt_sqrt hrad_nn hsq
  linarith

/-- `(ℤ/60ℤ)³` `3³` Subgroup-Floor Grid Foil (`one-shape-exit.md` §7):
For any `c ∈ (-1/2, 0)` (specifically `c = cos(3π/5) = (1 - √5)/4 ∈ (-1/2, 0)` corresponding to
spacing `18` on side `60`, where `cos(6π/5) = 2 c² - 1`), setting `a = (1 - 2 c²) / (2 - 2 c²)`
and `r = a + (1 - a) * c` (distance-`18` correlation) and `r₂ = a + (1 - a) * (2 c² - 1)`
(distance-`36` correlation):
1. `0 < r` and `r₂ = 0`;
2. The normalized absolute first-row sum `(1 + |r| + |r₂|) / 3 = (1 + r) / 3` is strictly smaller
   than `a = I_B / 𝔼[(R - 1)²]`, refuting the naive first-row upper bound on floor-truncated grids. -/
theorem oneShapeExit_torus60_firstRow_foil {c : ℝ} (hc_gt : -1 / 2 < c) (hc_lt : c < 0) :
    let a := (1 - 2 * c ^ 2) / (2 - 2 * c ^ 2)
    let r := a + (1 - a) * c
    let r₂ := a + (1 - a) * (2 * c ^ 2 - 1)
    0 < r ∧ r₂ = 0 ∧ (1 + |r| + |r₂|) / 3 < a := by
  intro a r r₂
  have hc_sq_lt : c ^ 2 < 1 / 4 := by nlinarith
  have hden_pos : 0 < 2 - 2 * c ^ 2 := by nlinarith
  have hden_ne : 2 - 2 * c ^ 2 ≠ 0 := hden_pos.ne'
  have hr_eq : r = (1 - c) * (1 + 2 * c) / (2 - 2 * c ^ 2) := by
    apply mul_right_cancel₀ hden_ne
    dsimp only [r, a]
    calc
      ((1 - 2 * c ^ 2) / (2 - 2 * c ^ 2) +
          (1 - (1 - 2 * c ^ 2) / (2 - 2 * c ^ 2)) * c) * (2 - 2 * c ^ 2)
        = ((1 - 2 * c ^ 2) / (2 - 2 * c ^ 2) * (2 - 2 * c ^ 2)) +
            ((2 - 2 * c ^ 2) - (1 - 2 * c ^ 2) / (2 - 2 * c ^ 2) * (2 - 2 * c ^ 2)) * c := by ring
      _ = (1 - 2 * c ^ 2) + ((2 - 2 * c ^ 2) - (1 - 2 * c ^ 2)) * c := by
            rw [div_mul_cancel₀ _ hden_ne]
      _ = (1 - c) * (1 + 2 * c) := by ring
      _ = (1 - c) * (1 + 2 * c) / (2 - 2 * c ^ 2) * (2 - 2 * c ^ 2) := by
            rw [div_mul_cancel₀ _ hden_ne]
  have hr_pos : 0 < r := by
    rw [hr_eq]
    have hnum_pos : 0 < (1 - c) * (1 + 2 * c) := by nlinarith
    exact div_pos hnum_pos hden_pos
  have hr₂_zero : r₂ = 0 := by
    have hmul : r₂ * (2 - 2 * c ^ 2) = 0 := by
      dsimp only [r₂, a]
      calc
        ((1 - 2 * c ^ 2) / (2 - 2 * c ^ 2) +
            (1 - (1 - 2 * c ^ 2) / (2 - 2 * c ^ 2)) * (2 * c ^ 2 - 1)) * (2 - 2 * c ^ 2)
          = ((1 - 2 * c ^ 2) / (2 - 2 * c ^ 2) * (2 - 2 * c ^ 2)) +
              ((2 - 2 * c ^ 2) - (1 - 2 * c ^ 2) / (2 - 2 * c ^ 2) * (2 - 2 * c ^ 2)) *
                (2 * c ^ 2 - 1) := by ring
        _ = (1 - 2 * c ^ 2) + ((2 - 2 * c ^ 2) - (1 - 2 * c ^ 2)) * (2 * c ^ 2 - 1) := by
              rw [div_mul_cancel₀ _ hden_ne]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_right hden_ne
  refine ⟨hr_pos, hr₂_zero, ?_⟩
  rw [abs_of_pos hr_pos, hr₂_zero, abs_zero, add_zero]
  have hdiff : a - (1 + r) / 3 = (-c) * (1 + 2 * c) / (3 * (2 - 2 * c ^ 2)) := by
    rw [hr_eq]
    dsimp only [a]
    have h3den_ne : 3 * (2 - 2 * c ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hden_ne
    apply mul_right_cancel₀ h3den_ne
    calc
      ((1 - 2 * c ^ 2) / (2 - 2 * c ^ 2) -
          (1 + (1 - c) * (1 + 2 * c) / (2 - 2 * c ^ 2)) / 3) * (3 * (2 - 2 * c ^ 2))
        = 3 * ((1 - 2 * c ^ 2) / (2 - 2 * c ^ 2) * (2 - 2 * c ^ 2)) -
            ((2 - 2 * c ^ 2) + (1 - c) * (1 + 2 * c) / (2 - 2 * c ^ 2) * (2 - 2 * c ^ 2)) := by
            ring
      _ = 3 * (1 - 2 * c ^ 2) - ((2 - 2 * c ^ 2) + (1 - c) * (1 + 2 * c)) := by
            rw [div_mul_cancel₀ _ hden_ne, div_mul_cancel₀ _ hden_ne]
      _ = (-c) * (1 + 2 * c) := by ring
      _ = (-c) * (1 + 2 * c) / (3 * (2 - 2 * c ^ 2)) * (3 * (2 - 2 * c ^ 2)) := by
            rw [div_mul_cancel₀ _ h3den_ne]
  have hdiff_pos : 0 < a - (1 + r) / 3 := by
    rw [hdiff]
    refine div_pos ?_ (by positivity)
    have h1 : 0 < -c := by linarith
    have h2 : 0 < 1 + 2 * c := by linarith
    positivity
  linarith

/-! ## Section 4: Collar-Shielded Kantorovich–Bhattacharyya Bound, Sine-Hellinger Triangle Inequality & `RT-49` Resolution -/

/-- Exact Kantorovich square-root chord lower bound on `[c_lo, c_hi]` (`0 ≤ c_lo ≤ u ≤ c_hi`):
`u + √(c_lo * c_hi) ≤ (√c_lo + √c_hi) * √u`. -/
theorem sqrt_chord_lower_bound {c_lo c_hi u : ℝ}
    (hc_lo : 0 ≤ c_lo) (hlo : c_lo ≤ u) (hhi : u ≤ c_hi) :
    u + Real.sqrt (c_lo * c_hi) ≤ (Real.sqrt c_lo + Real.sqrt c_hi) * Real.sqrt u := by
  have hu_nn : 0 ≤ u := le_trans hc_lo hlo
  have hs_lo : Real.sqrt c_lo ≤ Real.sqrt u := Real.sqrt_le_sqrt hlo
  have hs_hi : Real.sqrt u ≤ Real.sqrt c_hi := Real.sqrt_le_sqrt hhi
  have hprod : 0 ≤ (Real.sqrt u - Real.sqrt c_lo) * (Real.sqrt c_hi - Real.sqrt u) :=
    mul_nonneg (sub_nonneg.mpr hs_lo) (sub_nonneg.mpr hs_hi)
  have hexpand : (Real.sqrt u - Real.sqrt c_lo) * (Real.sqrt c_hi - Real.sqrt u) =
      (Real.sqrt c_lo + Real.sqrt c_hi) * Real.sqrt u -
        (Real.sqrt u * Real.sqrt u + Real.sqrt c_lo * Real.sqrt c_hi) := by ring
  rw [hexpand, Real.mul_self_sqrt hu_nn, ← Real.sqrt_mul hc_lo] at hprod
  linarith

/-- **Kantorovich–Bhattacharyya & Sine-Hellinger Collar Shielding Theorem**:
Let `q₀ ≥ 0` be a normalized density (`∫ q₀ ∂μ = 1`) and `u : α → ℝ` a conditional interior
free-energy ratio satisfying `0 < c_lo ≤ u x ≤ c_hi` a.e., with tilted normalized density
`q x = q₀ x * u x / (∫ q₀ * u ∂μ)`. Then:
1. `2 * √(√(c_lo * c_hi)) / (√c_lo + √c_hi) ≤ ∫ √(q₀ * q) ∂μ`;
2. `√(1 - (∫ √(q₀ * q) ∂μ)²) ≤ (√c_hi - √c_lo) / (√c_lo + √c_hi)`. -/
theorem kantorovich_bhattacharyya_collar_bounds {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q₀ u : α → ℝ} {c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi)
    (hq₀_int : Integrable q₀ μ) (hq₀_nn : ∀ᵐ x ∂μ, 0 ≤ q₀ x)
    (hq₀_norm : ∫ x, q₀ x ∂μ = 1)
    (hu_meas : AEStronglyMeasurable u μ)
    (hu_bounds : ∀ᵐ x ∂μ, c_lo ≤ u x ∧ u x ≤ c_hi) :
    let Z_u := ∫ x, q₀ x * u x ∂μ
    let q : α → ℝ := fun x => q₀ x * u x / Z_u
    let BC := ∫ x, Real.sqrt (q₀ x * q x) ∂μ
    0 < Z_u ∧
      2 * Real.sqrt (Real.sqrt (c_lo * c_hi)) / (Real.sqrt c_lo + Real.sqrt c_hi) ≤ BC ∧
      Real.sqrt (1 - BC ^ 2) ≤
        (Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi) := by
  intro Z_u q BC
  have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le hc_lo hcle
  have hqu_int : Integrable (fun x => q₀ x * u x) μ := by
    refine (hq₀_int.mul_const c_hi).mono' (hq₀_int.aestronglyMeasurable.mul hu_meas) ?_
    filter_upwards [hq₀_nn, hu_bounds] with x hq ⟨h1, h2⟩
    have hu_nn : 0 ≤ u x := le_trans hc_lo.le h1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq hu_nn)]
    exact mul_le_mul_of_nonneg_left h2 hq
  have hZ_ge : c_lo ≤ Z_u := by
    have hmono : ∫ x, q₀ x * c_lo ∂μ ≤ ∫ x, q₀ x * u x ∂μ := by
      refine integral_mono_ae (hq₀_int.mul_const c_lo) hqu_int ?_
      filter_upwards [hq₀_nn, hu_bounds] with x hq ⟨h1, _⟩
      exact mul_le_mul_of_nonneg_left h1 hq
    rw [integral_mul_const, hq₀_norm, one_mul] at hmono
    exact hmono
  have hZ_pos : 0 < Z_u := lt_of_lt_of_le hc_lo hZ_ge
  have hs_sum_pos : 0 < Real.sqrt c_lo + Real.sqrt c_hi := by positivity
  have hq_sqrt_int : Integrable (fun x => q₀ x * Real.sqrt (u x)) μ := by
    have hsu_meas : AEStronglyMeasurable (fun x => Real.sqrt (u x)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hu_meas
    refine (hq₀_int.mul_const (Real.sqrt c_hi)).mono'
      (hq₀_int.aestronglyMeasurable.mul hsu_meas) ?_
    filter_upwards [hq₀_nn, hu_bounds] with x hq ⟨_, h2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) hq
  have hBC_eq : BC = (∫ x, q₀ x * Real.sqrt (u x) ∂μ) / Real.sqrt Z_u := by
    dsimp only [BC, q]
    have hcongr : (fun x => Real.sqrt (q₀ x * (q₀ x * u x / Z_u))) =ᵐ[μ]
        fun x => (q₀ x * Real.sqrt (u x)) / Real.sqrt Z_u := by
      filter_upwards [hq₀_nn, hu_bounds] with x hqx ⟨hux, _⟩
      have hu_nn : 0 ≤ u x := le_trans hc_lo.le hux
      have harg : q₀ x * (q₀ x * u x / Z_u) = (q₀ x ^ 2 * u x) / Z_u := by ring
      rw [harg, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hqx]
    rw [integral_congr_ae hcongr, integral_div]
  have hchord_int : Z_u + Real.sqrt (c_lo * c_hi) ≤
      (Real.sqrt c_lo + Real.sqrt c_hi) * (∫ x, q₀ x * Real.sqrt (u x) ∂μ) := by
    have h1 : ∫ x, q₀ x * (u x + Real.sqrt (c_lo * c_hi)) ∂μ ≤
        ∫ x, q₀ x * ((Real.sqrt c_lo + Real.sqrt c_hi) * Real.sqrt (u x)) ∂μ := by
      have hi_l : Integrable (fun x => q₀ x * (u x + Real.sqrt (c_lo * c_hi))) μ := by
        have hpt : (fun x => q₀ x * (u x + Real.sqrt (c_lo * c_hi))) =
            fun x => q₀ x * u x + q₀ x * Real.sqrt (c_lo * c_hi) := by funext x; ring
        rw [hpt]
        exact hqu_int.add (hq₀_int.mul_const _)
      have hi_r : Integrable (fun x =>
          q₀ x * ((Real.sqrt c_lo + Real.sqrt c_hi) * Real.sqrt (u x))) μ := by
        have hpt : (fun x => q₀ x * ((Real.sqrt c_lo + Real.sqrt c_hi) * Real.sqrt (u x))) =
            fun x => (Real.sqrt c_lo + Real.sqrt c_hi) * (q₀ x * Real.sqrt (u x)) := by
          funext x; ring
        rw [hpt]
        exact hq_sqrt_int.const_mul _
      refine integral_mono_ae hi_l hi_r ?_
      filter_upwards [hq₀_nn, hu_bounds] with x hqx ⟨hlo, hhi⟩
      exact mul_le_mul_of_nonneg_left (sqrt_chord_lower_bound hc_lo.le hlo hhi) hqx
    have hlhs : ∫ x, q₀ x * (u x + Real.sqrt (c_lo * c_hi)) ∂μ =
        Z_u + Real.sqrt (c_lo * c_hi) := by
      have hpt : (fun x => q₀ x * (u x + Real.sqrt (c_lo * c_hi))) =
          fun x => q₀ x * u x + q₀ x * Real.sqrt (c_lo * c_hi) := by funext x; ring
      rw [hpt, integral_add hqu_int (hq₀_int.mul_const _), integral_mul_const, hq₀_norm, one_mul]
    have hrhs : ∫ x, q₀ x * ((Real.sqrt c_lo + Real.sqrt c_hi) * Real.sqrt (u x)) ∂μ =
        (Real.sqrt c_lo + Real.sqrt c_hi) * (∫ x, q₀ x * Real.sqrt (u x) ∂μ) := by
      have hpt : (fun x => q₀ x * ((Real.sqrt c_lo + Real.sqrt c_hi) * Real.sqrt (u x))) =
          fun x => (Real.sqrt c_lo + Real.sqrt c_hi) * (q₀ x * Real.sqrt (u x)) := by
        funext x; ring
      rw [hpt, integral_const_mul]
    linarith
  have hamgm : 2 * Real.sqrt (Real.sqrt (c_lo * c_hi)) * Real.sqrt Z_u ≤
      Z_u + Real.sqrt (c_lo * c_hi) := by
    have hsq_nn : 0 ≤ (Real.sqrt Z_u - Real.sqrt (Real.sqrt (c_lo * c_hi))) ^ 2 := sq_nonneg _
    have hexp_sq : (Real.sqrt Z_u - Real.sqrt (Real.sqrt (c_lo * c_hi))) ^ 2 =
        Real.sqrt Z_u * Real.sqrt Z_u +
          Real.sqrt (Real.sqrt (c_lo * c_hi)) * Real.sqrt (Real.sqrt (c_lo * c_hi)) -
          2 * Real.sqrt (Real.sqrt (c_lo * c_hi)) * Real.sqrt Z_u := by ring
    rw [hexp_sq, Real.mul_self_sqrt hZ_pos.le,
        Real.mul_self_sqrt (Real.sqrt_nonneg _)] at hsq_nn
    linarith
  have hBC_ge :
      2 * Real.sqrt (Real.sqrt (c_lo * c_hi)) / (Real.sqrt c_lo + Real.sqrt c_hi) ≤ BC := by
    rw [hBC_eq, div_le_div_iff₀ hs_sum_pos (Real.sqrt_pos.mpr hZ_pos)]
    linarith
  refine ⟨hZ_pos, hBC_ge, ?_⟩
  have hBC_nn :
      0 ≤ 2 * Real.sqrt (Real.sqrt (c_lo * c_hi)) / (Real.sqrt c_lo + Real.sqrt c_hi) := by
    positivity
  have hBC_sq_ge :
      (2 * Real.sqrt (Real.sqrt (c_lo * c_hi)) / (Real.sqrt c_lo + Real.sqrt c_hi)) ^ 2 ≤
        BC ^ 2 := pow_le_pow_left₀ hBC_nn hBC_ge 2
  have h1_sub : 1 - BC ^ 2 ≤
      ((Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi)) ^ 2 := by
    have hid :
        1 - (2 * Real.sqrt (Real.sqrt (c_lo * c_hi)) / (Real.sqrt c_lo + Real.sqrt c_hi)) ^ 2 =
          ((Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi)) ^ 2 := by
      have hsne : Real.sqrt c_lo + Real.sqrt c_hi ≠ 0 := hs_sum_pos.ne'
      have hss : (Real.sqrt (Real.sqrt (c_lo * c_hi))) ^ 2 =
          Real.sqrt c_lo * Real.sqrt c_hi := by
        rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sqrt_mul hc_lo.le]
      field_simp [hsne]
      nlinarith [hss]
    linarith
  have hrhs_nn : 0 ≤ (Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi) :=
    div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hcle)) hs_sum_pos.le
  rw [← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt h1_sub

/-- **Hilbert-Space Gram-Projection Bhattacharyya Composition & Sine-Hellinger Triangle Inequality**:
For any three unit vectors `u₁, u₂, u₃` in a real inner product space `E`, with inner products
`b₁₂ = ⟪u₁, u₂⟫_ℝ`, `b₂₃ = ⟪u₂, u₃⟫_ℝ`, `b₁₃ = ⟪u₁, u₃⟫_ℝ` and sine distances
`h_{ij} = √(1 - b_{ij}²)`:
1. `b₁₂ * b₂₃ - h₁₂ * h₂₃ ≤ b₁₃`;
2. Whenever `0 ≤ b₁₂`, `0 ≤ b₂₃`, and `0 ≤ b₁₃`, `h₁₃ ≤ h₁₂ + h₂₃`. -/
theorem bhattacharyya_gram_and_sineHellinger_triangle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u₁ u₂ u₃ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1) :
    let b₁₂ := ⟪u₁, u₂⟫_ℝ
    let b₂₃ := ⟪u₂, u₃⟫_ℝ
    let b₁₃ := ⟪u₁, u₃⟫_ℝ
    let h₁₂ := Real.sqrt (1 - b₁₂ ^ 2)
    let h₂₃ := Real.sqrt (1 - b₂₃ ^ 2)
    let h₁₃ := Real.sqrt (1 - b₁₃ ^ 2)
    b₁₂ * b₂₃ - h₁₂ * h₂₃ ≤ b₁₃ ∧
      (0 ≤ b₁₂ → 0 ≤ b₂₃ → 0 ≤ b₁₃ → h₁₃ ≤ h₁₂ + h₂₃) := by
  intro b₁₂ b₂₃ b₁₃ h₁₂ h₂₃ h₁₃
  set v₁ : E := u₁ - b₁₂ • u₂
  set v₃ : E := u₃ - b₂₃ • u₂
  have hb₁₂_le : |b₁₂| ≤ 1 := by
    have h := abs_real_inner_le_norm u₁ u₂
    rwa [hu₁, hu₂, mul_one] at h
  have hb₂₃_le : |b₂₃| ≤ 1 := by
    have h := abs_real_inner_le_norm u₂ u₃
    rwa [hu₂, hu₃, mul_one] at h
  have h1_b₁₂ : 0 ≤ 1 - b₁₂ ^ 2 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hb₁₂_le
    nlinarith
  have h1_b₂₃ : 0 ≤ 1 - b₂₃ ^ 2 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hb₂₃_le
    nlinarith
  have hu₁_in : ⟪u₁, u₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
  have hu₂_in : ⟪u₂, u₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂, one_pow]
  have hu₃_in : ⟪u₃, u₃⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₃, one_pow]
  have hv₁_norm : ‖v₁‖ = h₁₂ := by
    have hsq : ‖v₁‖ ^ 2 = 1 - b₁₂ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [v₁]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
          inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, hu₁_in, hu₂_in]
      rw [real_inner_comm u₁ u₂]
      dsimp only [b₁₂]
      ring
    rw [← Real.sqrt_sq (norm_nonneg v₁), hsq]
  have hv₃_norm : ‖v₃‖ = h₂₃ := by
    have hsq : ‖v₃‖ ^ 2 = 1 - b₂₃ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [v₃]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
          inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, hu₂_in, hu₃_in]
      rw [real_inner_comm u₂ u₃]
      dsimp only [b₂₃]
      ring
    rw [← Real.sqrt_sq (norm_nonneg v₃), hsq]
  have hv_in : ⟪v₁, v₃⟫_ℝ = b₁₃ - b₁₂ * b₂₃ := by
    dsimp only [v₁, v₃]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, hu₂_in]
    dsimp only [b₁₂, b₂₃, b₁₃]
    ring
  have hcs := abs_real_inner_le_norm v₁ v₃
  rw [hv_in, hv₁_norm, hv₃_norm] at hcs
  have hgram_lb : b₁₂ * b₂₃ - h₁₂ * h₂₃ ≤ b₁₃ := by
    have h1 := (abs_le.mp hcs).1
    linarith
  refine ⟨hgram_lb, ?_⟩
  intro _hb₁₂_nn _hb₂₃_nn _hb₁₃_nn
  have hh₁₂_nn : 0 ≤ h₁₂ := Real.sqrt_nonneg _
  have hh₂₃_nn : 0 ≤ h₂₃ := Real.sqrt_nonneg _
  have hh₁₂_sq : h₁₂ ^ 2 = 1 - b₁₂ ^ 2 := Real.sq_sqrt h1_b₁₂
  have hh₂₃_sq : h₂₃ ^ 2 = 1 - b₂₃ ^ 2 := Real.sq_sqrt h1_b₂₃
  rw [← Real.sqrt_sq (add_nonneg hh₁₂_nn hh₂₃_nn)]
  apply Real.sqrt_le_sqrt
  by_cases hcase : h₁₂ * h₂₃ ≤ b₁₂ * b₂₃
  · have hsq_lb : (b₁₂ * b₂₃ - h₁₂ * h₂₃) ^ 2 ≤ b₁₃ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hgram_lb 2
    have hid : 1 - (b₁₂ * b₂₃ - h₁₂ * h₂₃) ^ 2 = (h₁₂ * b₂₃ + b₁₂ * h₂₃) ^ 2 := by
      nlinarith [hh₁₂_sq, hh₂₃_sq]
    have hb₁₂_le1 : b₁₂ ≤ 1 := (abs_le.mp hb₁₂_le).2
    have hb₂₃_le1 : b₂₃ ≤ 1 := (abs_le.mp hb₂₃_le).2
    have hlin_le : h₁₂ * b₂₃ + b₁₂ * h₂₃ ≤ h₁₂ + h₂₃ := by nlinarith
    have hsq_ub : (h₁₂ * b₂₃ + b₁₂ * h₂₃) ^ 2 ≤ (h₁₂ + h₂₃) ^ 2 :=
      pow_le_pow_left₀ (by linarith [mul_nonneg hh₁₂_nn _hb₂₃_nn, mul_nonneg _hb₁₂_nn hh₂₃_nn])
        hlin_le 2
    linarith
  · push Not at hcase
    have hprod_lt : (b₁₂ * b₂₃) ^ 2 < (h₁₂ * h₂₃) ^ 2 :=
      pow_lt_pow_left₀ hcase (mul_nonneg _hb₁₂_nn _hb₂₃_nn) (by decide)
    have hsum_lt : b₁₂ ^ 2 + b₂₃ ^ 2 < 1 := by
      nlinarith [hh₁₂_sq, hh₂₃_sq, hprod_lt]
    have hsum_h_gt : 1 < h₁₂ ^ 2 + h₂₃ ^ 2 := by linarith
    have hcross_nn : 0 ≤ 2 * h₁₂ * h₂₃ := by positivity
    have hb₁₃_sq_nn : 0 ≤ b₁₃ ^ 2 := sq_nonneg b₁₃
    nlinarith

/-- **Volume-Independent Collar-Shielded Posterior Band-Stability Theorem**
(resolving `RT-49` extensive interior variance explosion in `posterior-band-stability.md` §§1, 3):
Combining `posterior_band_sqrt_stability` (`√J(Q) ≤ √J(P_s) + √2 H(P_s, Q)`), the Hilbert-space
sine-Hellinger triangle inequality `H(P_s, Q) ≤ H(P_s, Q_collar) + H(Q_collar, Q)`, and the
Kantorovich collar bound `H(Q_collar, Q) ≤ (√c_hi - √c_lo) / (√c_lo + √c_hi)` yields:
`√J(Q) ≤ √J(P_s) + √2 * H(P_s, Q_collar) + √2 * ((√c_hi - √c_lo) / (√c_lo + √c_hi))`. -/
theorem collarShielded_posterior_band_sqrt_stability
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u_Ps u_Qc u_Q : E}
    (hu_Ps : ‖u_Ps‖ = 1) (hu_Qc : ‖u_Qc‖ = 1) (hu_Q : ‖u_Q‖ = 1)
    (hb₁₂ : 0 ≤ ⟪u_Ps, u_Qc⟫_ℝ) (hb₂₃ : 0 ≤ ⟪u_Qc, u_Q⟫_ℝ) (hb₁₃ : 0 ≤ ⟪u_Ps, u_Q⟫_ℝ)
    {J_Ps J_Q c_lo c_hi : ℝ} (hJP : 0 ≤ J_Ps) (hJQ : 0 ≤ J_Q)
    (_hc_lo : 0 < c_lo) (_hcle : c_lo ≤ c_hi)
    (hstab_pair : ∀ r : ℝ, 0 < r → r < 1 →
      (r - r ^ 2) * J_Q ≤ (1 - r) * J_Ps + 2 * r * (1 - ⟪u_Ps, u_Q⟫_ℝ ^ 2))
    (hcollar : Real.sqrt (1 - ⟪u_Qc, u_Q⟫_ℝ ^ 2) ≤
      (Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi)) :
    Real.sqrt J_Q ≤ Real.sqrt J_Ps +
      Real.sqrt 2 * Real.sqrt (1 - ⟪u_Ps, u_Qc⟫_ℝ ^ 2) +
      Real.sqrt 2 * ((Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi)) := by
  have hb₁₃_le1 : ⟪u_Ps, u_Q⟫_ℝ ≤ 1 := by
    have h := abs_real_inner_le_norm u_Ps u_Q
    rw [hu_Ps, hu_Q, mul_one] at h
    exact (abs_le.mp h).2
  have hsqrt_stab := posterior_band_sqrt_stability hJP hJQ hb₁₃ hb₁₃_le1
    (fun r hr => hstab_pair r hr.1 hr.2)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hsqrt_stab
  have htri := (bhattacharyya_gram_and_sineHellinger_triangle hu_Ps hu_Qc hu_Q).2 hb₁₂ hb₂₃ hb₁₃
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hmul1 : Real.sqrt 2 * Real.sqrt (1 - ⟪u_Ps, u_Q⟫_ℝ ^ 2) ≤
      Real.sqrt 2 * (Real.sqrt (1 - ⟪u_Ps, u_Qc⟫_ℝ ^ 2) +
        Real.sqrt (1 - ⟪u_Qc, u_Q⟫_ℝ ^ 2)) :=
    mul_le_mul_of_nonneg_left htri hs2
  have hmul2 : Real.sqrt 2 * Real.sqrt (1 - ⟪u_Qc, u_Q⟫_ℝ ^ 2) ≤
      Real.sqrt 2 * ((Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi)) :=
    mul_le_mul_of_nonneg_left hcollar hs2
  linarith

/-- **`RT-49` Contrast Theorem (Exact Zero Shielded Loss vs Unshielded `r = 1` Log-Normal Explosion)**
(`redteam-counterexample-and-beta-star-suite.md` Foil 17 `RT-49`, `σ_int² = 5.12`):
1. For any bulk interior perturbation whose conditional partition ratio `g(∂) ≡ c > 0` is constant
   across the Markov collar (`c_lo = c_hi = c`), the collar-shielded Hellinger charge
   `(√c_hi - √c_lo) / (√c_lo + √c_hi)` is **identically `0`** regardless of bulk log-variance `σ_int²`.
2. By contrast, unshielded `r = 1` posterior sampling (`posterior-band-stability.md` §3 Eq. (4))
   on a log-normal bulk weight `W = exp(Z)` (`Z ~ N(0, σ²)`, where `𝔼[√W] / √(𝔼[W]) = exp(-σ²/8)`
   and `BC_r1² = exp(-σ²/4)`) suffers squared-affinity loss `1 - exp(-σ²/4) > 72 / 100` at
   `σ² = 512 / 100 = 5.12` (exceeding the `1 - 0.99765 = 0.00235` §6 budget by more than `300×`). -/
theorem rt49_shielded_zeroLoss_vs_unshielded_r1_explosion {c : ℝ} (_hc : 0 < c) :
    (Real.sqrt c - Real.sqrt c) / (Real.sqrt c + Real.sqrt c) = 0 ∧
      (72 : ℝ) / 100 < 1 - Real.exp (-(512 / 100 : ℝ) / 4) ∧
      300 * (1 - (99765 : ℝ) / 100000) < 1 - Real.exp (-(512 / 100 : ℝ) / 4) := by
  have hexp_neg : Real.exp (-(512 / 100 : ℝ) / 4) < 28 / 100 := by
    have hexp_pos : (25 : ℝ) / 7 < Real.exp (32 / 25) := by
      have hq := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 32 / 25) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial] at hq
      linarith
    rw [show -(512 / 100 : ℝ) / 4 = -(32 / 25 : ℝ) by norm_num, Real.exp_neg]
    have hinv : (Real.exp (32 / 25))⁻¹ < ((25 : ℝ) / 7)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hexp_pos
    have hrat : ((25 : ℝ) / 7)⁻¹ = 28 / 100 := by norm_num
    rwa [hrat] at hinv
  exact ⟨by simp, by linarith, by linarith⟩

/-- **Collar-Shielded Even-Period Budget Closure** (`posterior-band-stability.md` §6):
Suppose the center seam moments and endpoint reweighting satisfy
`2 * J_Ps ≤ m₂ + √((w₂² - 1) * var_Δsq)` with `m₂ ≤ 26/1000`, `var_Δsq ≤ 22/10000`,
`w₂ ≤ 1024/1000`, while the collar projection and boundary-screened interior free-energy ratio
satisfy `H_collar := √(1 - BC(P_s, Q_collar)²) ≤ 39/1000` (`BC² ≥ 0.998479`) and
`(√c_hi - √c_lo) / (√c_lo + √c_hi) ≤ 9/1000` (so total `H(P_s, Q) ≤ 48/1000`, `1 - BC(P_s, Q)² ≤ 0.002304 ≤ 0.00235`).
Then `J_Ps ≤ 18169 / 1000000`, and evaluating the quadratic band-stability majorant at `r = 66/100`
yields `J_Q ≤ 4136 / 100000` (`0.04136`), strictly inside the even-period `0.0425` log threshold. -/
theorem collarShielded_evenPeriod_sec6_budget
    {J_Ps J_Q m₂ var_Δsq w₂ H_collar H_total : ℝ} {c_lo c_hi : ℝ}
    (hm₂ : m₂ ≤ 26 / 1000) (hvar_nn : 0 ≤ var_Δsq) (hvar : var_Δsq ≤ 22 / 10000)
    (hw₂_ge1 : 1 ≤ w₂) (hw₂ : w₂ ≤ 1024 / 1000)
    (hJPs_bound : 2 * J_Ps ≤ m₂ + Real.sqrt ((w₂ ^ 2 - 1) * var_Δsq))
    (_hHc_nn : 0 ≤ H_collar) (hHc : H_collar ≤ 39 / 1000)
    (_hc_lo : 0 < c_lo) (_hcle : c_lo ≤ c_hi)
    (hcol_osc : (Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi) ≤ 9 / 1000)
    (hH_tri : H_total ≤ H_collar +
      (Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_lo + Real.sqrt c_hi))
    (hH_nn : 0 ≤ H_total)
    (hJQ_r66 : ((66 : ℝ) / 100 - (66 / 100) ^ 2) * J_Q ≤
      (1 - (66 : ℝ) / 100) * J_Ps + 2 * ((66 : ℝ) / 100) * H_total ^ 2) :
    J_Ps ≤ 18169 / 1000000 ∧ J_Q ≤ 4136 / 100000 := by
  have hprod_le : (w₂ ^ 2 - 1) * var_Δsq ≤ ((10338 : ℝ) / 1000000) ^ 2 := by
    have hw_sq : w₂ ^ 2 - 1 ≤ (1024 / 1000 : ℝ) ^ 2 - 1 := by nlinarith
    have hmul : (w₂ ^ 2 - 1) * var_Δsq ≤ ((1024 / 1000 : ℝ) ^ 2 - 1) * (22 / 10000) :=
      mul_le_mul hw_sq hvar hvar_nn (by norm_num)
    have hnum : ((1024 / 1000 : ℝ) ^ 2 - 1) * (22 / 10000) ≤ ((10338 : ℝ) / 1000000) ^ 2 := by
      norm_num
    exact le_trans hmul hnum
  have hsqrt_le : Real.sqrt ((w₂ ^ 2 - 1) * var_Δsq) ≤ 10338 / 1000000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10338 / 1000000)]
    exact Real.sqrt_le_sqrt hprod_le
  have hJPs : J_Ps ≤ 18169 / 1000000 := by linarith
  have hH_ub : H_total ≤ 48 / 1000 := by linarith
  have hH_sq : H_total ^ 2 ≤ (48 / 1000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hH_nn hH_ub 2
  have hJQ : J_Q ≤ 4136 / 100000 := by
    linarith
  exact ⟨hJPs, hJQ⟩

end TruthMines.Core.MeasureTheory.GaugeTheory

