import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.IntermediateValue
import TruthMines.GaussCircleAndDirichletDivisor.FibonacciLucasParityEquivalence

/-!
# Tribonacci Fractional-Part Ratio Sums: Spectral Equidistribution, `2 / 5` Settlement, and Quotient-Profile Obstruction

Directly advances the §7 open problem of Benoît Cloitre, *"Fibonacci, Dirichlet, and Gauss in a
single sum"* (`arXiv:2607.20960v1`, July 2026, §7, p. 11) on the Tribonacci fractional-part ratio
sum
$$\mathcal{T}(n) = \sum_{k = 1}^n \left\{\frac{T_n}{T_k}\right\} \qquad (T_1 = 1,\; T_2 = 1,\; T_3 = 2,\; T_{j+3} = T_{j+2} + T_{j+1} + T_j),$$
for which Cloitre asks whether $\mathcal{T}(n) = n / 2 + o(n)$ and whether any analogue of his
order-2 periodic quotient profiles $\omega(\lfloor n / k \rfloor)$ governs the sum.

## Main Unconditional Results

1. **Exact Two-Sided Spectral Decomposition and Unified Modulo-`T_k` Remainder Formula**:
   - Constructs the dominant Tribonacci root $\tau \in (9/5, 37/20)$ ($\tau^3 = \tau^2 + \tau + 1$),
     $s = \sqrt{\tau} \in (4/3, 7/5)$, and the unit-circle eigenfactor $\zeta \in \mathbb{C}$
     ($|\zeta| = 1$), proving the all-index Binet formulas for `tribonacciTrace d`,
     `tribonacciSymTrace d`, and `tribonacciInt z` ($\forall z \in \mathbb{Z}$) together with the
     unified 3-term remainder law (`tribonacciModRem_spectral_eq`) in base $s = \sqrt{\tau}$:
     $$R(n, k) = -2 c_1 s^{3k - n} \operatorname{Re}(\zeta^{n - k})
       - 2 s^{2n - 3k} \operatorname{Re}(c_2 \zeta^k)
       - 2 s^{-n} \operatorname{Re}(c_2 \zeta^{2k - n}).$$
2. **Irrationality & Zero-Measure-Theory Antipodal Rotation Sign Equidistribution**:
   - Proves $(\zeta^k).\mathrm{im} \ne 0$ for every $k \ge 1$ (`tribonacciUnit_pow_im_ne_zero`) via
     simultaneous integer eliminants on $(P_k, S_k)$.
   - Proves unconditionally (`tribonacciUnit_re_pos_density`) that for **every** nonzero complex
     amplitude $w \in \mathbb{C} \setminus \{0\}$,
     $$\lim_{M \to \infty} \frac{\#\{1 \le j \le M : \operatorname{Re}(w \cdot \zeta^j) > 0\}}{M} = \frac{1}{2},$$
     and in particular $\#\{1 \le d \le M : S_d > 0\} / M \to 1 / 2$ (`tribonacciSymTrace_pos_density`).
3. **Unconditional Settlement of Three-Fifths `(2 n / 5, n]` of Cloitre's §7 Sum & Non-Weakening Reduction**:
   - **Upper-Half Law (`tribonacciFractSum_upperHalf_tendsto`)**:
     $\lim_{n \to \infty} \frac{1}{n} \sum_{k = \lfloor n / 2 \rfloor + 1}^n \{T_n / T_k\} = \frac{1}{4}$.
   - **Phase-Transition Slice Law (`tribonacciFractSum_midSlice_tendsto`)**:
     $\lim_{n \to \infty} \frac{1}{n} \sum_{k = \lfloor 2 n / 5 \rfloor + 1}^{\lfloor n / 2 \rfloor} \{T_n / T_k\} = \frac{1}{20}$.
   - **Three-Fifths Main-Term Settlement (`tribonacciFractSum_above_2_div_5_tendsto`)**:
     $\lim_{n \to \infty} \frac{1}{n} \sum_{k = \lfloor 2 n / 5 \rfloor + 1}^n \{T_n / T_k\} = \frac{3}{10}$.
   - **Unconditional Asymptotic Window (`tribonacciFractSum_asymptotic_window`)**:
     For every $\varepsilon > 0$ and all sufficiently large $n$,
     $(\frac{3}{10} - \varepsilon) n \le \mathcal{T}(n) \le (\frac{7}{10} + \varepsilon) n$.
   - **Non-Weakening Reduction to the Strictly Smaller `(0, 2 n / 5]` Remainder**:
     $\mathcal{T}(n) = \frac{1}{2} n + o(n) \iff \lim_{n \to \infty} \frac{1}{n} \sum_{k = 1}^{\lfloor 2 n / 5 \rfloor} \{T_n / T_k\} = \frac{1}{5}$.
4. **Linear $\Omega(n)$ Obstruction to Quotient-Profile Decompositions (`tribonacciFractSum_quotient_profile_obstruction`)**:
   - For **every** sequence of profiles $\omega_n : \mathbb{N} \to \mathbb{R}$ (even $n$-dependent),
     and every $\varepsilon > 0$, for all sufficiently large $n$,
     $$\sum_{k = 1}^n \left|\left\{\frac{T_n}{T_k}\right\} - \omega_n\!\left(\left\lfloor \frac{n}{k} \right\rfloor\right)\right| \ge \left(\frac{3}{10} - \varepsilon\right) n,$$
     ruling out any $o(n)$ quotient-profile decomposition $\sum_{k=1}^n \omega(\lfloor n / k \rfloor) + o(n)$
     of the form governing order-2 Fibonacci/Lucas sums in Cloitre's Theorems 1.1 and 7.1.
-/

set_option autoImplicit false

namespace TruthMines.GaussCircleAndDirichletDivisor

open Filter Topology

/-! ## Section 1: Spectral Constants, All-Index Binet Formulas, and Unified Remainder Identity -/

/-- Squared Euclidean modulus `z.re² + z.im²` on `ℂ`, used for self-contained algebraic unit-circle
arguments without heavy normed-space simp dependencies. -/
def cNormSq (z : ℂ) : ℝ :=
  z.re ^ 2 + z.im ^ 2

private theorem cNormSq_nonneg (z : ℂ) : 0 ≤ cNormSq z := by
  dsimp [cNormSq]; positivity

private theorem cNormSq_mul (a b : ℂ) : cNormSq (a * b) = cNormSq a * cNormSq b := by
  dsimp [cNormSq]
  simp only [Complex.mul_re, Complex.mul_im]
  ring

private theorem cNormSq_star (a : ℂ) : cNormSq (star a) = cNormSq a := by
  dsimp [cNormSq]; ring

private theorem cNormSq_one : cNormSq 1 = 1 := by
  dsimp [cNormSq]; norm_num

private theorem cNormSq_pow (a : ℂ) (n : ℕ) : cNormSq (a ^ n) = (cNormSq a) ^ n := by
  induction n with
  | zero => simp [cNormSq_one]
  | succ t ih => rw [pow_succ, cNormSq_mul, ih, pow_succ]

private theorem ne_zero_of_cNormSq_pos {z : ℂ} (hz : 0 < cNormSq z) : z ≠ 0 := by
  intro h0
  subst h0
  dsimp [cNormSq] at hz
  norm_num at hz

private theorem mul_star_eq_cNormSq (z : ℂ) : z * star z = ((cNormSq z : ℝ) : ℂ) := by
  apply Complex.ext
  · change (z * star z).re = z.re ^ 2 + z.im ^ 2
    have hre : (star z).re = z.re := rfl
    have him : (star z).im = -z.im := rfl
    rw [Complex.mul_re, hre, him]; ring
  · change (z * star z).im = 0
    have hre : (star z).re = z.re := rfl
    have him : (star z).im = -z.im := rfl
    rw [Complex.mul_im, hre, him]; ring

private theorem cNormSq_pos_of_ne_zero {w : ℂ} (hw : w ≠ 0) : 0 < cNormSq w := by
  by_contra hle
  have h0 : w.re ^ 2 + w.im ^ 2 = 0 :=
    le_antisymm (not_lt.mp hle) (cNormSq_nonneg w)
  apply hw
  apply Complex.ext
  · change w.re = 0; nlinarith [sq_nonneg w.re, sq_nonneg w.im]
  · change w.im = 0; nlinarith [sq_nonneg w.re, sq_nonneg w.im]

private theorem card_filter_add_not {α : Type*} (S : Finset α) (q : α → Prop) [DecidablePred q] :
    (S.filter q).card + (S.filter (fun x => ¬ q x)).card = S.card := by
  have h := Finset.sum_filter_add_sum_filter_not S q (fun _ => (1 : ℕ))
  simpa using h

private theorem star_eq_inv_of_cNormSq_eq_1 {u : ℂ} (hu : cNormSq u = 1) : star u = u⁻¹ := by
  have hunz : u ≠ 0 := ne_zero_of_cNormSq_pos (by linarith)
  have hmul : u * star u = 1 := by
    rw [mul_star_eq_cNormSq, hu, Complex.ofReal_one]
  exact mul_left_cancel₀ hunz (hmul.trans (mul_inv_cancel₀ hunz).symm)

private theorem cNormSq_zpow_of_eq_1 {u : ℂ} (hu : cNormSq u = 1) (z : ℤ) :
    cNormSq (u ^ z) = 1 := by
  cases z with
  | ofNat n =>
    change cNormSq (u ^ n) = 1
    rw [cNormSq_pow, hu, one_pow]
  | negSucc n =>
    rw [zpow_negSucc]
    have hinv : (u ^ (n + 1))⁻¹ = star (u ^ (n + 1)) := by
      symm
      apply star_eq_inv_of_cNormSq_eq_1
      rw [cNormSq_pow, hu, one_pow]
    rw [hinv, cNormSq_star, cNormSq_pow, hu, one_pow]

private theorem abs_re_le_of_cNormSq_eq_1 {u : ℂ} (hu : cNormSq u = 1) : |u.re| ≤ 1 := by
  have hsq : u.re ^ 2 ≤ 1 ^ 2 := by
    dsimp [cNormSq] at hu
    nlinarith [sq_nonneg u.im]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))

private theorem abs_im_le_of_cNormSq_eq_1 {u : ℂ} (hu : cNormSq u = 1) : |u.im| ≤ 1 := by
  have hsq : u.im ^ 2 ≤ 1 ^ 2 := by
    dsimp [cNormSq] at hu
    nlinarith [sq_nonneg u.re]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))

/-- Existence of the real Tribonacci constant `τ ∈ (9 / 5, 37 / 20)` satisfying `τ³ = τ² + τ + 1`. -/
theorem exists_tribonacciConst :
    ∃ τ : ℝ, (9 / 5 : ℝ) < τ ∧ τ < (37 / 20 : ℝ) ∧ τ ^ 3 = τ ^ 2 + τ + 1 := by
  let f : ℝ → ℝ := fun x => x ^ 3 - x ^ 2 - x - 1
  have hf_cont : ContinuousOn f (Set.Icc (9 / 5 : ℝ) (37 / 20 : ℝ)) := by
    fun_prop
  have hlo : f (9 / 5 : ℝ) < 0 := by dsimp [f]; norm_num
  have hhi : 0 < f (37 / 20 : ℝ) := by dsimp [f]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f (9 / 5 : ℝ)) (f (37 / 20 : ℝ)) := ⟨hlo.le, hhi.le⟩
  obtain ⟨τ, ⟨h1, h2⟩, hτ0⟩ :=
    intermediate_value_Icc (by norm_num : (9 / 5 : ℝ) ≤ 37 / 20) hf_cont hmem
  have hne_lo : τ ≠ 9 / 5 := by
    intro heq; subst heq; linarith
  have hne_hi : τ ≠ 37 / 20 := by
    intro heq; subst heq; linarith
  refine ⟨τ, lt_of_le_of_ne h1 hne_lo.symm, lt_of_le_of_ne h2 hne_hi, ?_⟩
  dsimp [f] at hτ0
  linarith

/-- The dominant real root `τ ≈ 1.839286755` of `x³ - x² - x - 1 = 0`. -/
noncomputable def tribonacciConst : ℝ :=
  Classical.choose exists_tribonacciConst

theorem tribonacciConst_bounds :
    (9 / 5 : ℝ) < tribonacciConst ∧
    tribonacciConst < (37 / 20 : ℝ) ∧
    tribonacciConst ^ 3 = tribonacciConst ^ 2 + tribonacciConst + 1 :=
  Classical.choose_spec exists_tribonacciConst

/-- Square root `s = √τ ∈ (4 / 3, 7 / 5)` of the Tribonacci constant. -/
noncomputable def tribonacciSqrt : ℝ :=
  Real.sqrt tribonacciConst

/-- Auxiliary radical `v = √((τ - 1)² + 2) > 0`. -/
noncomputable def tribonacciRad : ℝ :=
  Real.sqrt ((tribonacciConst - 1) ^ 2 + 2)

theorem tribonacciSqrt_props :
    (4 / 3 : ℝ) < tribonacciSqrt ∧
    tribonacciSqrt < (7 / 5 : ℝ) ∧
    0 < tribonacciSqrt ∧
    tribonacciSqrt ^ 2 = tribonacciConst := by
  have hτ := tribonacciConst_bounds
  have hsq : tribonacciSqrt ^ 2 = tribonacciConst :=
    Real.sq_sqrt (by linarith)
  have hpos : 0 < tribonacciSqrt := Real.sqrt_pos.mpr (by linarith)
  refine ⟨?_, ?_, hpos, hsq⟩
  · nlinarith
  · nlinarith

theorem tribonacciRad_props :
    (3 / 2 : ℝ) < tribonacciRad ∧
    tribonacciRad < (7 / 4 : ℝ) ∧
    0 < tribonacciRad ∧
    tribonacciRad ^ 2 = (tribonacciConst - 1) ^ 2 + 2 := by
  have hτ := tribonacciConst_bounds
  have harg : 0 < (tribonacciConst - 1) ^ 2 + 2 := by positivity
  have hsq : tribonacciRad ^ 2 = (tribonacciConst - 1) ^ 2 + 2 :=
    Real.sq_sqrt harg.le
  have hpos : 0 < tribonacciRad := Real.sqrt_pos.mpr harg
  refine ⟨?_, ?_, hpos, hsq⟩
  · nlinarith
  · nlinarith

/-- Unit-circle complex eigenfactor `ζ = -√τ (τ - 1) / 2 + i √((τ - 1)² + 2) / 2` of the
Tribonacci companion matrix (`λ_2 = ζ / √τ`, `|ζ| = 1`). -/
noncomputable def tribonacciUnit : ℂ :=
  ⟨-tribonacciSqrt * (tribonacciConst - 1) / 2, tribonacciRad / 2⟩

theorem tribonacciUnit_cNormSq : cNormSq tribonacciUnit = 1 := by
  dsimp [cNormSq, tribonacciUnit]
  have hτ := tribonacciConst_bounds.2.2
  have hs := tribonacciSqrt_props.2.2.2
  have hv := tribonacciRad_props.2.2.2
  have halg :
      (-tribonacciSqrt * (tribonacciConst - 1) / 2) ^ 2 + (tribonacciRad / 2) ^ 2 =
      (tribonacciSqrt ^ 2 * (tribonacciConst - 1) ^ 2 + tribonacciRad ^ 2) / 4 := by ring
  rw [halg, hs, hv]
  linarith

/-- Minor complex root `λ_2 = ζ / √τ` of `x³ - x² - x - 1 = 0`. -/
noncomputable def tribonacciMinorRoot : ℂ :=
  tribonacciUnit / (tribonacciSqrt : ℂ)

theorem tribonacciMinorRoot_re_im :
    tribonacciMinorRoot.re = -(tribonacciConst - 1) / 2 ∧
    tribonacciMinorRoot.im = tribonacciRad / (2 * tribonacciSqrt) := by
  have hs_ne : tribonacciSqrt ≠ 0 := ne_of_gt tribonacciSqrt_props.2.2.1
  have hdef : tribonacciMinorRoot =
      ⟨-(tribonacciConst - 1) / 2, tribonacciRad / (2 * tribonacciSqrt)⟩ := by
    dsimp [tribonacciMinorRoot, tribonacciUnit]
    rw [div_eq_mul_inv,
      show ((tribonacciSqrt : ℝ) : ℂ)⁻¹ = (((tribonacciSqrt : ℝ)⁻¹ : ℝ) : ℂ) by simp]
    apply Complex.ext
    · simp [Complex.mul_re]; field_simp [hs_ne]; ring
    · simp [Complex.mul_im]; field_simp [hs_ne]
  rw [hdef]
  exact ⟨rfl, rfl⟩

theorem tribonacciMinorRoot_im_sq :
    tribonacciMinorRoot.im ^ 2 = ((tribonacciConst - 1) ^ 2 + 2) / (4 * tribonacciConst) := by
  rw [tribonacciMinorRoot_re_im.2, div_pow, mul_pow, tribonacciRad_props.2.2.2,
    tribonacciSqrt_props.2.2.2]
  norm_num

theorem tribonacciMinorRoot_cubic :
    tribonacciMinorRoot ^ 3 = tribonacciMinorRoot ^ 2 + tribonacciMinorRoot + 1 := by
  have hτ_pos : 0 < tribonacciConst := by linarith [tribonacciConst_bounds.1]
  have hτ_ne : tribonacciConst ≠ 0 := ne_of_gt hτ_pos
  have hτ_zero : tribonacciConst ^ 3 - tribonacciConst ^ 2 - tribonacciConst - 1 = 0 := by
    linarith [tribonacciConst_bounds.2.2]
  set a : ℝ := tribonacciMinorRoot.re
  set b : ℝ := tribonacciMinorRoot.im
  have ha : a = -(tribonacciConst - 1) / 2 := tribonacciMinorRoot_re_im.1
  have hb2 : b ^ 2 = ((tribonacciConst - 1) ^ 2 + 2) / (4 * tribonacciConst) :=
    tribonacciMinorRoot_im_sq
  have hpow2 : tribonacciMinorRoot ^ 2 = ⟨a ^ 2 - b ^ 2, 2 * a * b⟩ := by
    rw [sq]
    apply Complex.ext <;> simp [a, b, Complex.mul_re, Complex.mul_im] <;> ring
  have hpow3 : tribonacciMinorRoot ^ 3 = ⟨a ^ 3 - 3 * a * b ^ 2, 3 * a ^ 2 * b - b ^ 3⟩ := by
    rw [pow_succ, hpow2]
    apply Complex.ext <;> simp [a, b, Complex.mul_re, Complex.mul_im] <;> ring
  rw [hpow3, hpow2]
  apply Complex.ext
  · change a ^ 3 - 3 * a * b ^ 2 = (a ^ 2 - b ^ 2) + a + 1
    suffices hdiff : a ^ 3 - a ^ 2 - a - 1 + (1 - 3 * a) * b ^ 2 = 0 by linarith
    have hid :
        (-(tribonacciConst - 1) / 2) ^ 3 - (-(tribonacciConst - 1) / 2) ^ 2 -
          (-(tribonacciConst - 1) / 2) - 1 +
          (1 - 3 * (-(tribonacciConst - 1) / 2)) *
            (((tribonacciConst - 1) ^ 2 + 2) / (4 * tribonacciConst)) =
        (3 - tribonacciConst) *
          (tribonacciConst ^ 3 - tribonacciConst ^ 2 - tribonacciConst - 1) /
          (8 * tribonacciConst) := by
      field_simp [hτ_ne]; ring
    rw [ha, hb2, hid, hτ_zero, mul_zero, zero_div]
  · change 3 * a ^ 2 * b - b ^ 3 = 2 * a * b + b + 0
    have hfac : 3 * a ^ 2 * b - b ^ 3 - (2 * a * b + b) = b * (3 * a ^ 2 - b ^ 2 - 2 * a - 1) := by
      ring
    suffices hinner : 3 * a ^ 2 - b ^ 2 - 2 * a - 1 = 0 by
      have : 3 * a ^ 2 * b - b ^ 3 - (2 * a * b + b) = 0 := by rw [hfac, hinner, mul_zero]
      linarith
    have hid :
        3 * (-(tribonacciConst - 1) / 2) ^ 2 -
          (((tribonacciConst - 1) ^ 2 + 2) / (4 * tribonacciConst)) -
          2 * (-(tribonacciConst - 1) / 2) - 1 =
        3 * (tribonacciConst ^ 3 - tribonacciConst ^ 2 - tribonacciConst - 1) /
          (4 * tribonacciConst) := by
      field_simp [hτ_ne]; ring
    rw [ha, hb2, hid, hτ_zero, mul_zero, zero_div]

/-- Explicit all-`m` exponential sandwich `(1 / 4) τ^m ≤ T_m ≤ (3 / 5) τ^m` for `m ≥ 1`. -/
theorem tribonacciFwd_exp_sandwich {m : ℕ} (hm : 1 ≤ m) :
    (1 / 4 : ℝ) * tribonacciConst ^ m ≤ (tribonacciFwd m : ℝ) ∧
    (tribonacciFwd m : ℝ) ≤ (3 / 5 : ℝ) * tribonacciConst ^ m := by
  have hτ_lo := tribonacciConst_bounds.1
  have hτ_hi := tribonacciConst_bounds.2.1
  have hτ_cub := tribonacciConst_bounds.2.2
  have htriple : ∀ k : ℕ,
      ((1 / 4 : ℝ) * tribonacciConst ^ (k + 1) ≤ (tribonacciFwd (k + 1) : ℝ) ∧
        (tribonacciFwd (k + 1) : ℝ) ≤ (3 / 5 : ℝ) * tribonacciConst ^ (k + 1)) ∧
      ((1 / 4 : ℝ) * tribonacciConst ^ (k + 2) ≤ (tribonacciFwd (k + 2) : ℝ) ∧
        (tribonacciFwd (k + 2) : ℝ) ≤ (3 / 5 : ℝ) * tribonacciConst ^ (k + 2)) ∧
      ((1 / 4 : ℝ) * tribonacciConst ^ (k + 3) ≤ (tribonacciFwd (k + 3) : ℝ) ∧
        (tribonacciFwd (k + 3) : ℝ) ≤ (3 / 5 : ℝ) * tribonacciConst ^ (k + 3)) := by
    intro k
    induction k with
    | zero =>
      dsimp [tribonacciFwd]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; nlinarith
      · norm_num; nlinarith
      · norm_num; nlinarith [sq_nonneg (tribonacciConst - 9 / 5)]
      · norm_num; nlinarith [sq_nonneg (37 / 20 - tribonacciConst)]
    | succ t ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have hrec : tribonacciFwd (t + 1 + 3) =
          tribonacciFwd (t + 3) + tribonacciFwd (t + 2) + tribonacciFwd (t + 1) := rfl
      have hpow :
          tribonacciConst ^ (t + 1 + 3) =
          tribonacciConst ^ (t + 3) + tribonacciConst ^ (t + 2) + tribonacciConst ^ (t + 1) := by
        have : tribonacciConst ^ (t + 1 + 3) = tribonacciConst ^ (t + 1) * tribonacciConst ^ 3 := by
          ring
        rw [this, hτ_cub]
        ring
      rw [hrec, hpow]
      push_cast
      constructor <;> linarith [ih.1.1, ih.1.2, ih.2.1.1, ih.2.1.2, ih.2.2.1, ih.2.2.2]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  exact (htriple k).1

theorem tribonacciMinorRoot_ne_zero : tribonacciMinorRoot ≠ 0 := by
  have hs_ne : (tribonacciSqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt tribonacciSqrt_props.2.2.1)
  have hu_ne : tribonacciUnit ≠ 0 :=
    ne_zero_of_cNormSq_pos (by rw [tribonacciUnit_cNormSq]; norm_num)
  exact div_ne_zero hu_ne hs_ne

theorem tribonacciMinorRoot_inv_eq :
    tribonacciMinorRoot⁻¹ = (tribonacciSqrt : ℂ) * star tribonacciUnit := by
  have hs_ne : (tribonacciSqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt tribonacciSqrt_props.2.2.1)
  have hmul : tribonacciMinorRoot * ((tribonacciSqrt : ℂ) * star tribonacciUnit) = 1 := by
    rw [show tribonacciMinorRoot = tribonacciUnit / (tribonacciSqrt : ℂ) from rfl]
    have h1 : (tribonacciUnit / (tribonacciSqrt : ℂ)) * ((tribonacciSqrt : ℂ) * star tribonacciUnit) =
        ((tribonacciUnit / (tribonacciSqrt : ℂ)) * (tribonacciSqrt : ℂ)) * star tribonacciUnit := by
      ring
    rw [h1, div_mul_cancel₀ _ hs_ne, mul_star_eq_cNormSq, tribonacciUnit_cNormSq,
      Complex.ofReal_one]
  exact mul_left_cancel₀ tribonacciMinorRoot_ne_zero
    ((mul_inv_cancel₀ tribonacciMinorRoot_ne_zero).trans hmul.symm)

theorem tribonacciMinorRoot_inv_cubic :
    (tribonacciMinorRoot⁻¹) ^ 3 =
      -(tribonacciMinorRoot⁻¹) ^ 2 - tribonacciMinorRoot⁻¹ + 1 := by
  have hne : tribonacciMinorRoot ^ 3 ≠ 0 := pow_ne_zero 3 tribonacciMinorRoot_ne_zero
  apply mul_left_cancel₀ hne
  have h1 : tribonacciMinorRoot ^ 3 * (tribonacciMinorRoot⁻¹) ^ 3 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ tribonacciMinorRoot_ne_zero, one_pow]
  have h2 : tribonacciMinorRoot ^ 3 * (tribonacciMinorRoot⁻¹) ^ 2 = tribonacciMinorRoot := by
    calc tribonacciMinorRoot ^ 3 * (tribonacciMinorRoot⁻¹) ^ 2
        = tribonacciMinorRoot * (tribonacciMinorRoot ^ 2 * (tribonacciMinorRoot⁻¹) ^ 2) := by ring
      _ = tribonacciMinorRoot * 1 := by
          rw [← mul_pow, mul_inv_cancel₀ tribonacciMinorRoot_ne_zero, one_pow]
      _ = tribonacciMinorRoot := mul_one _
  have h3 : tribonacciMinorRoot ^ 3 * tribonacciMinorRoot⁻¹ = tribonacciMinorRoot ^ 2 := by
    calc tribonacciMinorRoot ^ 3 * tribonacciMinorRoot⁻¹
        = tribonacciMinorRoot ^ 2 * (tribonacciMinorRoot * tribonacciMinorRoot⁻¹) := by ring
      _ = tribonacciMinorRoot ^ 2 * 1 := by
          rw [mul_inv_cancel₀ tribonacciMinorRoot_ne_zero]
      _ = tribonacciMinorRoot ^ 2 := mul_one _
  calc tribonacciMinorRoot ^ 3 * (tribonacciMinorRoot⁻¹) ^ 3
      = 1 := h1
    _ = -tribonacciMinorRoot - tribonacciMinorRoot ^ 2 + tribonacciMinorRoot ^ 3 := by
        rw [tribonacciMinorRoot_cubic]; ring
    _ = -(tribonacciMinorRoot ^ 3 * (tribonacciMinorRoot⁻¹) ^ 2) -
          (tribonacciMinorRoot ^ 3 * tribonacciMinorRoot⁻¹) +
          tribonacciMinorRoot ^ 3 * 1 := by
        rw [h2, h3, mul_one]
    _ = tribonacciMinorRoot ^ 3 *
          (-(tribonacciMinorRoot⁻¹) ^ 2 - tribonacciMinorRoot⁻¹ + 1) := by ring

private theorem complex_ofReal_mul_re (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp

private theorem tribonacciMinorRoot_pow_re (d : ℕ) :
    (tribonacciMinorRoot ^ d).re = tribonacciSqrt⁻¹ ^ d * (tribonacciUnit ^ d).re := by
  dsimp [tribonacciMinorRoot]
  have hcast : (((tribonacciSqrt : ℂ) ^ d)⁻¹) = (((tribonacciSqrt⁻¹ ^ d : ℝ) : ℂ)) := by
    push_cast; rw [inv_pow]
  rw [div_pow, div_eq_mul_inv, mul_comm (tribonacciUnit ^ d), hcast, complex_ofReal_mul_re]

private theorem tribonacciMinorRoot_inv_pow_re (d : ℕ) :
    ((tribonacciMinorRoot⁻¹) ^ d).re = tribonacciSqrt ^ d * (tribonacciUnit ^ d).re := by
  rw [tribonacciMinorRoot_inv_eq, mul_pow]
  have hcast : (tribonacciSqrt : ℂ) ^ d = ((tribonacciSqrt ^ d : ℝ) : ℂ) := by push_cast; rfl
  have hstar : (star tribonacciUnit) ^ d = star (tribonacciUnit ^ d) := (star_pow _ _).symm
  rw [hcast, hstar, complex_ofReal_mul_re]
  have hre : (star (tribonacciUnit ^ d)).re = (tribonacciUnit ^ d).re := rfl
  rw [hre]

/-- **Exact Spectral Formula for `P_d = tr(M^d)`**:
`(tribonacciTrace d : ℝ) = τ^d + 2 (√τ)^{-d} Re(ζ^d)` for all `d : ℕ`. -/
theorem tribonacciTrace_real (d : ℕ) :
    (tribonacciTrace d : ℝ) =
      tribonacciConst ^ d + 2 * tribonacciSqrt⁻¹ ^ d * (tribonacciUnit ^ d).re := by
  suffices h : ∀ n : ℕ,
      (tribonacciTrace n : ℝ) = tribonacciConst ^ n + 2 * (tribonacciMinorRoot ^ n).re ∧
      (tribonacciTrace (n + 1) : ℝ) =
        tribonacciConst ^ (n + 1) + 2 * (tribonacciMinorRoot ^ (n + 1)).re ∧
      (tribonacciTrace (n + 2) : ℝ) =
        tribonacciConst ^ (n + 2) + 2 * (tribonacciMinorRoot ^ (n + 2)).re by
    rw [(h d).1, tribonacciMinorRoot_pow_re]
    ring
  have hτ_pos : 0 < tribonacciConst := by linarith [tribonacciConst_bounds.1]
  have hτ_ne : tribonacciConst ≠ 0 := ne_of_gt hτ_pos
  have hτ_cub := tribonacciConst_bounds.2.2
  have hτ_zero : tribonacciConst ^ 3 - tribonacciConst ^ 2 - tribonacciConst - 1 = 0 := by
    linarith
  intro n
  induction n with
  | zero =>
    dsimp [tribonacciTrace]
    refine ⟨by simp; norm_num, ?_, ?_⟩
    · simp [tribonacciMinorRoot_re_im.1]; ring
    · have hsq_re : (tribonacciMinorRoot ^ 2).re =
          tribonacciMinorRoot.re ^ 2 - tribonacciMinorRoot.im ^ 2 := by
        rw [sq]; simp [Complex.mul_re]; ring
      rw [hsq_re, tribonacciMinorRoot_re_im.1, tribonacciMinorRoot_im_sq]
      push_cast
      suffices hd : tribonacciConst ^ 2 +
          2 * ((-(tribonacciConst - 1) / 2) ^ 2 -
            ((tribonacciConst - 1) ^ 2 + 2) / (4 * tribonacciConst)) - 3 = 0 by linarith
      have hid :
          tribonacciConst ^ 2 +
            2 * ((-(tribonacciConst - 1) / 2) ^ 2 -
              ((tribonacciConst - 1) ^ 2 + 2) / (4 * tribonacciConst)) - 3 =
          3 * (tribonacciConst ^ 3 - tribonacciConst ^ 2 - tribonacciConst - 1) /
            (2 * tribonacciConst) := by
        field_simp [hτ_ne]; ring
      rw [hid, hτ_zero, mul_zero, zero_div]
  | succ t ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    have hrec : tribonacciTrace (t + 1 + 2) =
        tribonacciTrace (t + 2) + tribonacciTrace (t + 1) + tribonacciTrace t := rfl
    have hpow_τ : tribonacciConst ^ (t + 1 + 2) =
        tribonacciConst ^ (t + 2) + tribonacciConst ^ (t + 1) + tribonacciConst ^ t := by
      have : tribonacciConst ^ (t + 1 + 2) = tribonacciConst ^ t * tribonacciConst ^ 3 := by ring
      rw [this, hτ_cub]; ring
    have hpow_lam : tribonacciMinorRoot ^ (t + 1 + 2) =
        tribonacciMinorRoot ^ (t + 2) + tribonacciMinorRoot ^ (t + 1) + tribonacciMinorRoot ^ t := by
      have : tribonacciMinorRoot ^ (t + 1 + 2) =
          tribonacciMinorRoot ^ t * tribonacciMinorRoot ^ 3 := by ring
      rw [this, tribonacciMinorRoot_cubic]; ring
    rw [hrec]
    push_cast
    rw [ih.2.2, ih.2.1, ih.1, hpow_τ, hpow_lam, Complex.add_re, Complex.add_re]
    ring

/-- **Exact Spectral Formula for `S_d = tr(M^{-d})` (`tribonacciSymTrace`)**:
`(tribonacciSymTrace d : ℝ) = τ^{-d} + 2 (√τ)^d Re(ζ^d)` for all `d : ℕ`. -/
theorem tribonacciSymTrace_real (d : ℕ) :
    (tribonacciSymTrace d : ℝ) =
      tribonacciConst⁻¹ ^ d + 2 * tribonacciSqrt ^ d * (tribonacciUnit ^ d).re := by
  suffices h : ∀ n : ℕ,
      (tribonacciSymTrace n : ℝ) =
        tribonacciConst⁻¹ ^ n + 2 * ((tribonacciMinorRoot⁻¹) ^ n).re ∧
      (tribonacciSymTrace (n + 1) : ℝ) =
        tribonacciConst⁻¹ ^ (n + 1) + 2 * ((tribonacciMinorRoot⁻¹) ^ (n + 1)).re ∧
      (tribonacciSymTrace (n + 2) : ℝ) =
        tribonacciConst⁻¹ ^ (n + 2) + 2 * ((tribonacciMinorRoot⁻¹) ^ (n + 2)).re by
    rw [(h d).1, tribonacciMinorRoot_inv_pow_re]
    ring
  have hτ_pos : 0 < tribonacciConst := by linarith [tribonacciConst_bounds.1]
  have hτ_ne : tribonacciConst ≠ 0 := ne_of_gt hτ_pos
  have hτ_cub := tribonacciConst_bounds.2.2
  have hτ_zero : tribonacciConst ^ 3 - tribonacciConst ^ 2 - tribonacciConst - 1 = 0 := by
    linarith
  have hτ_inv_cub : (tribonacciConst⁻¹) ^ 3 =
      -(tribonacciConst⁻¹) ^ 2 - tribonacciConst⁻¹ + 1 := by
    field_simp [hτ_ne]
    linarith
  intro n
  induction n with
  | zero =>
    dsimp [tribonacciSymTrace]
    refine ⟨by simp; norm_num, ?_, ?_⟩
    · rw [tribonacciMinorRoot_inv_pow_re 1, pow_one, pow_one, pow_one]
      dsimp [tribonacciUnit]
      push_cast
      have hs := tribonacciSqrt_props.2.2.2
      suffices hd : tribonacciConst⁻¹ +
          2 * (tribonacciSqrt * (-tribonacciSqrt * (tribonacciConst - 1) / 2)) + 1 = 0 by
        linarith
      have hmul : 2 * (tribonacciSqrt * (-tribonacciSqrt * (tribonacciConst - 1) / 2)) =
          -tribonacciSqrt ^ 2 * (tribonacciConst - 1) := by ring
      rw [hmul, hs]
      field_simp [hτ_ne]
      linarith
    · rw [tribonacciMinorRoot_inv_pow_re 2, tribonacciSqrt_props.2.2.2]
      have hzeta2_re : (tribonacciUnit ^ 2).re = 2 * tribonacciUnit.re ^ 2 - 1 := by
        have hnorm := tribonacciUnit_cNormSq
        dsimp [cNormSq] at hnorm
        rw [sq]
        change tribonacciUnit.re * tribonacciUnit.re - tribonacciUnit.im * tribonacciUnit.im = _
        linarith
      rw [hzeta2_re]
      have hre_sq : tribonacciUnit.re ^ 2 =
          tribonacciConst * (tribonacciConst - 1) ^ 2 / 4 := by
        dsimp [tribonacciUnit]
        have hs := tribonacciSqrt_props.2.2.2
        calc (-tribonacciSqrt * (tribonacciConst - 1) / 2) ^ 2
            = tribonacciSqrt ^ 2 * (tribonacciConst - 1) ^ 2 / 4 := by ring
          _ = tribonacciConst * (tribonacciConst - 1) ^ 2 / 4 := by rw [hs]
      rw [hre_sq]
      push_cast
      suffices hd : tribonacciConst⁻¹ ^ 2 +
          2 * (tribonacciConst * (2 * (tribonacciConst * (tribonacciConst - 1) ^ 2 / 4) - 1)) +
          1 = 0 by linarith
      have hid :
          tribonacciConst⁻¹ ^ 2 +
            2 * (tribonacciConst * (2 * (tribonacciConst * (tribonacciConst - 1) ^ 2 / 4) - 1)) +
            1 =
          (tribonacciConst ^ 3 - tribonacciConst ^ 2 + tribonacciConst - 1) *
            (tribonacciConst ^ 3 - tribonacciConst ^ 2 - tribonacciConst - 1) /
            tribonacciConst ^ 2 := by
        field_simp [hτ_ne]; ring
      rw [hid, hτ_zero, mul_zero, zero_div]
  | succ t ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    have hrec : tribonacciSymTrace (t + 1 + 2) =
        -tribonacciSymTrace (t + 2) - tribonacciSymTrace (t + 1) + tribonacciSymTrace t := rfl
    have hpow_τ : tribonacciConst⁻¹ ^ (t + 1 + 2) =
        -tribonacciConst⁻¹ ^ (t + 2) - tribonacciConst⁻¹ ^ (t + 1) + tribonacciConst⁻¹ ^ t := by
      have : tribonacciConst⁻¹ ^ (t + 1 + 2) =
          tribonacciConst⁻¹ ^ t * (tribonacciConst⁻¹) ^ 3 := by ring
      rw [this, hτ_inv_cub]; ring
    have hpow_lam : (tribonacciMinorRoot⁻¹) ^ (t + 1 + 2) =
        -(tribonacciMinorRoot⁻¹) ^ (t + 2) - (tribonacciMinorRoot⁻¹) ^ (t + 1) +
          (tribonacciMinorRoot⁻¹) ^ t := by
      have : (tribonacciMinorRoot⁻¹) ^ (t + 1 + 2) =
          (tribonacciMinorRoot⁻¹) ^ t * (tribonacciMinorRoot⁻¹) ^ 3 := by ring
      rw [this, tribonacciMinorRoot_inv_cubic]; ring
    rw [hrec]
    push_cast
    rw [ih.2.2, ih.2.1, ih.1, hpow_τ, hpow_lam]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re]
    ring

/-- Leading Binet coefficient `c_1 = (5 τ² - 3 τ - 4) / 22 ∈ (3 / 10, 2 / 5)` for `T(z)`. -/
noncomputable def tribonacciMainCoeff : ℝ :=
  (5 * tribonacciConst ^ 2 - 3 * tribonacciConst - 4) / 22

/-- Complex oscillatory Binet coefficient `c_2` for `T(z)` (`Re(c_2) = -c_1 / 2 ≠ 0`). -/
noncomputable def tribonacciOscCoeff : ℂ :=
  ⟨-tribonacciMainCoeff / 2,
   ((tribonacciConst ^ 2 + 6 * tribonacciConst - 25) / 44) * tribonacciSqrt / tribonacciRad⟩

theorem tribonacciMainCoeff_bounds :
    (3 / 10 : ℝ) < tribonacciMainCoeff ∧ tribonacciMainCoeff < (2 / 5 : ℝ) := by
  have hτ := tribonacciConst_bounds
  dsimp [tribonacciMainCoeff]
  constructor <;> nlinarith

theorem tribonacciOscCoeff_ne_zero : tribonacciOscCoeff ≠ 0 := by
  intro h0
  have hre : tribonacciOscCoeff.re = 0 := by rw [h0]; rfl
  dsimp [tribonacciOscCoeff] at hre
  linarith [tribonacciMainCoeff_bounds.1]

theorem tribonacciOscCoeff_cNormSq_lt : cNormSq tribonacciOscCoeff < 1 / 4 := by
  dsimp [cNormSq, tribonacciOscCoeff]
  have hc1 := tribonacciMainCoeff_bounds
  have hτ := tribonacciConst_bounds
  have hs := tribonacciSqrt_props.2.2.2
  have hv := tribonacciRad_props.2.2.2
  have hv_pos := tribonacciRad_props.2.2.1
  have hv_ne : tribonacciRad ≠ 0 := ne_of_gt hv_pos
  have him_sq :
      (((tribonacciConst ^ 2 + 6 * tribonacciConst - 25) / 44) *
        tribonacciSqrt / tribonacciRad) ^ 2 =
      (tribonacciConst ^ 2 + 6 * tribonacciConst - 25) ^ 2 * tribonacciConst /
        (1936 * ((tribonacciConst - 1) ^ 2 + 2)) := by
    field_simp [hv_ne]
    rw [hs, hv]
    ring
  rw [him_sq]
  have hre_lt : (-tribonacciMainCoeff / 2) ^ 2 < (1 / 20 : ℝ) := by nlinarith
  have him_lt :
      (tribonacciConst ^ 2 + 6 * tribonacciConst - 25) ^ 2 * tribonacciConst /
        (1936 * ((tribonacciConst - 1) ^ 2 + 2)) < (1 / 5 : ℝ) := by
    have hden_pos : 0 < 1936 * ((tribonacciConst - 1) ^ 2 + 2) := by positivity
    rw [div_lt_iff₀ hden_pos]
    -- On (9/5, 37/20), τ² + 6τ - 25 ∈ (-10.96, -10.48), so square < 121 and numerator < 121 * 1.85 < 224 < (1/5) * 1936 * 2.64 = 1022
    have h1 : -11 < tribonacciConst ^ 2 + 6 * tribonacciConst - 25 := by nlinarith
    have h2 : tribonacciConst ^ 2 + 6 * tribonacciConst - 25 < 0 := by nlinarith
    have h3 : (tribonacciConst ^ 2 + 6 * tribonacciConst - 25) ^ 2 < 121 := by nlinarith
    have h4 : 2 ≤ (tribonacciConst - 1) ^ 2 + 2 := by
      nlinarith [sq_nonneg (tribonacciConst - 1)]
    nlinarith
  linarith

private theorem abs_re_osc_mul_unit_le {u : ℂ} (hu : cNormSq u = 1) :
    2 * |(tribonacciOscCoeff * u).re| ≤ 1 := by
  have hnorm : cNormSq (tribonacciOscCoeff * u) < 1 / 4 := by
    rw [cNormSq_mul, hu, mul_one]
    exact tribonacciOscCoeff_cNormSq_lt
  have hsq : (tribonacciOscCoeff * u).re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    dsimp [cNormSq] at hnorm
    nlinarith [sq_nonneg (tribonacciOscCoeff * u).im]
  have habs : |(tribonacciOscCoeff * u).re| ≤ 1 / 2 :=
    abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
  linarith

private theorem tribonacciMinorRoot_zpow (z : ℤ) :
    tribonacciMinorRoot ^ z =
      ((tribonacciSqrt ^ (-z) : ℝ) : ℂ) * tribonacciUnit ^ z := by
  have hs_ne : tribonacciSqrt ≠ 0 := ne_of_gt tribonacciSqrt_props.2.2.1
  dsimp [tribonacciMinorRoot]
  rw [div_zpow, zpow_neg]
  have hcast : ((tribonacciSqrt : ℂ) ^ z)⁻¹ = (((tribonacciSqrt ^ z)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [div_eq_mul_inv, mul_comm, hcast]

/-- **All-Index Two-Sided Binet Formula for `tribonacciInt z` (`z ∈ ℤ`)**:
`(tribonacciInt z : ℝ) = c_1 τ^z + 2 (√τ)^{-z} Re(c_2 ζ^z)` for every integer `z : ℤ`. -/
theorem tribonacciInt_real (z : ℤ) :
    (tribonacciInt z : ℝ) =
      tribonacciMainCoeff * tribonacciConst ^ z +
        2 * tribonacciSqrt ^ (-z) * (tribonacciOscCoeff * tribonacciUnit ^ z).re := by
  let B : ℤ → ℝ := fun w =>
    tribonacciMainCoeff * tribonacciConst ^ w +
      2 * (tribonacciOscCoeff * tribonacciMinorRoot ^ w).re
  suffices hB : ∀ w : ℤ, (tribonacciInt w : ℝ) = B w by
    rw [hB z]
    dsimp [B]
    rw [tribonacciMinorRoot_zpow z]
    have hmul : tribonacciOscCoeff * (((tribonacciSqrt ^ (-z) : ℝ) : ℂ) * tribonacciUnit ^ z) =
        ((tribonacciSqrt ^ (-z) : ℝ) : ℂ) * (tribonacciOscCoeff * tribonacciUnit ^ z) := by ring
    rw [hmul, complex_ofReal_mul_re]
    ring
  have hτ_pos : 0 < tribonacciConst := by linarith [tribonacciConst_bounds.1]
  have hτ_ne : tribonacciConst ≠ 0 := ne_of_gt hτ_pos
  have hτ_cub := tribonacciConst_bounds.2.2
  have hτ_zero : tribonacciConst ^ 3 - tribonacciConst ^ 2 - tribonacciConst - 1 = 0 := by
    linarith
  have hs_ne : tribonacciSqrt ≠ 0 := ne_of_gt tribonacciSqrt_props.2.2.1
  have hv_ne : tribonacciRad ≠ 0 := ne_of_gt tribonacciRad_props.2.2.1
  have hB_rec : ∀ w : ℤ, B (w + 3) = B (w + 2) + B (w + 1) + B w := by
    intro w
    dsimp [B]
    have hτw : tribonacciConst ^ (w + 3) =
        tribonacciConst ^ (w + 2) + tribonacciConst ^ (w + 1) + tribonacciConst ^ w := by
      rw [zpow_add₀ hτ_ne w 3, zpow_add₀ hτ_ne w 2, zpow_add₀ hτ_ne w 1]
      have hc3 : tribonacciConst ^ (3 : ℤ) = tribonacciConst ^ (3 : ℕ) := rfl
      have hc2 : tribonacciConst ^ (2 : ℤ) = tribonacciConst ^ (2 : ℕ) := rfl
      rw [hc3, hc2, zpow_one, hτ_cub]; ring
    have hlamw : tribonacciMinorRoot ^ (w + 3) =
        tribonacciMinorRoot ^ (w + 2) + tribonacciMinorRoot ^ (w + 1) +
          tribonacciMinorRoot ^ w := by
      rw [zpow_add₀ tribonacciMinorRoot_ne_zero w 3,
          zpow_add₀ tribonacciMinorRoot_ne_zero w 2,
          zpow_add₀ tribonacciMinorRoot_ne_zero w 1]
      have hm3 : tribonacciMinorRoot ^ (3 : ℤ) = tribonacciMinorRoot ^ (3 : ℕ) := rfl
      have hm2 : tribonacciMinorRoot ^ (2 : ℤ) = tribonacciMinorRoot ^ (2 : ℕ) := rfl
      rw [hm3, hm2, zpow_one, tribonacciMinorRoot_cubic]; ring
    have hosc : (tribonacciOscCoeff * tribonacciMinorRoot ^ (w + 3)).re =
        (tribonacciOscCoeff * tribonacciMinorRoot ^ (w + 2)).re +
          (tribonacciOscCoeff * tribonacciMinorRoot ^ (w + 1)).re +
          (tribonacciOscCoeff * tribonacciMinorRoot ^ w).re := by
      rw [hlamw, mul_add, mul_add, Complex.add_re, Complex.add_re]
    rw [hτw, hosc]
    ring
  have h0 : (tribonacciInt 0 : ℝ) = B 0 := by
    dsimp [B, tribonacciInt, tribonacciFwd, tribonacciOscCoeff]
    simp; ring
  have hc2im_lamim :
      tribonacciOscCoeff.im * tribonacciMinorRoot.im =
      (tribonacciConst ^ 2 + 6 * tribonacciConst - 25) / 88 := by
    dsimp [tribonacciOscCoeff]
    rw [tribonacciMinorRoot_re_im.2]
    field_simp [hs_ne, hv_ne]
    ring
  have h1 : (tribonacciInt 1 : ℝ) = B 1 := by
    have ht1_eq : tribonacciInt 1 = 1 := rfl
    rw [ht1_eq, Int.cast_one]
    dsimp [B]
    rw [zpow_one, zpow_one]
    have hre : (tribonacciOscCoeff * tribonacciMinorRoot).re =
        (-tribonacciMainCoeff / 2) * (-(tribonacciConst - 1) / 2) -
          (tribonacciConst ^ 2 + 6 * tribonacciConst - 25) / 88 := by
      change tribonacciOscCoeff.re * tribonacciMinorRoot.re -
        tribonacciOscCoeff.im * tribonacciMinorRoot.im = _
      rw [hc2im_lamim, tribonacciMinorRoot_re_im.1]
      rfl
    rw [hre]
    dsimp [tribonacciMainCoeff]
    suffices hd :
        ((5 * tribonacciConst ^ 2 - 3 * tribonacciConst - 4) / 22) * tribonacciConst +
          2 * ((-((5 * tribonacciConst ^ 2 - 3 * tribonacciConst - 4) / 22) / 2) *
            (-(tribonacciConst - 1) / 2) -
            (tribonacciConst ^ 2 + 6 * tribonacciConst - 25) / 88) - 1 = 0 by linarith
    have hid :
        ((5 * tribonacciConst ^ 2 - 3 * tribonacciConst - 4) / 22) * tribonacciConst +
          2 * ((-((5 * tribonacciConst ^ 2 - 3 * tribonacciConst - 4) / 22) / 2) *
            (-(tribonacciConst - 1) / 2) -
            (tribonacciConst ^ 2 + 6 * tribonacciConst - 25) / 88) - 1 =
        15 * (tribonacciConst ^ 3 - tribonacciConst ^ 2 - tribonacciConst - 1) / 44 := by ring
    rw [hid, hτ_zero, mul_zero, zero_div]
  have h2 : (tribonacciInt 2 : ℝ) = B 2 := by
    have ht2_eq : tribonacciInt 2 = 1 := rfl
    rw [ht2_eq, Int.cast_one]
    dsimp [B]
    have hzp2_r : tribonacciConst ^ (2 : ℤ) = tribonacciConst ^ 2 := rfl
    have hzp2_c : tribonacciMinorRoot ^ (2 : ℤ) = tribonacciMinorRoot ^ 2 := rfl
    rw [hzp2_r, hzp2_c]
    have hre2 : (tribonacciOscCoeff * tribonacciMinorRoot ^ 2).re =
        (-tribonacciMainCoeff / 2) *
          ((-(tribonacciConst - 1) / 2) ^ 2 -
            ((tribonacciConst - 1) ^ 2 + 2) / (4 * tribonacciConst)) -
        2 * (-(tribonacciConst - 1) / 2) *
          ((tribonacciConst ^ 2 + 6 * tribonacciConst - 25) / 88) := by
      have hsq : tribonacciMinorRoot ^ 2 =
          ⟨tribonacciMinorRoot.re ^ 2 - tribonacciMinorRoot.im ^ 2,
           2 * tribonacciMinorRoot.re * tribonacciMinorRoot.im⟩ := by
        rw [sq]; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
      rw [hsq]
      change tribonacciOscCoeff.re *
          (tribonacciMinorRoot.re ^ 2 - tribonacciMinorRoot.im ^ 2) -
        tribonacciOscCoeff.im * (2 * tribonacciMinorRoot.re * tribonacciMinorRoot.im) = _
      have him_assoc :
          tribonacciOscCoeff.im * (2 * tribonacciMinorRoot.re * tribonacciMinorRoot.im) =
          2 * tribonacciMinorRoot.re * (tribonacciOscCoeff.im * tribonacciMinorRoot.im) := by ring
      rw [him_assoc, hc2im_lamim, tribonacciMinorRoot_re_im.1, tribonacciMinorRoot_im_sq]
      rfl
    rw [hre2]
    dsimp [tribonacciMainCoeff]
    suffices hd :
        ((5 * tribonacciConst ^ 2 - 3 * tribonacciConst - 4) / 22) * tribonacciConst ^ 2 +
          2 * ((-((5 * tribonacciConst ^ 2 - 3 * tribonacciConst - 4) / 22) / 2) *
            ((-(tribonacciConst - 1) / 2) ^ 2 -
              ((tribonacciConst - 1) ^ 2 + 2) / (4 * tribonacciConst)) -
            2 * (-(tribonacciConst - 1) / 2) *
              ((tribonacciConst ^ 2 + 6 * tribonacciConst - 25) / 88)) - 1 = 0 by linarith
    have hid :
        ((5 * tribonacciConst ^ 2 - 3 * tribonacciConst - 4) / 22) * tribonacciConst ^ 2 +
          2 * ((-((5 * tribonacciConst ^ 2 - 3 * tribonacciConst - 4) / 22) / 2) *
            ((-(tribonacciConst - 1) / 2) ^ 2 -
              ((tribonacciConst - 1) ^ 2 + 2) / (4 * tribonacciConst)) -
            2 * (-(tribonacciConst - 1) / 2) *
              ((tribonacciConst ^ 2 + 6 * tribonacciConst - 25) / 88)) - 1 =
        (15 * tribonacciConst ^ 2 + 23 * tribonacciConst + 12) *
          (tribonacciConst ^ 3 - tribonacciConst ^ 2 - tribonacciConst - 1) /
          (88 * tribonacciConst) := by
      field_simp [hτ_ne]; ring
    rw [hid, hτ_zero, mul_zero, zero_div]
  have hfwd : ∀ n : ℕ,
      (tribonacciInt (n : ℤ) : ℝ) = B (n : ℤ) ∧
      (tribonacciInt ((n : ℤ) + 1) : ℝ) = B ((n : ℤ) + 1) ∧
      (tribonacciInt ((n : ℤ) + 2) : ℝ) = B ((n : ℤ) + 2) := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1, h2⟩
    | succ t ih =>
      have ht1 : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by push_cast; rfl
      have ht2 : ((t + 1 : ℕ) : ℤ) + 1 = (t : ℤ) + 2 := by push_cast; ring
      have ht3 : ((t + 1 : ℕ) : ℤ) + 2 = (t : ℤ) + 3 := by push_cast; ring
      rw [ht3, ht2, ht1]
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have hT := tribonacciInt_recurrence (t : ℤ)
      have hT_r : (tribonacciInt ((t : ℤ) + 3) : ℝ) =
          (tribonacciInt ((t : ℤ) + 2) : ℝ) + (tribonacciInt ((t : ℤ) + 1) : ℝ) +
            (tribonacciInt (t : ℤ) : ℝ) := by exact_mod_cast hT
      rw [hT_r, ih.2.2, ih.2.1, ih.1, hB_rec]
  have hbwd : ∀ m : ℕ,
      (tribonacciInt (-(m : ℤ)) : ℝ) = B (-(m : ℤ)) ∧
      (tribonacciInt (-(m : ℤ) + 1) : ℝ) = B (-(m : ℤ) + 1) ∧
      (tribonacciInt (-(m : ℤ) + 2) : ℝ) = B (-(m : ℤ) + 2) := by
    intro m
    induction m with
    | zero => simpa using ⟨h0, h1, h2⟩
    | succ t ih =>
      have hm0 : -((t + 1 : ℕ) : ℤ) = -((t : ℤ) + 1) := by push_cast; ring
      have hm1 : -((t + 1 : ℕ) : ℤ) + 1 = -(t : ℤ) := by push_cast; ring
      have hm2 : -((t + 1 : ℕ) : ℤ) + 2 = -(t : ℤ) + 1 := by push_cast; ring
      rw [hm1, hm2]
      refine ⟨?_, ih.1, ih.2.1⟩
      have hw3 : -((t + 1 : ℕ) : ℤ) + 3 = -(t : ℤ) + 2 := by push_cast; ring
      have hw2 : -((t + 1 : ℕ) : ℤ) + 2 = -(t : ℤ) + 1 := by push_cast; ring
      have hw1 : -((t + 1 : ℕ) : ℤ) + 1 = -(t : ℤ) := by push_cast; ring
      have hT := tribonacciInt_recurrence (-((t + 1 : ℕ) : ℤ))
      have hT_r : (tribonacciInt (-((t + 1 : ℕ) : ℤ) + 3) : ℝ) =
          (tribonacciInt (-((t + 1 : ℕ) : ℤ) + 2) : ℝ) +
            (tribonacciInt (-((t + 1 : ℕ) : ℤ) + 1) : ℝ) +
            (tribonacciInt (-((t + 1 : ℕ) : ℤ)) : ℝ) := by exact_mod_cast hT
      have hBr := hB_rec (-((t + 1 : ℕ) : ℤ))
      rw [hw3, hw2, hw1] at hT_r hBr
      linarith [ih.1, ih.2.1, ih.2.2]
  intro w
  by_cases hw : 0 ≤ w
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hw
    exact (hfwd n).1
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -w)
    have hw_eq : w = -(m : ℤ) := by omega
    rw [hw_eq]
    exact (hbwd m).1

/-- Explicit two-sided modulo-`T_k` Tribonacci remainder
`R(n, k) = -S_{n - k} * T(2 k - n) + T(3 k - 2 n)` (`k ≤ n`). -/
def tribonacciModRem (n k : ℕ) : ℤ :=
  -tribonacciSymTrace (n - k) * tribonacciInt (2 * (k : ℤ) - (n : ℤ)) +
    tribonacciInt (3 * (k : ℤ) - 2 * (n : ℤ))

theorem tribonacciModRem_dvd_sub {n k : ℕ} (hk : k ≤ n) :
    (tribonacciFwd k : ℤ) ∣ ((tribonacciFwd n : ℤ) - tribonacciModRem n k) := by
  have h := tribonacci_mod_divisor_reduction hk
  rwa [tribonacciInt_ofNat, tribonacciInt_ofNat] at h

/-- **Unified 3-Term Spectral Remainder Law in Base `s = √τ`**:
For every `k ≤ n`, writing `s = tribonacciSqrt`, `ζ = tribonacciUnit`, `c_1 = tribonacciMainCoeff`,
and `c_2 = tribonacciOscCoeff`,
`R(n, k) = -2 c_1 s^(3 k - n) Re(ζ^(n - k)) - 2 s^(2 n - 3 k) Re(c_2 ζ^k) - 2 s^(-n) Re(c_2 ζ^(2 k - n))`. -/
theorem tribonacciModRem_spectral_eq {n k : ℕ} (hk : k ≤ n) :
    (tribonacciModRem n k : ℝ) =
      -2 * tribonacciMainCoeff * tribonacciSqrt ^ (3 * (k : ℤ) - (n : ℤ)) *
          (tribonacciUnit ^ (n - k)).re -
        2 * tribonacciSqrt ^ (2 * (n : ℤ) - 3 * (k : ℤ)) *
          (tribonacciOscCoeff * tribonacciUnit ^ k).re -
        2 * tribonacciSqrt ^ (-(n : ℤ)) *
          (tribonacciOscCoeff * tribonacciUnit ^ (2 * (k : ℤ) - (n : ℤ))).re := by
  set d : ℕ := n - k
  have hn_eq : (n : ℤ) = (k : ℤ) + (d : ℤ) := by omega
  set m : ℤ := 2 * (k : ℤ) - (n : ℤ)
  have hm_sub_d : 3 * (k : ℤ) - 2 * (n : ℤ) = m - (d : ℤ) := by omega
  have hs_pos := tribonacciSqrt_props.2.2.1
  have hs_ne : tribonacciSqrt ≠ 0 := ne_of_gt hs_pos
  have hs_sq := tribonacciSqrt_props.2.2.2
  have hu_ne : tribonacciUnit ≠ 0 :=
    ne_zero_of_cNormSq_pos (by rw [tribonacciUnit_cNormSq]; norm_num)
  have hrem_cast : (tribonacciModRem n k : ℝ) =
      -(tribonacciSymTrace d : ℝ) * (tribonacciInt m : ℝ) +
        (tribonacciInt (m - (d : ℤ)) : ℝ) := by
    dsimp [tribonacciModRem, d, m]
    rw [hm_sub_d]
    push_cast
    ring
  rw [hrem_cast, tribonacciSymTrace_real d, tribonacciInt_real m,
    tribonacciInt_real (m - (d : ℤ))]
  -- Express every τ power in base `s = tribonacciSqrt` via `τ = s ^ 2`:
  have hτ_inv_d : tribonacciConst⁻¹ ^ d = tribonacciSqrt ^ (-2 * (d : ℤ)) := by
    rw [← hs_sq, inv_pow, ← pow_mul]
    have h2d : (-2 * (d : ℤ)) = -((2 * d : ℕ) : ℤ) := by push_cast; ring
    rw [h2d, zpow_neg, zpow_natCast]
  have hτ_m : tribonacciConst ^ m = tribonacciSqrt ^ (2 * m) := by
    have h2m : ((2 : ℕ) : ℤ) * m = 2 * m := by norm_num
    rw [← hs_sq, ← zpow_natCast tribonacciSqrt 2, ← zpow_mul, h2m]
  have hτ_md : tribonacciConst ^ (m - (d : ℤ)) =
      tribonacciSqrt ^ (-2 * (d : ℤ)) * tribonacciSqrt ^ (2 * m) := by
    rw [← hs_sq, ← zpow_natCast tribonacciSqrt 2, ← zpow_mul, ← zpow_add₀ hs_ne]
    congr 1; push_cast; ring
  have hs_d : tribonacciSqrt ^ d = tribonacciSqrt ^ (d : ℤ) := (zpow_natCast _ _).symm
  have hs_m_d : tribonacciSqrt ^ (-(m - (d : ℤ))) =
      tribonacciSqrt ^ (d : ℤ) * tribonacciSqrt ^ (-m) := by
    rw [← zpow_add₀ hs_ne]; congr 1; ring
  -- Product of `2 * Re(ζ^d)` and `2 * Re(c_2 * ζ^m)`:
  -- `2 * x.re * (2 * y.re) = 2 * (y * x + y * star x).re`!
  have hre_prod :
      2 * (tribonacciUnit ^ d).re * (2 * (tribonacciOscCoeff * tribonacciUnit ^ m).re) =
      2 * (tribonacciOscCoeff * tribonacciUnit ^ (k : ℤ)).re +
        2 * (tribonacciOscCoeff * tribonacciUnit ^ (m - (d : ℤ))).re := by
    set X : ℂ := tribonacciUnit ^ d
    set Y : ℂ := tribonacciOscCoeff * tribonacciUnit ^ m
    have hXY : 2 * X.re * (2 * Y.re) = 2 * (Y * X).re + 2 * (Y * star X).re := by
      have hre : (star X).re = X.re := rfl
      have him : (star X).im = -X.im := rfl
      rw [Complex.mul_re Y X, Complex.mul_re Y (star X), hre, him]
      ring
    have hYX1 : Y * X = tribonacciOscCoeff * tribonacciUnit ^ (k : ℤ) := by
      dsimp [X, Y]
      rw [mul_assoc, ← zpow_natCast tribonacciUnit d, ← zpow_add₀ hu_ne]
      congr 2; omega
    have hYX2 : Y * star X = tribonacciOscCoeff * tribonacciUnit ^ (m - (d : ℤ)) := by
      have hst : star X = tribonacciUnit ^ (-(d : ℤ)) := by
        rw [show X = tribonacciUnit ^ d from rfl]
        have hnorm : cNormSq (tribonacciUnit ^ d) = 1 := by
          rw [cNormSq_pow, tribonacciUnit_cNormSq, one_pow]
        rw [star_eq_inv_of_cNormSq_eq_1 hnorm, zpow_neg, zpow_natCast]
      rw [hst]
      dsimp [Y]
      rw [mul_assoc, ← zpow_add₀ hu_ne]
      rfl
    rw [hXY, hYX1, hYX2]
  have hz_k : tribonacciUnit ^ (k : ℤ) = tribonacciUnit ^ k := zpow_natCast _ _
  have hexp1 : tribonacciSqrt ^ (d : ℤ) * tribonacciSqrt ^ (2 * m) =
      tribonacciSqrt ^ (3 * (k : ℤ) - (n : ℤ)) := by
    rw [← zpow_add₀ hs_ne]; congr 1; omega
  have hexp2 : tribonacciSqrt ^ (d : ℤ) * tribonacciSqrt ^ (-m) =
      tribonacciSqrt ^ (2 * (n : ℤ) - 3 * (k : ℤ)) := by
    rw [← zpow_add₀ hs_ne]; congr 1; omega
  have hexp3 : tribonacciSqrt ^ (-2 * (d : ℤ)) * tribonacciSqrt ^ (-m) =
      tribonacciSqrt ^ (-(n : ℤ)) := by
    rw [← zpow_add₀ hs_ne]; congr 1; omega
  rw [hτ_inv_d, hτ_m, hτ_md, hs_d, hs_m_d]
  -- Expand product and apply `hre_prod`, `hexp1`, `hexp2`, `hexp3`:
  have hlin :
      -(tribonacciSqrt ^ (-2 * (d : ℤ)) +
          2 * tribonacciSqrt ^ (d : ℤ) * (tribonacciUnit ^ d).re) *
        (tribonacciMainCoeff * tribonacciSqrt ^ (2 * m) +
          2 * tribonacciSqrt ^ (-m) * (tribonacciOscCoeff * tribonacciUnit ^ m).re) +
      (tribonacciMainCoeff * (tribonacciSqrt ^ (-2 * (d : ℤ)) * tribonacciSqrt ^ (2 * m)) +
        2 * (tribonacciSqrt ^ (d : ℤ) * tribonacciSqrt ^ (-m)) *
          (tribonacciOscCoeff * tribonacciUnit ^ (m - (d : ℤ))).re) =
      -2 * tribonacciMainCoeff * (tribonacciSqrt ^ (d : ℤ) * tribonacciSqrt ^ (2 * m)) *
          (tribonacciUnit ^ d).re -
        (tribonacciSqrt ^ (d : ℤ) * tribonacciSqrt ^ (-m)) *
          (2 * (tribonacciUnit ^ d).re * (2 * (tribonacciOscCoeff * tribonacciUnit ^ m).re) -
            2 * (tribonacciOscCoeff * tribonacciUnit ^ (m - (d : ℤ))).re) -
        2 * (tribonacciSqrt ^ (-2 * (d : ℤ)) * tribonacciSqrt ^ (-m)) *
          (tribonacciOscCoeff * tribonacciUnit ^ m).re := by ring
  rw [hlin, hre_prod, hz_k, hexp1, hexp2, hexp3]
  ring

/-! ## Section 2: Irrationality of the Tribonacci Eigenangle and Antipodal Sign Equidistribution -/

/-- **Irrationality of the Tribonacci Eigenangle**:
For every positive integer `k ≥ 1`, `(tribonacciUnit ^ k).im ≠ 0` (in particular, `ζ^k ≠ ±1` and all
powers `ζ^j` are pairwise distinct). -/
theorem tribonacciUnit_pow_im_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    (tribonacciUnit ^ k).im ≠ 0 := by
  intro him
  have hnorm : cNormSq (tribonacciUnit ^ k) = 1 := by
    rw [cNormSq_pow, tribonacciUnit_cNormSq, one_pow]
  set r : ℝ := (tribonacciUnit ^ k).re
  have hr2 : r ^ 2 = 1 := by
    dsimp [cNormSq, r] at hnorm
    rw [him] at hnorm
    linarith
  have hs_gt : (4 / 3 : ℝ) < tribonacciSqrt := tribonacciSqrt_props.1
  have hs_pos : 0 < tribonacciSqrt := tribonacciSqrt_props.2.2.1
  have hs_ne : tribonacciSqrt ≠ 0 := ne_of_gt hs_pos
  have hsinv_pos : 0 < tribonacciSqrt⁻¹ := inv_pos.mpr hs_pos
  have hsinv_lt1 : tribonacciSqrt⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hpow_pos : 0 < tribonacciSqrt⁻¹ ^ k := pow_pos hsinv_pos k
  have hpow_lt1 : tribonacciSqrt⁻¹ ^ k < 1 := pow_lt_one₀ hsinv_pos.le hsinv_lt1 (by omega)
  set α : ℝ := r * tribonacciSqrt⁻¹ ^ k
  have hα_ne : α ≠ 0 := by
    intro h0
    have hr_ne : r ≠ 0 := by intro hr0; rw [hr0] at hr2; norm_num at hr2
    exact mul_ne_zero hr_ne (ne_of_gt hpow_pos) h0
  have hα_abs_lt1 : |α| < 1 := by
    dsimp [α]
    rw [abs_mul, abs_of_pos hpow_pos]
    have hr_abs : |r| = 1 := by
      rcases sq_eq_one_iff.mp hr2 with h1 | hm1
      · rw [h1, abs_one]
      · rw [hm1, abs_neg, abs_one]
    rw [hr_abs, one_mul]
    exact hpow_lt1
  have hα_lt1 : α < 1 := (abs_lt.mp hα_abs_lt1).2
  have hα2 : α ^ 2 = tribonacciConst⁻¹ ^ k := by
    dsimp [α]
    rw [mul_pow, hr2, one_mul, ← pow_mul, mul_comm k 2, pow_mul, inv_pow,
      tribonacciSqrt_props.2.2.2]
  have hτ_pos : 0 < tribonacciConst := by linarith [tribonacciConst_bounds.1]
  have hτ_ne : tribonacciConst ≠ 0 := ne_of_gt hτ_pos
  have hτk_α2 : tribonacciConst ^ k * α ^ 2 = 1 := by
    rw [hα2, ← mul_pow, mul_inv_cancel₀ hτ_ne, one_pow]
  set P : ℤ := tribonacciTrace k
  set S : ℤ := tribonacciSymTrace k
  have hP_eq : (P : ℝ) = tribonacciConst ^ k + 2 * α := by
    dsimp [P, α, r]
    rw [tribonacciTrace_real k]
    ring
  have hS_mul : (S : ℝ) * α = α ^ 2 * α + 2 := by
    dsimp [S]
    rw [tribonacciSymTrace_real k, ← hα2]
    dsimp [α, r]
    have hcanc : tribonacciSqrt ^ k * tribonacciSqrt⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hs_ne, one_pow]
    have hmul2 : 2 * tribonacciSqrt ^ k * r * (r * tribonacciSqrt⁻¹ ^ k) =
        2 * r ^ 2 * (tribonacciSqrt ^ k * tribonacciSqrt⁻¹ ^ k) := by ring
    rw [add_mul, hmul2, hr2, hcanc]
    ring
  have hcub1 : 2 * α ^ 3 - (P : ℝ) * α ^ 2 + 1 = 0 := by
    have hτk : tribonacciConst ^ k = (P : ℝ) - 2 * α := by linarith
    rw [hτk] at hτk_α2
    linarith
  have hcub2 : α ^ 3 - (S : ℝ) * α + 2 = 0 := by linarith
  -- Express P = α⁻² + 2 α and S = α² + 2 α⁻¹ to apply clean polynomial identities:
  have hP_inv : (P : ℝ) = (α⁻¹) ^ 2 + 2 * α := by
    have : tribonacciConst ^ k = (α⁻¹) ^ 2 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hα_ne)
      rw [hτk_α2, ← mul_pow, inv_mul_cancel₀ hα_ne, one_pow]
    linarith
  have hS_inv : (S : ℝ) = α ^ 2 + 2 * α⁻¹ := by
    apply mul_right_cancel₀ hα_ne
    rw [hS_mul, add_mul, mul_assoc, inv_mul_cancel₀ hα_ne, mul_one]
  set C : ℤ := 2 * P ^ 2 * S - 8 * S ^ 2 + 6 * P
  set D : ℤ := 4 * P ^ 2 - 12 * S
  have hC_cast : (C : ℝ) = 2 * (P : ℝ) ^ 2 * (S : ℝ) - 8 * (S : ℝ) ^ 2 + 6 * (P : ℝ) := by
    dsimp [C]; push_cast; ring
  have hD_cast : (D : ℝ) = 4 * (P : ℝ) ^ 2 - 12 * (S : ℝ) := by
    dsimp [D]; push_cast; ring
  have hCA_eq_D : (C : ℝ) * α = (D : ℝ) := by
    suffices hd : (C : ℝ) * α - (D : ℝ) = 0 by linarith
    rw [hC_cast, hD_cast, hP_inv, hS_inv]
    field_simp [hα_ne]
    ring
  have hC_pos_fac :
      (C : ℝ) * α ^ 5 = 4 * (α - 1) ^ 2 * ((α + 1 / 2) ^ 2 + 3 / 4) ^ 2 := by
    rw [hC_cast, hP_inv, hS_inv]
    field_simp [hα_ne]
    ring
  have hC_real_ne : (C : ℝ) ≠ 0 := by
    intro hC0
    rw [hC0, zero_mul] at hC_pos_fac
    have h1 : 0 < (α - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have h2 : 0 < ((α + 1 / 2) ^ 2 + 3 / 4) ^ 2 := by positivity
    nlinarith
  have hD_real_ne : (D : ℝ) ≠ 0 := by
    rw [← hCA_eq_D]
    exact mul_ne_zero hC_real_ne hα_ne
  have hC_ne : C ≠ 0 := fun h => hC_real_ne (by exact_mod_cast h)
  have hD_ne : D ≠ 0 := fun h => hD_real_ne (by exact_mod_cast h)
  have hDC_cub_real : (D : ℝ) ^ 3 - (S : ℝ) * (C : ℝ) ^ 2 * (D : ℝ) + 2 * (C : ℝ) ^ 3 = 0 := by
    rw [← hCA_eq_D]
    have : ((C : ℝ) * α) ^ 3 - (S : ℝ) * (C : ℝ) ^ 2 * ((C : ℝ) * α) + 2 * (C : ℝ) ^ 3 =
        (C : ℝ) ^ 3 * (α ^ 3 - (S : ℝ) * α + 2) := by ring
    rw [this, hcub2, mul_zero]
  have hDC_cub : D ^ 3 - S * C ^ 2 * D + 2 * C ^ 3 = 0 := by
    exact_mod_cast hDC_cub_real
  -- Coprime reduction on `a = D.natAbs ≥ 1`, `b = C.natAbs ≥ 1`:
  set a : ℕ := D.natAbs
  set b : ℕ := C.natAbs
  have ha_pos : 0 < a := Int.natAbs_pos.mpr hD_ne
  have hb_pos : 0 < b := Int.natAbs_pos.mpr hC_ne
  set g : ℕ := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha_pos
  set a₀ : ℕ := a / g
  set b₀ : ℕ := b / g
  have ha_eq : a = g * a₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = g * b₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hcop : Nat.Coprime a₀ b₀ := Nat.coprime_div_gcd_div_gcd hg_pos
  have ha₀_pos : 0 < a₀ := by
    by_contra h0; push Not at h0
    have : a₀ = 0 := Nat.le_zero.mp h0
    rw [this, mul_zero] at ha_eq; omega
  set p : ℤ := if 0 ≤ D then (a₀ : ℤ) else -(a₀ : ℤ)
  set q : ℤ := if 0 ≤ C then (b₀ : ℤ) else -(b₀ : ℤ)
  have hD_gp : D = (g : ℤ) * p := by
    dsimp [p]
    split_ifs with hD0
    · have : D = (a : ℤ) := (Int.natAbs_of_nonneg hD0).symm |> Eq.trans (by rfl)
      -- Use Int.eq_natAbs_of_zero_le:
      have hDa : (a : ℤ) = D := Int.natAbs_of_nonneg hD0
      rw [← hDa, ha_eq]; push_cast; ring
    · have hDa : (a : ℤ) = -D := Int.ofNat_natAbs_of_nonpos (by omega)
      have : D = -(a : ℤ) := by omega
      rw [this, ha_eq]; push_cast; ring
  have hC_gq : C = (g : ℤ) * q := by
    dsimp [q]
    split_ifs with hC0
    · have hCb : (b : ℤ) = C := Int.natAbs_of_nonneg hC0
      rw [← hCb, hb_eq]; push_cast; ring
    · have hCb : (b : ℤ) = -C := Int.ofNat_natAbs_of_nonpos (by omega)
      have : C = -(b : ℤ) := by omega
      rw [this, hb_eq]; push_cast; ring
  have hpq_cub : p ^ 3 - S * q ^ 2 * p + 2 * q ^ 3 = 0 := by
    rw [hD_gp, hC_gq] at hDC_cub
    have hfac : ((g : ℤ) * p) ^ 3 - S * ((g : ℤ) * q) ^ 2 * ((g : ℤ) * p) +
        2 * ((g : ℤ) * q) ^ 3 =
        (g : ℤ) ^ 3 * (p ^ 3 - S * q ^ 2 * p + 2 * q ^ 3) := by ring
    rw [hfac] at hDC_cub
    have hg3_ne : (g : ℤ) ^ 3 ≠ 0 := pow_ne_zero 3 (by omega)
    exact (mul_eq_zero.mp hDC_cub).resolve_left hg3_ne
  have hq_dvd_p3 : q ∣ p ^ 3 := ⟨S * q * p - 2 * q ^ 2, by linarith⟩
  have hq_nat : q.natAbs = b₀ := by
    dsimp [q]; split_ifs <;> simp
  have hp_nat : p.natAbs = a₀ := by
    dsimp [p]; split_ifs <;> simp
  have hb₀_dvd_a₀3 : b₀ ∣ a₀ ^ 3 := by
    have hd := Int.natAbs_dvd_natAbs.mpr hq_dvd_p3
    rwa [hq_nat, Int.natAbs_pow, hp_nat] at hd
  have hb₀_dvd1 : b₀ ∣ 1 := by
    have h1 : b₀ ∣ a₀ * a₀ ^ 2 := by simpa [pow_succ'] using hb₀_dvd_a₀3
    have h2 : b₀ ∣ a₀ ^ 2 := hcop.symm.dvd_of_dvd_mul_left h1
    have h3 : b₀ ∣ a₀ * a₀ := by simpa [sq] using h2
    have h4 : b₀ ∣ a₀ := hcop.symm.dvd_of_dvd_mul_left h3
    exact Nat.dvd_gcd h4 (dvd_refl b₀) |> fun hd => by simpa [hcop.gcd_eq_one] using hd
  have hb₀_le_a₀ : b₀ ≤ a₀ := Nat.le_trans (Nat.le_of_dvd (by omega) hb₀_dvd1) ha₀_pos
  have hb_le_a : b ≤ a := by
    rw [ha_eq, hb_eq]
    exact Nat.mul_le_mul_left g hb₀_le_a₀
  have hC_le_D_real : |(C : ℝ)| ≤ |(D : ℝ)| := by
    have hCr : |(C : ℝ)| = (b : ℝ) := by
      rcases le_or_gt 0 C with h0 | h0
      · have hCb : (b : ℤ) = C := Int.natAbs_of_nonneg h0
        have hCr0 : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast h0
        rw [abs_of_nonneg hCr0, ← hCb]; norm_cast
      · have hCb : (b : ℤ) = -C := Int.ofNat_natAbs_of_nonpos h0.le
        have hCr0 : (C : ℝ) < 0 := by exact_mod_cast h0
        have hneg : -(C : ℝ) = (b : ℝ) := by
          have : ((b : ℤ) : ℝ) = ((-C : ℤ) : ℝ) := by rw [hCb]
          push_cast at this; linarith
        rw [abs_of_neg hCr0, hneg]
    have hDr : |(D : ℝ)| = (a : ℝ) := by
      rcases le_or_gt 0 D with h0 | h0
      · have hDa : (a : ℤ) = D := Int.natAbs_of_nonneg h0
        have hDr0 : (0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast h0
        rw [abs_of_nonneg hDr0, ← hDa]; norm_cast
      · have hDa : (a : ℤ) = -D := Int.ofNat_natAbs_of_nonpos h0.le
        have hDr0 : (D : ℝ) < 0 := by exact_mod_cast h0
        have hneg : -(D : ℝ) = (a : ℝ) := by
          have : ((a : ℤ) : ℝ) = ((-D : ℤ) : ℝ) := by rw [hDa]
          push_cast at this; linarith
        rw [abs_of_neg hDr0, hneg]
    rw [hCr, hDr]
    exact_mod_cast hb_le_a
  rw [← hCA_eq_D, abs_mul] at hC_le_D_real
  have hC_abs_pos : 0 < |(C : ℝ)| := abs_pos.mpr hC_real_ne
  nlinarith

/-- Grid-cell index `min (K - 1) ⌊K * (x + 1) / 2⌋₊ ∈ {0, …, K - 1}` for `x ∈ [-1, 1]`. -/
private noncomputable def unitGridCell (K : ℕ) (x : ℝ) : ℕ :=
  min (K - 1) ⌊(K : ℝ) * (x + 1) / 2⌋₊

private theorem unitGridCell_lt {K : ℕ} (hK : 1 ≤ K) (x : ℝ) : unitGridCell K x < K := by
  dsimp [unitGridCell]
  have : min (K - 1) ⌊(K : ℝ) * (x + 1) / 2⌋₊ ≤ K - 1 := Nat.min_le_left _ _
  omega

private theorem unitGridCell_approx {K : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    ((unitGridCell K x : ℕ) : ℝ) ≤ (K : ℝ) * (x + 1) / 2 ∧
    (K : ℝ) * (x + 1) / 2 ≤ ((unitGridCell K x : ℕ) : ℝ) + 1 := by
  set y : ℝ := (K : ℝ) * (x + 1) / 2
  have hy0 : 0 ≤ y := by
    dsimp [y]
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hx1 : 0 ≤ x + 1 := by linarith
    exact div_nonneg (mul_nonneg hK0 hx1) (by norm_num)
  have hyK : y ≤ (K : ℝ) := by
    dsimp [y]
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
    nlinarith
  dsimp [unitGridCell]
  change ((min (K - 1) ⌊y⌋₊ : ℕ) : ℝ) ≤ y ∧ y ≤ ((min (K - 1) ⌊y⌋₊ : ℕ) : ℝ) + 1
  by_cases hfl : ⌊y⌋₊ ≤ K - 1
  · rw [Nat.min_eq_right hfl]
    exact ⟨Nat.floor_le hy0, (Nat.lt_floor_add_one y).le⟩
  · push Not at hfl
    have hfl_ge : K ≤ ⌊y⌋₊ := by omega
    rw [Nat.min_eq_left (by omega : K - 1 ≤ ⌊y⌋₊)]
    have hKy : (K : ℝ) ≤ y := by
      have : ((K : ℕ) : ℝ) ≤ ((⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfl_ge
      exact this.trans (Nat.floor_le hy0)
    have hy_eq : y = (K : ℝ) := le_antisymm hyK hKy
    have hKm1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub hK, Nat.cast_one]
    rw [hKm1, hy_eq]
    constructor <;> linarith

/-- **Dirichlet Pigeonhole Return to `1`**:
For every grid resolution `K ≥ 1`, there exists `m ≥ 1` with `cNormSq (ζ^m - 1) ≤ 8 / K²`. -/
private theorem exists_pow_near_one {K : ℕ} (hK : 1 ≤ K) :
    ∃ m : ℕ, 1 ≤ m ∧ cNormSq (tribonacciUnit ^ m - 1) ≤ 8 / (K : ℝ) ^ 2 := by
  let f : ℕ → ℕ × ℕ := fun j =>
    (unitGridCell K (tribonacciUnit ^ j).re, unitGridCell K (tribonacciUnit ^ j).im)
  let s : Finset ℕ := Finset.range (K * K + 1)
  let t : Finset (ℕ × ℕ) := Finset.range K ×ˢ Finset.range K
  have hcard : t.card < s.card := by
    simp [s, t, Finset.card_product]
  have hmaps : Set.MapsTo f s t := by
    intro j _
    simp only [t, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, f]
    exact ⟨unitGridCell_lt hK _, unitGridCell_lt hK _⟩
  obtain ⟨a, _, b, _, hab, hfab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hclose : ∀ i j : ℕ, f i = f j → i < j →
      1 ≤ j - i ∧ cNormSq (tribonacciUnit ^ (j - i) - 1) ≤ 8 / (K : ℝ) ^ 2 := by
    intro i j hfij hij
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hni : cNormSq (tribonacciUnit ^ i) = 1 := by
      rw [cNormSq_pow, tribonacciUnit_cNormSq, one_pow]
    have hnj : cNormSq (tribonacciUnit ^ j) = 1 := by
      rw [cNormSq_pow, tribonacciUnit_cNormSq, one_pow]
    have hx_eq : unitGridCell K (tribonacciUnit ^ i).re =
        unitGridCell K (tribonacciUnit ^ j).re := (Prod.mk.inj hfij).1
    have hy_eq : unitGridCell K (tribonacciUnit ^ i).im =
        unitGridCell K (tribonacciUnit ^ j).im := (Prod.mk.inj hfij).2
    have hxi := unitGridCell_approx hK
      (abs_le.mp (abs_re_le_of_cNormSq_eq_1 hni)).1
      (abs_le.mp (abs_re_le_of_cNormSq_eq_1 hni)).2
    have hxj := unitGridCell_approx hK
      (abs_le.mp (abs_re_le_of_cNormSq_eq_1 hnj)).1
      (abs_le.mp (abs_re_le_of_cNormSq_eq_1 hnj)).2
    have hyi := unitGridCell_approx hK
      (abs_le.mp (abs_im_le_of_cNormSq_eq_1 hni)).1
      (abs_le.mp (abs_im_le_of_cNormSq_eq_1 hni)).2
    have hyj := unitGridCell_approx hK
      (abs_le.mp (abs_im_le_of_cNormSq_eq_1 hnj)).1
      (abs_le.mp (abs_im_le_of_cNormSq_eq_1 hnj)).2
    rw [hx_eq] at hxi
    rw [hy_eq] at hyi
    have hre_diff : |(tribonacciUnit ^ j).re - (tribonacciUnit ^ i).re| ≤ 2 / (K : ℝ) := by
      rw [le_div_iff₀ hK_pos, ← abs_of_pos hK_pos, ← abs_mul, abs_le]
      constructor <;> linarith [hxi.1, hxi.2, hxj.1, hxj.2]
    have him_diff : |(tribonacciUnit ^ j).im - (tribonacciUnit ^ i).im| ≤ 2 / (K : ℝ) := by
      rw [le_div_iff₀ hK_pos, ← abs_of_pos hK_pos, ← abs_mul, abs_le]
      constructor <;> linarith [hyi.1, hyi.2, hyj.1, hyj.2]
    refine ⟨by omega, ?_⟩
    have hprod_eq : tribonacciUnit ^ i * (tribonacciUnit ^ (j - i) - 1) =
        tribonacciUnit ^ j - tribonacciUnit ^ i := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hij.le]
    have hcn : cNormSq (tribonacciUnit ^ (j - i) - 1) =
        cNormSq (tribonacciUnit ^ j - tribonacciUnit ^ i) := by
      calc cNormSq (tribonacciUnit ^ (j - i) - 1)
          = 1 * cNormSq (tribonacciUnit ^ (j - i) - 1) := (one_mul _).symm
        _ = cNormSq (tribonacciUnit ^ i) * cNormSq (tribonacciUnit ^ (j - i) - 1) := by rw [hni]
        _ = cNormSq (tribonacciUnit ^ i * (tribonacciUnit ^ (j - i) - 1)) := (cNormSq_mul _ _).symm
        _ = cNormSq (tribonacciUnit ^ j - tribonacciUnit ^ i) := by rw [hprod_eq]
    rw [hcn]
    change ((tribonacciUnit ^ j - tribonacciUnit ^ i).re) ^ 2 +
      ((tribonacciUnit ^ j - tribonacciUnit ^ i).im) ^ 2 ≤ _
    rw [Complex.sub_re, Complex.sub_im]
    have hsq1 : ((tribonacciUnit ^ j).re - (tribonacciUnit ^ i).re) ^ 2 ≤ (2 / (K : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hre_diff 2
    have hsq2 : ((tribonacciUnit ^ j).im - (tribonacciUnit ^ i).im) ^ 2 ≤ (2 / (K : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) him_diff 2
    have h8 : (2 / (K : ℝ)) ^ 2 + (2 / (K : ℝ)) ^ 2 = 8 / (K : ℝ) ^ 2 := by ring
    linarith
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨b - a, hclose a b hfab hlt⟩
  · exact ⟨a - b, hclose b a hfab.symm hgt⟩

/-- **Discrete First-Crossing to `-1` Without Trigonometry**:
For every `δ > 0`, there exists `L ≥ 1` such that `cNormSq (ζ^L + 1) < δ²`. -/
private theorem exists_pow_near_neg_one {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, 1 ≤ L ∧ cNormSq (tribonacciUnit ^ L + 1) < δ ^ 2 := by
  set δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_right _ _
  have hδ₀_le : δ₀ ≤ δ := min_le_left _ _
  set K : ℕ := ⌊9 / δ₀⌋₊ + 9
  have hK1 : 1 ≤ K := by omega
  have hK_gt : 9 / δ₀ < (K : ℝ) := by
    dsimp [K]
    push_cast
    linarith [Nat.lt_floor_add_one (9 / δ₀)]
  have h8_lt : 8 / (K : ℝ) ^ 2 < (δ₀ / 3) ^ 2 := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    rw [div_lt_iff₀ (pow_pos hK_pos 2)]
    have h9 : 9 < δ₀ * (K : ℝ) := by
      have := (div_lt_iff₀ hδ₀_pos).mp hK_gt; linarith
    have h81 : 81 < (δ₀ * (K : ℝ)) ^ 2 := by nlinarith
    nlinarith
  obtain ⟨m, hm1, hm_close⟩ := exists_pow_near_one hK1
  set w : ℂ := tribonacciUnit ^ m
  have hw_norm : cNormSq w = 1 := by
    dsimp [w]; rw [cNormSq_pow, tribonacciUnit_cNormSq, one_pow]
  have hw_close : cNormSq (w - 1) < (δ₀ / 3) ^ 2 := lt_of_le_of_lt hm_close h8_lt
  have hw_im_ne : w.im ≠ 0 := tribonacciUnit_pow_im_ne_zero hm1
  have hw_sub1 : cNormSq (w - 1) = (w.re - 1) ^ 2 + w.im ^ 2 := by
    change (w - 1).re ^ 2 + (w - 1).im ^ 2 = _
    rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
  have hw_re_id : cNormSq (w - 1) = 2 - 2 * w.re := by
    have hn : w.re ^ 2 + w.im ^ 2 = 1 := hw_norm
    rw [hw_sub1]; linarith
  have hw_re_gt : (8 / 9 : ℝ) < w.re := by
    have : (δ₀ / 3) ^ 2 ≤ 1 / 9 := by nlinarith
    linarith
  have hw_im_abs_lt : |w.im| < δ₀ / 3 := by
    have hsq : w.im ^ 2 < (δ₀ / 3) ^ 2 := by
      rw [hw_sub1] at hw_close
      nlinarith [sq_nonneg (w.re - 1)]
    have h1 := (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h2 := (abs_lt_of_sq_lt_sq' hsq (by positivity)).1
    exact abs_lt.mpr ⟨h2, h1⟩
  set s : ℝ := if 0 < w.im then 1 else -1
  have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hswim : s * w.im = |w.im| := by
    dsimp [s]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · have hneg : w.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw_im_ne
      rw [neg_one_mul, abs_of_neg hneg]
  have habs_pos : 0 < |w.im| := abs_pos.mpr hw_im_ne
  -- Pure algebraic telescoping step identity on the unit circle:
  have hstep_id : ∀ z : ℂ,
      ((z * w).re - z.re) * (1 + w.re) =
      -|w.im| * (s * (z * w).im + s * z.im) := by
    intro z
    rw [← hswim]
    have hw_sq : w.re ^ 2 = 1 - w.im ^ 2 := by
      dsimp [cNormSq] at hw_norm; linarith
    rw [Complex.mul_re, Complex.mul_im]
    calc ((z.re * w.re - z.im * w.im) - z.re) * (1 + w.re)
        = z.re * (w.re ^ 2 - 1) - z.im * w.im * (1 + w.re) := by ring
      _ = z.re * (-w.im ^ 2) - z.im * w.im * (1 + w.re) := by rw [hw_sq]; ring
      _ = -1 * (w.im * (z.re * w.im + z.im * w.re + z.im)) := by ring
      _ = -(s ^ 2) * (w.im * (z.re * w.im + z.im * w.re + z.im)) := by rw [hs2]
      _ = -(s * w.im) * (s * (z.re * w.im + z.im * w.re) + s * z.im) := by ring
  -- The stay-in-cap invariant `0 ≤ s * (w^r).im ∧ -w.re ≤ (w^r).re` cannot hold for all `r`:
  set R : ℕ := ⌊5 / w.im ^ 2⌋₊ + 2
  have hnot_all : ¬ (∀ r : ℕ, r ≤ R → 0 ≤ s * (w ^ r).im ∧ -w.re ≤ (w ^ r).re) := by
    intro hall
    have hre_le : ∀ r : ℕ, 1 ≤ r → r ≤ R → (w ^ r).re ≤ w.re := by
      intro r hr1 hrR
      obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = t + 1 := ⟨r - 1, by omega⟩
      induction t with
      | zero => simp
      | succ u ih =>
        have huR : u + 1 ≤ R := by omega
        have hprev := ih (by omega) huR
        have h1 := (hall (u + 1) huR).1
        have h2 := (hall (u + 2) hrR).1
        have hid := hstep_id (w ^ (u + 1))
        have hpow_succ : w ^ (u + 2) = w ^ (u + 1) * w := by rw [pow_succ]
        rw [← hpow_succ] at hid
        have hrhs : -|w.im| * (s * (w ^ (u + 2)).im + s * (w ^ (u + 1)).im) ≤ 0 := by
          have : 0 ≤ |w.im| * (s * (w ^ (u + 2)).im + s * (w ^ (u + 1)).im) :=
            mul_nonneg habs_pos.le (by linarith)
          linarith
        have hprod_le : ((w ^ (u + 2)).re - (w ^ (u + 1)).re) * (1 + w.re) ≤ 0 := by
          linarith
        have h1w_pos : 0 < 1 + w.re := by linarith
        have hstep_le : (w ^ (u + 2)).re ≤ (w ^ (u + 1)).re := by
          nlinarith
        linarith
    have him_ge : ∀ r : ℕ, 1 ≤ r → r ≤ R → |w.im| ≤ s * (w ^ r).im := by
      intro r hr1 hrR
      have hnr : cNormSq (w ^ r) = 1 := by rw [cNormSq_pow, hw_norm, one_pow]
      have hlo := (hall r hrR).2
      have hhi := hre_le r hr1 hrR
      have hre_sq : (w ^ r).re ^ 2 ≤ w.re ^ 2 := by
        have habs : |(w ^ r).re| ≤ w.re := abs_le.mpr ⟨hlo, hhi⟩
        rw [← sq_abs (w ^ r).re]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have him_sq : w.im ^ 2 ≤ (w ^ r).im ^ 2 := by
        dsimp [cNormSq] at hnr hw_norm
        linarith
      have habs_im : |w.im| ≤ |(w ^ r).im| := by
        rw [← Real.sqrt_sq_eq_abs w.im, ← Real.sqrt_sq_eq_abs (w ^ r).im]
        exact Real.sqrt_le_sqrt him_sq
      have hs_im : |(w ^ r).im| = s * (w ^ r).im := by
        have hnn := (hall r hrR).1
        have hsq_eq : (s * (w ^ r).im) ^ 2 = (w ^ r).im ^ 2 := by
          rw [mul_pow, hs2, one_mul]
        rw [← Real.sqrt_sq_eq_abs, ← hsq_eq, Real.sqrt_sq hnn]
      linarith
    -- Telescope from `r = 0` to `R`:
    have htele : ∀ k : ℕ, k ≤ R →
        (1 - (w ^ k).re) * (1 + w.re) ≥ ((k - 1 : ℕ) : ℝ) * w.im ^ 2 := by
      intro k hk
      induction k with
      | zero => simp
      | succ u ih =>
        have huR : u ≤ R := by omega
        rcases Nat.eq_zero_or_pos u with rfl | hu_pos
        · have hsub0 : (0 + 1 - 1 : ℕ) = 0 := rfl
          rw [hsub0, Nat.cast_zero, zero_mul, pow_one]
          have h1 : 0 ≤ 1 - w.re := by
            have := abs_re_le_of_cNormSq_eq_1 hw_norm
            linarith [(abs_le.mp this).2]
          exact mul_nonneg h1 (by linarith)
        · have hprev := ih huR
          have hid := hstep_id (w ^ u)
          rw [← pow_succ] at hid
          have hu_im := him_ge u hu_pos huR
          have hu1_im := him_ge (u + 1) (by omega) hk
          have hdrop : (w ^ u).re * (1 + w.re) - (w ^ (u + 1)).re * (1 + w.re) ≥
              2 * w.im ^ 2 := by
            have h1 : ((w ^ u).re - (w ^ (u + 1)).re) * (1 + w.re) =
                |w.im| * (s * (w ^ (u + 1)).im + s * (w ^ u).im) := by linarith
            have h2 : |w.im| * (s * (w ^ (u + 1)).im + s * (w ^ u).im) ≥
                |w.im| * (2 * |w.im|) :=
              mul_le_mul_of_nonneg_left (by linarith) habs_pos.le
            have h3 : |w.im| * (2 * |w.im|) = 2 * w.im ^ 2 := by
              have : |w.im| ^ 2 = w.im ^ 2 := sq_abs w.im
              linarith
            linarith
          have hcast : ((u + 1 - 1 : ℕ) : ℝ) = ((u - 1 : ℕ) : ℝ) + 1 := by
            have : u + 1 - 1 = (u - 1) + 1 := by omega
            rw [this]; push_cast; rfl
          rw [hcast]
          have : w.im ^ 2 ≤ 2 * w.im ^ 2 := by nlinarith [sq_nonneg w.im]
          linarith
    have hR_lb := htele R (le_refl R)
    have hR_ub : (1 - (w ^ R).re) * (1 + w.re) ≤ 4 := by
      have hnr : cNormSq (w ^ R) = 1 := by rw [cNormSq_pow, hw_norm, one_pow]
      have h1 := (abs_le.mp (abs_re_le_of_cNormSq_eq_1 hnr)).1
      have h2 := (abs_le.mp (abs_re_le_of_cNormSq_eq_1 hw_norm)).2
      nlinarith
    have hR_big : 4 < ((R - 1 : ℕ) : ℝ) * w.im ^ 2 := by
      have hRm1 : R - 1 = ⌊5 / w.im ^ 2⌋₊ + 1 := rfl
      rw [hRm1]
      push_cast
      have hgt : 5 / w.im ^ 2 < ((⌊5 / w.im ^ 2⌋₊ : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hw2_pos : 0 < w.im ^ 2 := sq_pos_of_ne_zero hw_im_ne
      have := (div_lt_iff₀ hw2_pos).mp hgt
      linarith
    linarith
  -- Extract the least `r ≤ R` where `0 ≤ s * (w^r).im ∧ -w.re ≤ (w^r).re` fails:
  have hex_min : ∃ r : ℕ, ¬ (0 ≤ s * (w ^ r).im ∧ -w.re ≤ (w ^ r).re) ∧
      ∀ k < r, 0 ≤ s * (w ^ k).im ∧ -w.re ≤ (w ^ k).re := by
    classical
    have hex : ∃ r : ℕ, ¬ (0 ≤ s * (w ^ r).im ∧ -w.re ≤ (w ^ r).re) := by
      by_contra hno; push Not at hno
      exact hnot_all (fun r _ => hno r)
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => of_not_not (Nat.find_min hex hk)⟩
  obtain ⟨r, hr_spec, hr_min⟩ := hex_min
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    apply hr_spec
    rw [h0]; simp; linarith
  by_cases hre_lt : (w ^ r).re < -w.re
  · -- Subcase 1: `(w^r).re < -w.re` directly gives `cNormSq (w^r + 1) < δ²`:
    refine ⟨m * r, Nat.mul_pos hm1 hr_pos, ?_⟩
    have hpow_mr : tribonacciUnit ^ (m * r) = w ^ r := pow_mul _ _ _
    rw [hpow_mr]
    have hnr : cNormSq (w ^ r) = 1 := by rw [cNormSq_pow, hw_norm, one_pow]
    have hplus : cNormSq (w ^ r + 1) = 2 + 2 * (w ^ r).re := by
      have hnr' : (w ^ r).re ^ 2 + (w ^ r).im ^ 2 = 1 := hnr
      change (w ^ r + 1).re ^ 2 + (w ^ r + 1).im ^ 2 = _
      rw [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
      linarith
    rw [hplus]
    have hlt1 : 2 + 2 * (w ^ r).re < (δ₀ / 3) ^ 2 := by linarith
    have hlt2 : (δ₀ / 3) ^ 2 ≤ δ ^ 2 := by nlinarith
    linarith
  · -- Subcase 2: `s * (w^r).im < 0`, while `z = w^(r - 1)` satisfies `0 ≤ s * z.im`:
    have hre_ge : -w.re ≤ (w ^ r).re := not_lt.mp hre_lt
    have him_lt0 : s * (w ^ r).im < 0 := by
      by_contra hge
      exact hr_spec ⟨not_lt.mp hge, hre_ge⟩
    have hr_ge2 : 2 ≤ r := by
      by_contra hlt2
      have hr1 : r = 1 := by omega
      rw [hr1, pow_one, hswim] at him_lt0
      linarith
    have hprev_ok : 0 ≤ s * (w ^ (r - 1)).im ∧ -w.re ≤ (w ^ (r - 1)).re :=
      hr_min (r - 1) (by omega)
    set z : ℂ := w ^ (r - 1)
    have hnz : cNormSq z = 1 := by dsimp [z]; rw [cNormSq_pow, hw_norm, one_pow]
    have hzw : w ^ r = z * w := by
      dsimp [z]; rw [← pow_succ, show r - 1 + 1 = r by omega]
    rw [hzw] at him_lt0
    have hzw_im : s * (z * w).im = z.re * |w.im| + (s * z.im) * w.re := by
      rw [← hswim, Complex.mul_im]; ring
    rw [hzw_im] at him_lt0
    have hsz_nonneg : 0 ≤ s * z.im := hprev_ok.1
    have hz_re_neg : z.re < 0 := by
      have hterm2 : 0 ≤ (s * z.im) * w.re := mul_nonneg hsz_nonneg (by linarith)
      nlinarith
    have hsz_abs : s * z.im = |z.im| := by
      have hsq : (s * z.im) ^ 2 = z.im ^ 2 := by rw [mul_pow, hs2, one_mul]
      rw [← Real.sqrt_sq_eq_abs, ← hsq, Real.sqrt_sq hsz_nonneg]
    have hz_im_lt : |z.im| < (3 / 8 : ℝ) * δ₀ := by
      have hz_re_ge : -1 ≤ z.re := (abs_le.mp (abs_re_le_of_cNormSq_eq_1 hnz)).1
      rw [hsz_abs] at him_lt0
      have h1 : |z.im| * w.re < (-z.re) * |w.im| := by linarith
      have h2 : (-z.re) * |w.im| ≤ 1 * |w.im| :=
        mul_le_mul_of_nonneg_right (by linarith) habs_pos.le
      have h3 : (8 / 9 : ℝ) * |z.im| ≤ |z.im| * w.re := by nlinarith [abs_nonneg z.im]
      linarith
    refine ⟨m * (r - 1), Nat.mul_pos hm1 (by omega), ?_⟩
    have hpow_mr1 : tribonacciUnit ^ (m * (r - 1)) = z := pow_mul _ _ _
    rw [hpow_mr1]
    have hcn_z1 : cNormSq (z + 1) ≤ 2 * z.im ^ 2 := by
      have hz_re_ge : -1 ≤ z.re := (abs_le.mp (abs_re_le_of_cNormSq_eq_1 hnz)).1
      have hnz' : z.re ^ 2 + z.im ^ 2 = 1 := hnz
      change (z + 1).re ^ 2 + (z + 1).im ^ 2 ≤ _
      rw [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
      have hprod_nonpos : 2 * z.re * (1 + z.re) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hid_z : (z.re + 1) ^ 2 + z.im ^ 2 - 2 * z.im ^ 2 =
          -(z.re ^ 2 + z.im ^ 2 - 1) + 2 * z.re * (1 + z.re) := by ring
      linarith
    have hz_im_sq : z.im ^ 2 < ((3 / 8 : ℝ) * δ₀) ^ 2 := by
      rw [← sq_abs z.im]
      exact pow_lt_pow_left₀ hz_im_lt (abs_nonneg _) (by omega)
    have hfin : 2 * ((3 / 8 : ℝ) * δ₀) ^ 2 < δ ^ 2 := by
      have hδ₀_sq : δ₀ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hδ₀_pos.le hδ₀_le 2
      have hδ₀_sq_pos : 0 < δ₀ ^ 2 := sq_pos_of_pos hδ₀_pos
      have hcoeff : 2 * ((3 / 8 : ℝ) * δ₀) ^ 2 = (9 / 32 : ℝ) * δ₀ ^ 2 := by ring
      linarith
    linarith

/-- Minimum separation threshold `(1 / 3) * min_{1 ≤ r < N} |(ζ^r).im| > 0` for `N ≥ 2`. -/
private noncomputable def sliverWidth : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | r + 2 => min (sliverWidth (r + 1)) (|(tribonacciUnit ^ (r + 1)).im| / 3)

private theorem sliverWidth_pos : ∀ N : ℕ, 0 < sliverWidth N
  | 0 => by dsimp [sliverWidth]; norm_num
  | 1 => by dsimp [sliverWidth]; norm_num
  | r + 2 => by
    dsimp [sliverWidth]
    refine lt_min (sliverWidth_pos (r + 1)) ?_
    have hne := tribonacciUnit_pow_im_ne_zero (by omega : 1 ≤ r + 1)
    have habs : 0 < |(tribonacciUnit ^ (r + 1)).im| := abs_pos.mpr hne
    linarith

private theorem sliverWidth_le_div3 : ∀ {N r : ℕ}, 1 ≤ r → r < N →
    sliverWidth N ≤ |(tribonacciUnit ^ r).im| / 3 := by
  intro N
  induction N with
  | zero => intro r _ hr; omega
  | succ m ih =>
    rcases m with _ | t
    · intro r hr1 hr; omega
    · intro r hr1 hr
      dsimp [sliverWidth]
      by_cases heq : r = t + 1
      · subst heq; exact min_le_right _ _
      · exact (min_le_left _ _).trans (ih hr1 (by omega))

/-- **One-Per-Block Sliver Spacing Lemma**:
For any `u ∈ ℂ` with `cNormSq u = 1` and any `N ≥ 2`, two indices `i < j` with `j - i < N`
cannot both satisfy `|(u * ζ^i).re| ≤ sliverWidth N` and `|(u * ζ^j).re| ≤ sliverWidth N`. -/
private theorem sliver_spacing {u : ℂ} (hu : cNormSq u = 1) {N i j : ℕ}
    (hij : i < j) (hgap : j - i < N)
    (hi : |(u * tribonacciUnit ^ i).re| ≤ sliverWidth N)
    (hj : |(u * tribonacciUnit ^ j).re| ≤ sliverWidth N) : False := by
  set r : ℕ := j - i
  have hr1 : 1 ≤ r := by omega
  set z₀ : ℂ := u * tribonacciUnit ^ i
  set z₁ : ℂ := u * tribonacciUnit ^ j
  have hnz₀ : cNormSq z₀ = 1 := by
    dsimp [z₀]; rw [cNormSq_mul, hu, one_mul, cNormSq_pow, tribonacciUnit_cNormSq, one_pow]
  have hnz₁ : cNormSq z₁ = 1 := by
    dsimp [z₁]; rw [cNormSq_mul, hu, one_mul, cNormSq_pow, tribonacciUnit_cNormSq, one_pow]
  have hz₁_eq : z₁ = z₀ * tribonacciUnit ^ r := by
    dsimp [z₀, z₁, r]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hij.le]
  have hprod : z₁ * star z₀ = tribonacciUnit ^ r := by
    calc z₁ * star z₀
        = (z₀ * tribonacciUnit ^ r) * star z₀ := by rw [hz₁_eq]
      _ = (z₀ * star z₀) * tribonacciUnit ^ r := by ring
      _ = 1 * tribonacciUnit ^ r := by rw [mul_star_eq_cNormSq, hnz₀, Complex.ofReal_one]
      _ = tribonacciUnit ^ r := one_mul _
  have him_eq : (tribonacciUnit ^ r).im = z₁.im * z₀.re - z₁.re * z₀.im := by
    rw [← hprod]
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have him_z₀ : |z₀.im| ≤ 1 := abs_im_le_of_cNormSq_eq_1 hnz₀
  have him_z₁ : |z₁.im| ≤ 1 := abs_im_le_of_cNormSq_eq_1 hnz₁
  have habs_le : |(tribonacciUnit ^ r).im| ≤ |z₀.re| + |z₁.re| := by
    rw [him_eq]
    have h1 := abs_sub (z₁.im * z₀.re) (z₁.re * z₀.im)
    have h2 : |z₁.im * z₀.re| ≤ 1 * |z₀.re| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right him_z₁ (abs_nonneg _)
    have h3 : |z₁.re * z₀.im| ≤ |z₁.re| * 1 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left him_z₀ (abs_nonneg _)
    linarith
  have hsw_le := sliverWidth_le_div3 hr1 hgap
  have hsw_pos := sliverWidth_pos N
  linarith

/-- **Uniform Sliver Cardinality Bound**:
For any `u ∈ ℂ` (`cNormSq u = 1`), `N ≥ 2`, and `M : ℕ`,
`# {1 ≤ j ≤ M : |(u * ζ^j).re| ≤ sliverWidth N} ≤ M / N + 1`. -/
private theorem sliver_card_le {u : ℂ} (hu : cNormSq u = 1) {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    ((Finset.Icc 1 M).filter
      (fun j => |(u * tribonacciUnit ^ j).re| ≤ sliverWidth N)).card ≤ M / N + 1 := by
  let S := (Finset.Icc 1 M).filter
    (fun j => |(u * tribonacciUnit ^ j).re| ≤ sliverWidth N)
  let q : ℕ → ℕ := fun j => (j - 1) / N
  have hinj : Set.InjOn q S := by
    intro a ha b hb hq
    by_contra hne
    have ha_mem := Finset.mem_filter.mp ha
    have hb_mem := Finset.mem_filter.mp hb
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha_mem.1).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb_mem.1).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgap : b - a < N := by
        have h1 : (a - 1) / N * N ≤ a - 1 := Nat.div_mul_le_self (a - 1) N
        have h2 : b - 1 < ((b - 1) / N + 1) * N :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mp (Nat.lt_succ_self _)
        dsimp [q] at hq
        rw [← hq, Nat.add_mul, Nat.one_mul] at h2
        set P := (a - 1) / N * N
        omega
      exact sliver_spacing hu hlt hgap ha_mem.2 hb_mem.2
    · have hgap : a - b < N := by
        have h1 : (b - 1) / N * N ≤ b - 1 := Nat.div_mul_le_self (b - 1) N
        have h2 : a - 1 < ((a - 1) / N + 1) * N :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mp (Nat.lt_succ_self _)
        dsimp [q] at hq
        rw [hq, Nat.add_mul, Nat.one_mul] at h2
        set P := (b - 1) / N * N
        omega
      exact sliver_spacing hu hgt hgap hb_mem.2 ha_mem.2
  have hmaps : Set.MapsTo q S (Finset.range (M / N + 1)) := by
    intro j hj
    have hjM : j ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
    rw [Finset.coe_range, Set.mem_Iio]
    dsimp [q]
    have : (j - 1) / N ≤ M / N := Nat.div_le_div_right (by omega)
    omega
  have hle := Finset.card_le_card_of_injOn q hmaps hinj
  exact hle.trans_eq (Finset.card_range _)

/-- **General Antipodal Rotation Sign-Density Theorem**:
For **every** nonzero complex amplitude `w ∈ ℂ` (`w ≠ 0`),
`lim_{M → ∞} (# {1 ≤ j ≤ M : 0 < Re(w * ζ^j)} / M) = 1 / 2`. -/
theorem tribonacciUnit_re_pos_density {w : ℂ} (hw : w ≠ 0) :
    Tendsto
      (fun M : ℕ =>
        (((Finset.Icc 1 M).filter
          (fun j => 0 < (w * tribonacciUnit ^ j).re)).card : ℝ) / (M : ℝ))
      atTop (nhds (1 / 2 : ℝ)) := by
  have hwnorm_pos : 0 < cNormSq w := cNormSq_pos_of_ne_zero hw
  set r : ℝ := Real.sqrt (cNormSq w)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hwnorm_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  set u : ℂ := ((r⁻¹ : ℝ) : ℂ) * w
  have hu_norm : cNormSq u = 1 := by
    dsimp [u]
    rw [cNormSq_mul]
    have hcr : cNormSq ((r⁻¹ : ℝ) : ℂ) = (r ^ 2)⁻¹ := by
      dsimp [cNormSq]; simp [inv_pow]
    rw [hcr, Real.sq_sqrt hwnorm_pos.le, inv_mul_cancel₀ (ne_of_gt hwnorm_pos)]
  have hsign_eq : ∀ j : ℕ, 0 < (w * tribonacciUnit ^ j).re ↔
      0 < (u * tribonacciUnit ^ j).re := by
    intro j
    have hmul : u * tribonacciUnit ^ j = ((r⁻¹ : ℝ) : ℂ) * (w * tribonacciUnit ^ j) := by
      dsimp [u]; ring
    rw [hmul, complex_ofReal_mul_re]
    exact ⟨fun h => mul_pos (inv_pos.mpr hr_pos) h,
           fun h => by
             have := mul_pos hr_pos h
             rwa [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul] at this⟩
  suffices hu_lim : Tendsto
      (fun M : ℕ =>
        (((Finset.Icc 1 M).filter
          (fun j => 0 < (u * tribonacciUnit ^ j).re)).card : ℝ) / (M : ℝ))
      atTop (nhds (1 / 2 : ℝ)) by
    refine hu_lim.congr ?_
    intro M
    have hfeq : (Finset.Icc 1 M).filter (fun j => 0 < (u * tribonacciUnit ^ j).re) =
        (Finset.Icc 1 M).filter (fun j => 0 < (w * tribonacciUnit ^ j).re) := by
      refine Finset.filter_congr ?_
      intro j _
      exact (hsign_eq j).symm
    rw [hfeq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set N : ℕ := ⌊2 / ε⌋₊ + 2
  have hN2 : 2 ≤ N := by omega
  have h1_div_2N : 1 / (2 * (N : ℝ)) < ε / 2 := by
    have hN_gt : 2 / ε < (N : ℝ) := by
      dsimp [N]; push_cast; linarith [Nat.lt_floor_add_one (2 / ε)]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  set γ : ℝ := sliverWidth N
  have hγ_pos : 0 < γ := sliverWidth_pos N
  obtain ⟨L, hL1, hL_close⟩ := exists_pow_near_neg_one hγ_pos
  -- Bound `|(u * ζ^(j + L)).re + (u * ζ^j).re| < γ` for all `j`:
  have hanti : ∀ j : ℕ,
      |(u * tribonacciUnit ^ (j + L)).re + (u * tribonacciUnit ^ j).re| < γ := by
    intro j
    have hsum : (u * tribonacciUnit ^ (j + L)).re + (u * tribonacciUnit ^ j).re =
        ((u * tribonacciUnit ^ j) * (tribonacciUnit ^ L + 1)).re := by
      rw [pow_add, ← mul_assoc, mul_add, mul_one, Complex.add_re]
    rw [hsum]
    have hprod_norm : cNormSq ((u * tribonacciUnit ^ j) * (tribonacciUnit ^ L + 1)) < γ ^ 2 := by
      rw [cNormSq_mul, cNormSq_mul, hu_norm, one_mul, cNormSq_pow, tribonacciUnit_cNormSq,
        one_pow, one_mul]
      exact hL_close
    have hre_sq : (((u * tribonacciUnit ^ j) * (tribonacciUnit ^ L + 1)).re) ^ 2 < γ ^ 2 := by
      dsimp [cNormSq] at hprod_norm
      nlinarith [sq_nonneg (((u * tribonacciUnit ^ j) * (tribonacciUnit ^ L + 1)).im)]
    exact abs_lt.mpr ⟨(abs_lt_of_sq_lt_sq' hre_sq hγ_pos.le).1,
                      (abs_lt_of_sq_lt_sq' hre_sq hγ_pos.le).2⟩
  set M₀ : ℕ := ⌊(2 * (L : ℝ) + 2) / ε⌋₊ + L + 2
  refine ⟨M₀, fun M hM => ?_⟩
  have hM_pos_nat : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos_nat
  let P_set : ℕ → Finset ℕ := fun K =>
    (Finset.Icc 1 K).filter (fun j => 0 < (u * tribonacciUnit ^ j).re)
  let Z_set : Finset ℕ :=
    (Finset.Icc 1 M).filter (fun j => |(u * tribonacciUnit ^ j).re| ≤ γ)
  have hZ_card : Z_set.card ≤ M / N + 1 := sliver_card_le hu_norm hN2 M
  -- Upper bound: every `j ∈ P_set M \ Z_set` has `(u * ζ^j).re > γ`, hence `j + L ∉ P_set (M + L)`:
  let P_strong := (Finset.Icc 1 M).filter (fun j => γ < (u * tribonacciUnit ^ j).re)
  have hP_sub_Z : (P_set M).card ≤ P_strong.card + Z_set.card := by
    have hsub : P_set M ⊆ P_strong ∪ Z_set := by
      intro j hj
      have hj1 := (Finset.mem_filter.mp hj).1
      have hjpos := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hgt : γ < (u * tribonacciUnit ^ j).re
      · left; exact ⟨hj1, hgt⟩
      · right; exact ⟨hj1, abs_le.mpr ⟨by linarith, not_lt.mp hgt⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  let Q_neg := (Finset.Icc (L + 1) (M + L)).filter
    (fun k => ¬ (0 < (u * tribonacciUnit ^ k).re))
  have hmap_up : P_strong.card ≤ Q_neg.card := by
    refine Finset.card_le_card_of_injOn (fun j => j + L) ?_ ?_
    · intro j hj
      have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have hjgt := (Finset.mem_filter.mp hj).2
      simp only [Q_neg, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have ha := (abs_lt.mp (hanti j)).2
      linarith
    · intro a _ b _ hab; dsimp at hab; omega
  -- Lower bound: every `j ∈ Icc 1 M \ (P_set M ∪ Z_set)` has `(u * ζ^j).re < -γ`, hence `j + L ∈ P_shift`:
  let N_strong := (Finset.Icc 1 M).filter (fun j => (u * tribonacciUnit ^ j).re < -γ)
  have hM_cover : M ≤ (P_set M).card + N_strong.card + Z_set.card := by
    have hcard_Icc : (Finset.Icc 1 M).card = M := by simp
    conv_lhs => rw [← hcard_Icc]
    have hsub : Finset.Icc 1 M ⊆ (P_set M ∪ N_strong) ∪ Z_set := by
      intro j hj
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_filter]
      by_cases hpos : 0 < (u * tribonacciUnit ^ j).re
      · left; left; exact ⟨hj, hpos⟩
      · by_cases hlt : (u * tribonacciUnit ^ j).re < -γ
        · left; right; exact ⟨hj, hlt⟩
        · right; exact ⟨hj, abs_le.mpr ⟨not_lt.mp hlt, by linarith⟩⟩
    exact (Finset.card_le_card hsub).trans
      (Nat.le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  let Q_pos := (Finset.Icc (L + 1) (M + L)).filter
    (fun k => 0 < (u * tribonacciUnit ^ k).re)
  have hmap_dn : N_strong.card ≤ Q_pos.card := by
    refine Finset.card_le_card_of_injOn (fun j => j + L) ?_ ?_
    · intro j hj
      have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have hjlt := (Finset.mem_filter.mp hj).2
      simp only [Q_pos, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have ha := (abs_lt.mp (hanti j)).1
      linarith
    · intro a _ b _ hab; dsimp at hab; omega
  -- Relate `Q_pos.card` and `Q_neg.card` to `(P_set M).card` with shift error `≤ L`:
  have hQ_sum : Q_pos.card + Q_neg.card = M := by
    have hcard_shift : (Finset.Icc (L + 1) (M + L)).card = M := by simp
    have hpart := card_filter_add_not (Finset.Icc (L + 1) (M + L))
      (fun k => 0 < (u * tribonacciUnit ^ k).re)
    dsimp [Q_pos, Q_neg]
    omega
  have hQ_pos_le : Q_pos.card ≤ (P_set M).card + L := by
    have hsub : Q_pos ⊆ P_set M ∪ Finset.Icc (M + 1) (M + L) := by
      intro k hk
      have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have hkpos := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      by_cases hkM : k ≤ M
      · left; exact ⟨⟨by omega, hkM⟩, hkpos⟩
      · right; exact ⟨by omega, hkI.2⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (Finset.Icc (M + 1) (M + L)).card = L := by simp
    omega
  have hP_le_Q_pos : (P_set M).card ≤ Q_pos.card + L := by
    have hsub : P_set M ⊆ Q_pos ∪ Finset.Icc 1 L := by
      intro k hk
      have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have hkpos := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      by_cases hkL : k ≤ L
      · right; exact ⟨hkI.1, hkL⟩
      · left; exact ⟨⟨by omega, by omega⟩, hkpos⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (Finset.Icc 1 L).card = L := by simp
    omega
  -- Combine into `2 * P_set(M) ∈ [M - Z - L, M + Z + L]`:
  have h2P_ub : 2 * (P_set M).card ≤ M + (M / N + 1) + L := by omega
  have h2P_lb : M ≤ 2 * (P_set M).card + (M / N + 1) + L := by omega
  have hdiv_real : ((M / N : ℕ) : ℝ) ≤ (M : ℝ) / (N : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [le_div_iff₀ hN_pos]
    exact_mod_cast Nat.div_mul_le_self M N
  have h2P_ub_r : 2 * ((P_set M).card : ℝ) ≤ (M : ℝ) + (M : ℝ) / (N : ℝ) + ((L + 1 : ℕ) : ℝ) := by
    have hcast : (2 * (P_set M).card : ℝ) ≤ ((M + (M / N + 1) + L : ℕ) : ℝ) := by
      exact_mod_cast h2P_ub
    push_cast at hcast ⊢
    linarith
  have h2P_lb_r : (M : ℝ) ≤ 2 * ((P_set M).card : ℝ) + (M : ℝ) / (N : ℝ) + ((L + 1 : ℕ) : ℝ) := by
    have hcast : (M : ℝ) ≤ ((2 * (P_set M).card + (M / N + 1) + L : ℕ) : ℝ) := by
      exact_mod_cast h2P_lb
    push_cast at hcast ⊢
    linarith
  have hdist_le :
      |((P_set M).card : ℝ) / (M : ℝ) - (1 / 2 : ℝ)| ≤
      1 / (2 * (N : ℝ)) + ((L + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) := by
    rw [abs_le]
    have h2M_pos : 0 < 2 * (M : ℝ) := by positivity
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hdiff : ((P_set M).card : ℝ) / (M : ℝ) - (1 / 2 : ℝ) =
        (2 * ((P_set M).card : ℝ) - (M : ℝ)) / (2 * (M : ℝ)) := by
      field_simp [hM_ne]
    have hrhs_eq : 1 / (2 * (N : ℝ)) + ((L + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) =
        ((M : ℝ) / (N : ℝ) + ((L + 1 : ℕ) : ℝ)) / (2 * (M : ℝ)) := by
      field_simp [hN_ne, hM_ne]
    rw [hdiff, hrhs_eq, ← neg_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith) h2M_pos.le,
      div_le_div_of_nonneg_right (by linarith) h2M_pos.le⟩
  have hL_div_lt : ((L + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) < ε / 2 := by
    have hM_gt : (2 * (L : ℝ) + 2) / ε < (M : ℝ) := by
      have hM0_le : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hfl : (2 * (L : ℝ) + 2) / ε < ((⌊(2 * (L : ℝ) + 2) / ε⌋₊ : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      dsimp [M₀] at hM0_le
      push_cast at hM0_le
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have := (div_lt_iff₀ hε).mp hM_gt
    push_cast
    linarith
  rw [Real.dist_eq]
  linarith

/-- **Unconditional `1 / 2` Positive-Sign Density of `S_d = tribonacciSymTrace d`**:
`lim_{M → ∞} (# {1 ≤ d ≤ M : 0 < S_d} / M) = 1 / 2`. -/
theorem tribonacciSymTrace_pos_density :
    Tendsto
      (fun M : ℕ =>
        (((Finset.Icc 1 M).filter (fun d => 0 < tribonacciSymTrace d)).card : ℝ) / (M : ℝ))
      atTop (nhds (1 / 2 : ℝ)) := by
  -- Compare `{1 ≤ d ≤ M : 0 < S_d}` against `{1 ≤ d ≤ M : 0 < Re(ζ^d)}`:
  -- For `d ≥ 1`, `S_d = τ^{-d} + 2 s^d Re(ζ^d)`. Whenever `S_d > 0` and `Re(ζ^d) ≤ 0`, we must have
  -- `|(1 * ζ^d).re| ≤ τ^{-d} / (2 s^d) ≤ 1/2`, and for `d ≥ D_N` (`τ^{-d} / (2 s^d) ≤ sliverWidth N`),
  -- the symmetric difference has size at most `D_N + (M / N + 1)`!
  have hbase := tribonacciUnit_re_pos_density (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [Metric.tendsto_atTop] at hbase ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hbase (ε / 2) (by linarith)
  set N : ℕ := ⌊4 / ε⌋₊ + 2
  have hN2 : 2 ≤ N := by omega
  have h1_N : 1 / (N : ℝ) < ε / 4 := by
    have hN_gt : 4 / ε < (N : ℝ) := by
      dsimp [N]; push_cast; linarith [Nat.lt_floor_add_one (4 / ε)]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  set γ : ℝ := sliverWidth N
  have hγ_pos : 0 < γ := sliverWidth_pos N
  -- Since `τ > 9/5` and `s > 4/3`, `2 * s^d * τ^d > 2 * 2^d > 2 * d`, so choose `D₀` with `1 / (2 * D₀) < γ`:
  set D₀ : ℕ := ⌊1 / γ⌋₊ + 2
  have htail_small : ∀ d : ℕ, D₀ ≤ d → tribonacciConst⁻¹ ^ d / (2 * tribonacciSqrt ^ d) < γ := by
    intro d hd
    have hτ := tribonacciConst_bounds.1
    have hs := tribonacciSqrt_props.1
    have hsτ : (2 : ℝ) ≤ tribonacciConst * tribonacciSqrt := by nlinarith
    have hpow_ge : (d : ℝ) ≤ (tribonacciConst * tribonacciSqrt) ^ d := by
      have h2d : d < 2 ^ d := Nat.lt_two_pow_self
      have h2d_r : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast h2d.le
      exact h2d_r.trans (pow_le_pow_left₀ (by norm_num) hsτ d)
    have hd_gt : 1 / γ < (d : ℝ) := by
      have hd_r : (D₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      dsimp [D₀] at hd_r; push_cast at hd_r
      linarith [Nat.lt_floor_add_one (1 / γ)]
    have hden_pos : 0 < 2 * tribonacciSqrt ^ d := by
      have := tribonacciSqrt_props.2.2.1; positivity
    have hτd_pos : 0 < tribonacciConst ^ d := by positivity
    rw [inv_pow, inv_eq_one_div, div_div, mul_comm (tribonacciConst ^ d) _, mul_assoc,
      ← mul_pow, mul_comm tribonacciSqrt tribonacciConst,
      div_lt_iff₀ (mul_pos (by norm_num) (pow_pos (by nlinarith) d))]
    have h1 : 1 < (d : ℝ) * γ := (div_lt_iff₀ hγ_pos).mp hd_gt
    rw [mul_comm] at h1
    have h2 : γ * (d : ℝ) ≤ γ * (tribonacciConst * tribonacciSqrt) ^ d :=
      mul_le_mul_of_nonneg_left hpow_ge hγ_pos.le
    have hpow_pos : 0 < (tribonacciConst * tribonacciSqrt) ^ d := pow_pos (by nlinarith) d
    have h3 : γ * (tribonacciConst * tribonacciSqrt) ^ d <
        γ * (2 * (tribonacciConst * tribonacciSqrt) ^ d) :=
      mul_lt_mul_of_pos_left (by linarith) hγ_pos
    linarith
  set M₀ : ℕ := max M₁ (⌊4 * ((D₀ + 1 : ℕ) : ℝ) / ε⌋₊ + D₀ + 2)
  refine ⟨M₀, fun M hM => ?_⟩
  have hM_ge1 : M₁ ≤ M := (le_max_left _ _).trans hM
  have hM_ge2 : ⌊4 * ((D₀ + 1 : ℕ) : ℝ) / ε⌋₊ + D₀ + 2 ≤ M := (le_max_right _ _).trans hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 1 ≤ M := by omega
    exact_mod_cast this
  let A := (Finset.Icc 1 M).filter (fun d => 0 < tribonacciSymTrace d)
  let B := (Finset.Icc 1 M).filter (fun d => 0 < ((1 : ℂ) * tribonacciUnit ^ d).re)
  let Z := (Finset.Icc 1 M).filter (fun d => |((1 : ℂ) * tribonacciUnit ^ d).re| ≤ γ)
  have hZ : Z.card ≤ M / N + 1 := sliver_card_le cNormSq_one hN2 M
  -- `B ⊆ A`: if `Re(ζ^d) > 0`, then `S_d = τ^{-d} + 2 s^d Re(ζ^d) > 0`!
  have hB_sub_A : B ⊆ A := by
    intro d hd
    have hdI := (Finset.mem_filter.mp hd).1
    have hdre : 0 < (tribonacciUnit ^ d).re := by
      simpa using (Finset.mem_filter.mp hd).2
    rw [Finset.mem_filter]
    refine ⟨hdI, ?_⟩
    have hSr : 0 < (tribonacciSymTrace d : ℝ) := by
      rw [tribonacciSymTrace_real d]
      have h1 : 0 < tribonacciConst⁻¹ ^ d := by
        have := tribonacciConst_bounds.1; positivity
      have h2 : 0 < 2 * tribonacciSqrt ^ d * (tribonacciUnit ^ d).re := by
        have := tribonacciSqrt_props.2.2.1; positivity
      linarith
    exact_mod_cast hSr
  -- `A ⊆ B ∪ Z ∪ Icc 1 D₀`:
  have hA_sub : A ⊆ (B ∪ Z) ∪ Finset.Icc 1 D₀ := by
    intro d hd
    have hdI := (Finset.mem_filter.mp hd).1
    have hdS : 0 < (tribonacciSymTrace d : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hd).2
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hdD : d ≤ D₀
    · right; exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hdI).1, hdD⟩
    · push Not at hdD
      by_cases hre_pos : 0 < ((1 : ℂ) * tribonacciUnit ^ d).re
      · left; left; exact Finset.mem_filter.mpr ⟨hdI, hre_pos⟩
      · left; right
        refine Finset.mem_filter.mpr ⟨hdI, ?_⟩
        rw [one_mul] at hre_pos ⊢
        have hre_le0 : (tribonacciUnit ^ d).re ≤ 0 := not_lt.mp hre_pos
        rw [tribonacciSymTrace_real d] at hdS
        have hs_pos : 0 < 2 * tribonacciSqrt ^ d := by
          have := tribonacciSqrt_props.2.2.1; positivity
        have hneg_lt : -(tribonacciUnit ^ d).re <
            tribonacciConst⁻¹ ^ d / (2 * tribonacciSqrt ^ d) := by
          rw [lt_div_iff₀ hs_pos]; linarith
        have hlt_γ := lt_trans hneg_lt (htail_small d hdD.le)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hB_le_A : B.card ≤ A.card := Finset.card_le_card hB_sub_A
  have hA_le_B : A.card ≤ B.card + (M / N + 1) + D₀ := by
    have h1 := (Finset.card_le_card hA_sub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le B Z
    have h3 : (Finset.Icc 1 D₀).card = D₀ := by simp
    omega
  have hdiff_AB :
      |(A.card : ℝ) / (M : ℝ) - (B.card : ℝ) / (M : ℝ)| < ε / 2 := by
    have h0 : 0 ≤ (A.card : ℝ) / (M : ℝ) - (B.card : ℝ) / (M : ℝ) := by
      rw [← sub_div]
      have hABr : (B.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hB_le_A
      exact div_nonneg (by linarith) hM_pos.le
    rw [abs_of_nonneg h0, ← sub_div]
    have hsub_le : (A.card : ℝ) - (B.card : ℝ) ≤ (M : ℝ) / (N : ℝ) + ((D₀ + 1 : ℕ) : ℝ) := by
      have hc : (A.card : ℝ) ≤ ((B.card + (M / N + 1) + D₀ : ℕ) : ℝ) := by
        exact_mod_cast hA_le_B
      have hdiv_r : ((M / N : ℕ) : ℝ) ≤ (M : ℝ) / (N : ℝ) := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        rw [le_div_iff₀ hN_pos]; exact_mod_cast Nat.div_mul_le_self M N
      push_cast at hc ⊢
      linarith
    have hq_le : ((A.card : ℝ) - (B.card : ℝ)) / (M : ℝ) ≤
        1 / (N : ℝ) + ((D₀ + 1 : ℕ) : ℝ) / (M : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hsub_le hM_pos.le
      have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      have heq : ((M : ℝ) / (N : ℝ) + ((D₀ + 1 : ℕ) : ℝ)) / (M : ℝ) =
          1 / (N : ℝ) + ((D₀ + 1 : ℕ) : ℝ) / (M : ℝ) := by
        field_simp [hM_ne, hN_ne]
      linarith
    have hD_lt : ((D₀ + 1 : ℕ) : ℝ) / (M : ℝ) < ε / 4 := by
      have hM_gt : 4 * ((D₀ + 1 : ℕ) : ℝ) / ε < (M : ℝ) := by
        have h1 : ⌊4 * ((D₀ + 1 : ℕ) : ℝ) / ε⌋₊ + 1 ≤ M := by omega
        have h1r : ((⌊4 * ((D₀ + 1 : ℕ) : ℝ) / ε⌋₊ : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by
          exact_mod_cast h1
        linarith [Nat.lt_floor_add_one (4 * ((D₀ + 1 : ℕ) : ℝ) / ε)]
      rw [div_lt_div_iff₀ hM_pos (by norm_num)]
      have := (div_lt_iff₀ hε).mp hM_gt
      linarith
    linarith
  have hB_dist := hM₁ M hM_ge1
  rw [Real.dist_eq] at hB_dist ⊢
  have htri := abs_add_le ((A.card : ℝ) / (M : ℝ) - (B.card : ℝ) / (M : ℝ))
    ((B.card : ℝ) / (M : ℝ) - (1 / 2 : ℝ))
  have hsum_eq :
      ((A.card : ℝ) / (M : ℝ) - (B.card : ℝ) / (M : ℝ)) +
        ((B.card : ℝ) / (M : ℝ) - (1 / 2 : ℝ)) =
      (A.card : ℝ) / (M : ℝ) - (1 / 2 : ℝ) := by ring
  rw [hsum_eq] at htri
  linarith

/-! ## Section 3: Unconditional Settlement of `(2 n / 5, n]` and Non-Weakening `(0, 2 n / 5]` Reduction -/

/-- Tribonacci fractional-part ratio sum `𝒯(n) = ∑_{1 ≤ k ≤ n} {T_n / T_k}`
(`arXiv:2607.20960v1`, §7, p. 11). -/
noncomputable def tribonacciFractSum (n : ℕ) : ℝ :=
  (Finset.Icc 1 n).sum (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))

/-- Single fractional-part summand `{T_n / T_k}`. -/
noncomputable def tribonacciFractTerm (n k : ℕ) : ℝ :=
  Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ))

/-- Exact fractional-part evaluation from a small nonzero integer remainder `R` modulo `D > 0`:
- if `0 < R` and `(R : ℝ) / (D : ℝ) ≤ η < 1`, then `{N / D} ≤ η`;
- if `R < 0` and `(-R : ℝ) / (D : ℝ) ≤ η < 1`, then `1 - η ≤ {N / D}`. -/
private theorem int_fract_of_dvd_sub_small {N D R : ℤ} {η : ℝ}
    (hD : 0 < D) (hdvd : D ∣ (N - R)) (hη : η < 1) :
    (0 < R → (R : ℝ) / (D : ℝ) ≤ η → Int.fract ((N : ℝ) / (D : ℝ)) ≤ η) ∧
    (R < 0 → (-(R : ℝ)) / (D : ℝ) ≤ η → 1 - η ≤ Int.fract ((N : ℝ) / (D : ℝ))) := by
  have hDr_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hDr_ne : (D : ℝ) ≠ 0 := ne_of_gt hDr_pos
  rcases hdvd with ⟨q, hq⟩
  have hN_eq : (N : ℝ) = (q : ℝ) * (D : ℝ) + (R : ℝ) := by
    have : N = D * q + R := by linarith
    have hc : (N : ℝ) = ((D * q + R : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at hc; linarith
  constructor
  · intro hR_pos hle
    have hRr_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
    have hdiv : (N : ℝ) / (D : ℝ) = (R : ℝ) / (D : ℝ) + (q : ℝ) := by
      rw [hN_eq]; field_simp [hDr_ne]; ring
    rw [hdiv, Int.fract_add_intCast]
    have h0 : 0 ≤ (R : ℝ) / (D : ℝ) := div_nonneg hRr_pos.le hDr_pos.le
    have hlt1 : (R : ℝ) / (D : ℝ) < 1 := lt_of_le_of_lt hle hη
    rw [Int.fract_eq_self.mpr ⟨h0, hlt1⟩]
    exact hle
  · intro hR_neg hle
    have hRr_neg : (R : ℝ) < 0 := by exact_mod_cast hR_neg
    have hdiv : (N : ℝ) / (D : ℝ) = (1 + (R : ℝ) / (D : ℝ)) + ((q - 1 : ℤ) : ℝ) := by
      rw [hN_eq]; push_cast; field_simp [hDr_ne]; ring
    rw [hdiv, Int.fract_add_intCast]
    rw [neg_div] at hle
    have h0 : 0 ≤ 1 + (R : ℝ) / (D : ℝ) := by linarith
    have hlt1 : 1 + (R : ℝ) / (D : ℝ) < 1 := by
      have : (R : ℝ) / (D : ℝ) < 0 := div_neg_of_neg_of_pos hRr_neg hDr_pos
      linarith
    rw [Int.fract_eq_self.mpr ⟨h0, hlt1⟩]
    linarith

/-- Helper: `s ^ (-B) → 0` quantitatively via `(4 / 3)^B > B / 3`: for any `θ > 0`, there exists
`B ≥ 1` such that `tribonacciSqrt ^ (-(B : ℤ)) < θ`. -/
private theorem exists_sqrt_neg_zpow_lt {θ : ℝ} (hθ : 0 < θ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ z : ℤ, z ≤ -(B : ℤ) → tribonacciSqrt ^ z < θ := by
  have hs_gt := tribonacciSqrt_props.1
  have hs_pos := tribonacciSqrt_props.2.2.1
  -- Since `s > 4/3 = 1 + 1/3`, `s^B ≥ 1 + B / 3 > B / 3`:
  have hbern : ∀ m : ℕ, 1 + (m : ℝ) / 3 ≤ tribonacciSqrt ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ t ih =>
      rw [pow_succ]
      push_cast
      have ht0 : 0 ≤ (t : ℝ) / 3 := by positivity
      have hprod : (1 + (t : ℝ) / 3) * (4 / 3 : ℝ) ≤ tribonacciSqrt ^ t * tribonacciSqrt :=
        mul_le_mul ih hs_gt.le (by positivity) (pow_nonneg hs_pos.le t)
      nlinarith
  set B : ℕ := ⌊3 / θ⌋₊ + 2
  refine ⟨B, by omega, ?_⟩
  intro z hz
  have hB_gt : 3 / θ < (B : ℝ) := by
    dsimp [B]; push_cast; linarith [Nat.lt_floor_add_one (3 / θ)]
  have hsB_gt : 1 / θ < tribonacciSqrt ^ B := by
    have h1 := hbern B
    have hdiv3 : 1 / θ = (3 / θ) / 3 := by ring
    linarith
  have hsB_inv : tribonacciSqrt ^ (-(B : ℤ)) < θ := by
    rw [zpow_neg, zpow_natCast]
    have hsB_pos : 0 < tribonacciSqrt ^ B := pow_pos hs_pos B
    rw [inv_lt_comm₀ hsB_pos hθ]
    simpa [one_div] using hsB_gt
  have hz_le : tribonacciSqrt ^ z ≤ tribonacciSqrt ^ (-(B : ℤ)) :=
    zpow_le_zpow_right₀ (by linarith : (1 : ℝ) ≤ tribonacciSqrt) hz
  exact lt_of_le_of_lt hz_le hsB_inv

/-- Pointwise upper-half fractional-part concentration lemma: for `n - d = k`, `B ≤ d ≤ n - n / 2 - B`,
if `s^(-z) < min (η / 16) (γ / 4)` for all `z ≥ B` and `γ < σ * (ζ^d).re` (`σ ∈ {-1, 1}`), then
`{T_n / T_k} ≤ η` (when `σ = -1`) and `1 - η ≤ {T_n / T_k}` (when `σ = 1`). -/
private theorem upperHalf_pointwise_fract_bound
    {n d B : ℕ} {η γ σ : ℝ}
    (hB1 : 1 ≤ B) (hη_lt : η < 1 / 2) (hγ_pos : 0 < γ)
    (hσ : σ = -1 ∨ σ = 1)
    (hB_pow : ∀ z : ℤ, z ≤ -(B : ℤ) → tribonacciSqrt ^ z < min (η / 16) (γ / 4))
    (hd_lo : B ≤ d) (hd_hi : d ≤ (n - n / 2) - B)
    (hd_str : γ < σ * (tribonacciUnit ^ d).re) :
    if σ = -1 then tribonacciFractTerm n (n - d) ≤ η
    else 1 - η ≤ tribonacciFractTerm n (n - d) := by
  set k : ℕ := n - d
  have hk_hi : k ≤ n := Nat.sub_le n d
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hnd : n - k = d := by dsimp [k]; omega
  have hrem_eq := tribonacciModRem_spectral_eq hk_hi
  rw [hnd] at hrem_eq
  have hs_pos := tribonacciSqrt_props.2.2.1
  have hs_ne : tribonacciSqrt ≠ 0 := ne_of_gt hs_pos
  have hc1_lo := tribonacciMainCoeff_bounds.1
  have hc1_hi := tribonacciMainCoeff_bounds.2
  have hexp_gap1 : (2 * (n : ℤ) - 3 * (k : ℤ)) - (3 * (k : ℤ) - (n : ℤ)) ≤ -(B : ℤ) := by
    dsimp [k]; omega
  have hexp_gap2 : (-(n : ℤ)) - (3 * (k : ℤ) - (n : ℤ)) ≤ -(B : ℤ) := by
    dsimp [k]; omega
  have hexp_den1 : (3 * (k : ℤ) - (n : ℤ)) - 2 * (k : ℤ) ≤ -(B : ℤ) := by
    dsimp [k]; omega
  have hexp_den2 : (2 * (n : ℤ) - 3 * (k : ℤ)) - 2 * (k : ℤ) ≤ -(B : ℤ) := by
    dsimp [k]; omega
  have hexp_den3 : (-(n : ℤ)) - 2 * (k : ℤ) ≤ -(B : ℤ) := by
    dsimp [k]; omega
  set E₁ : ℝ := tribonacciSqrt ^ (3 * (k : ℤ) - (n : ℤ))
  have hE₁_pos : 0 < E₁ := zpow_pos hs_pos _
  set sub₂ : ℝ := 2 * tribonacciSqrt ^ (2 * (n : ℤ) - 3 * (k : ℤ)) *
    (tribonacciOscCoeff * tribonacciUnit ^ k).re
  set sub₃ : ℝ := 2 * tribonacciSqrt ^ (-(n : ℤ)) *
    (tribonacciOscCoeff * tribonacciUnit ^ (2 * (k : ℤ) - (n : ℤ))).re
  have hu_k : cNormSq (tribonacciUnit ^ k) = 1 := by
    rw [cNormSq_pow, tribonacciUnit_cNormSq, one_pow]
  have hu_m : cNormSq (tribonacciUnit ^ (2 * (k : ℤ) - (n : ℤ))) = 1 :=
    cNormSq_zpow_of_eq_1 tribonacciUnit_cNormSq _
  have hsub₂_raw : |sub₂| ≤ tribonacciSqrt ^ (2 * (n : ℤ) - 3 * (k : ℤ)) := by
    dsimp [sub₂]
    have ho_le := abs_re_osc_mul_unit_le hu_k
    have hzp_pos : 0 < tribonacciSqrt ^ (2 * (n : ℤ) - 3 * (k : ℤ)) := zpow_pos hs_pos _
    have hrew : 2 * tribonacciSqrt ^ (2 * (n : ℤ) - 3 * (k : ℤ)) *
        (tribonacciOscCoeff * tribonacciUnit ^ k).re =
        tribonacciSqrt ^ (2 * (n : ℤ) - 3 * (k : ℤ)) *
          (2 * (tribonacciOscCoeff * tribonacciUnit ^ k).re) := by ring
    rw [hrew, abs_mul, abs_of_pos hzp_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left ho_le hzp_pos.le).trans_eq (mul_one _)
  have hsub₃_raw : |sub₃| ≤ tribonacciSqrt ^ (-(n : ℤ)) := by
    dsimp [sub₃]
    have ho_le := abs_re_osc_mul_unit_le hu_m
    have hzp_pos : 0 < tribonacciSqrt ^ (-(n : ℤ)) := zpow_pos hs_pos _
    have hrew : 2 * tribonacciSqrt ^ (-(n : ℤ)) *
        (tribonacciOscCoeff * tribonacciUnit ^ (2 * (k : ℤ) - (n : ℤ))).re =
        tribonacciSqrt ^ (-(n : ℤ)) *
          (2 * (tribonacciOscCoeff * tribonacciUnit ^ (2 * (k : ℤ) - (n : ℤ))).re) := by ring
    rw [hrew, abs_mul, abs_of_pos hzp_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left ho_le hzp_pos.le).trans_eq (mul_one _)
  have hsub₂_abs : |sub₂| < (γ / 4) * E₁ := by
    calc |sub₂|
        ≤ tribonacciSqrt ^ (2 * (n : ℤ) - 3 * (k : ℤ)) := hsub₂_raw
      _ = tribonacciSqrt ^ ((2 * (n : ℤ) - 3 * (k : ℤ)) - (3 * (k : ℤ) - (n : ℤ))) * E₁ := by
          dsimp [E₁]; rw [← zpow_add₀ hs_ne]; congr 1; ring
      _ < (γ / 4) * E₁ :=
          mul_lt_mul_of_pos_right (lt_min_iff.mp (hB_pow _ hexp_gap1)).2 hE₁_pos
  have hsub₃_abs : |sub₃| < (γ / 4) * E₁ := by
    calc |sub₃|
        ≤ tribonacciSqrt ^ (-(n : ℤ)) := hsub₃_raw
      _ = tribonacciSqrt ^ ((-(n : ℤ)) - (3 * (k : ℤ) - (n : ℤ))) * E₁ := by
          dsimp [E₁]; rw [← zpow_add₀ hs_ne]; congr 1; ring
      _ < (γ / 4) * E₁ :=
          mul_lt_mul_of_pos_right (lt_min_iff.mp (hB_pow _ hexp_gap2)).2 hE₁_pos
  set D₀ : ℝ := tribonacciSqrt ^ (2 * (k : ℤ))
  have hD₀_pos : 0 < D₀ := zpow_pos hs_pos _
  have hη_pos : 0 < η := by
    have hlt := (lt_min_iff.mp (hB_pow (-(B : ℤ)) (le_refl _))).1
    have hpos : 0 < tribonacciSqrt ^ (-(B : ℤ)) := zpow_pos hs_pos _
    linarith
  have hTk_ge : (1 / 4 : ℝ) * D₀ ≤ (tribonacciFwd k : ℝ) := by
    have hsand := (tribonacciFwd_exp_sandwich hk1).1
    have hsq : tribonacciConst ^ k = D₀ := by
      have h2k : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; rfl
      dsimp [D₀]
      rw [← tribonacciSqrt_props.2.2.2, ← pow_mul, ← h2k, zpow_natCast]
    rwa [hsq] at hsand
  have hTk_pos_r : (0 : ℝ) < (tribonacciFwd k : ℝ) := lt_of_lt_of_le (by positivity) hTk_ge
  have hTk_pos_z : (0 : ℤ) < (tribonacciFwd k : ℤ) := by exact_mod_cast hTk_pos_r
  have hrem_abs_le : |(tribonacciModRem n k : ℝ)| / (tribonacciFwd k : ℝ) ≤ η := by
    have hterm1_abs :
        |-2 * tribonacciMainCoeff * E₁ * (tribonacciUnit ^ d).re| ≤ (η / 16) * D₀ := by
      have hre1 : |(tribonacciUnit ^ d).re| ≤ 1 :=
        abs_re_le_of_cNormSq_eq_1 (by rw [cNormSq_pow, tribonacciUnit_cNormSq, one_pow])
      have h2c1 : |-2 * tribonacciMainCoeff| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hmul1 : |-2 * tribonacciMainCoeff * E₁ * (tribonacciUnit ^ d).re| ≤ E₁ := by
        rw [abs_mul, abs_mul, abs_of_pos hE₁_pos]
        have hm := mul_le_mul_of_nonneg_right h2c1 hE₁_pos.le
        rw [one_mul] at hm
        exact (mul_le_mul hm hre1 (abs_nonneg _) hE₁_pos.le).trans_eq (mul_one _)
      calc |-2 * tribonacciMainCoeff * E₁ * (tribonacciUnit ^ d).re|
          ≤ E₁ := hmul1
        _ = tribonacciSqrt ^ ((3 * (k : ℤ) - (n : ℤ)) - 2 * (k : ℤ)) * D₀ := by
            dsimp [E₁, D₀]; rw [← zpow_add₀ hs_ne]; congr 1; ring
        _ ≤ (η / 16) * D₀ :=
            mul_le_mul_of_nonneg_right (lt_min_iff.mp (hB_pow _ hexp_den1)).1.le hD₀_pos.le
    have hterm2_abs : |sub₂| ≤ (η / 16) * D₀ := by
      calc |sub₂|
          ≤ tribonacciSqrt ^ (2 * (n : ℤ) - 3 * (k : ℤ)) := hsub₂_raw
        _ = tribonacciSqrt ^ ((2 * (n : ℤ) - 3 * (k : ℤ)) - 2 * (k : ℤ)) * D₀ := by
            dsimp [D₀]; rw [← zpow_add₀ hs_ne]; congr 1; ring
        _ ≤ (η / 16) * D₀ :=
            mul_le_mul_of_nonneg_right (lt_min_iff.mp (hB_pow _ hexp_den2)).1.le hD₀_pos.le
    have hterm3_abs : |sub₃| ≤ (η / 16) * D₀ := by
      calc |sub₃|
          ≤ tribonacciSqrt ^ (-(n : ℤ)) := hsub₃_raw
        _ = tribonacciSqrt ^ ((-(n : ℤ)) - 2 * (k : ℤ)) * D₀ := by
            dsimp [D₀]; rw [← zpow_add₀ hs_ne]; congr 1; ring
        _ ≤ (η / 16) * D₀ :=
            mul_le_mul_of_nonneg_right (lt_min_iff.mp (hB_pow _ hexp_den3)).1.le hD₀_pos.le
    have htot : |(tribonacciModRem n k : ℝ)| ≤ (3 * η / 16) * D₀ := by
      have hrw : (tribonacciModRem n k : ℝ) =
          -2 * tribonacciMainCoeff * E₁ * (tribonacciUnit ^ d).re - sub₂ - sub₃ := hrem_eq
      rw [hrw]
      have h1 := abs_sub (-2 * tribonacciMainCoeff * E₁ * (tribonacciUnit ^ d).re - sub₂) sub₃
      have h2 := abs_sub (-2 * tribonacciMainCoeff * E₁ * (tribonacciUnit ^ d).re) sub₂
      linarith
    rw [div_le_iff₀ hTk_pos_r]
    have hmul := mul_le_mul_of_nonneg_left hTk_ge hη_pos.le
    have hηD : 0 < η * D₀ := mul_pos hη_pos hD₀_pos
    linarith
  have hfract := int_fract_of_dvd_sub_small hTk_pos_z (tribonacciModRem_dvd_sub hk_hi)
    (by linarith : η < 1)
  rcases hσ with rfl | rfl
  · simp only [↓reduceIte]
    have hneg : γ < -(tribonacciUnit ^ d).re := by linarith
    have ha : 2 * (3 / 10 : ℝ) * E₁ < 2 * tribonacciMainCoeff * E₁ :=
      mul_lt_mul_of_pos_right (by linarith) hE₁_pos
    have h1 := mul_lt_mul'' ha hneg (by positivity) (by positivity)
    have hlead_gt : (3 / 5 : ℝ) * γ * E₁ <
        -2 * tribonacciMainCoeff * E₁ * (tribonacciUnit ^ d).re := by linarith
    have hrem_pos_r : 0 < (tribonacciModRem n k : ℝ) := by
      have hrw : (tribonacciModRem n k : ℝ) =
          -2 * tribonacciMainCoeff * E₁ * (tribonacciUnit ^ d).re - sub₂ - sub₃ := hrem_eq
      rw [hrw]
      linarith [(abs_lt.mp hsub₂_abs).2, (abs_lt.mp hsub₃_abs).2,
        show (0 : ℝ) < γ * E₁ from mul_pos hγ_pos hE₁_pos]
    have hrem_pos : 0 < tribonacciModRem n k := by exact_mod_cast hrem_pos_r
    rw [abs_of_pos hrem_pos_r] at hrem_abs_le
    exact hfract.1 hrem_pos hrem_abs_le
  · simp only [show (1 : ℝ) ≠ -1 by norm_num, ↓reduceIte]
    have hpos_re : γ < (tribonacciUnit ^ d).re := by linarith
    have ha : 2 * (3 / 10 : ℝ) * E₁ < 2 * tribonacciMainCoeff * E₁ :=
      mul_lt_mul_of_pos_right (by linarith) hE₁_pos
    have h1 := mul_lt_mul'' ha hpos_re (by positivity) (by positivity)
    have hlead_lt : -2 * tribonacciMainCoeff * E₁ * (tribonacciUnit ^ d).re <
        -(3 / 5 : ℝ) * γ * E₁ := by linarith
    have hrem_neg_r : (tribonacciModRem n k : ℝ) < 0 := by
      have hrw : (tribonacciModRem n k : ℝ) =
          -2 * tribonacciMainCoeff * E₁ * (tribonacciUnit ^ d).re - sub₂ - sub₃ := hrem_eq
      rw [hrw]
      linarith [(abs_lt.mp hsub₂_abs).1, (abs_lt.mp hsub₃_abs).1,
        show (0 : ℝ) < γ * E₁ from mul_pos hγ_pos hE₁_pos]
    have hrem_neg : tribonacciModRem n k < 0 := by exact_mod_cast hrem_neg_r
    rw [abs_of_neg hrem_neg_r] at hrem_abs_le
    exact hfract.2 hrem_neg hrem_abs_le

/-- **Upper-Half `(n / 2, n]` Near-`{0, 1}` Equidistribution Dichotomy**:
For every `η ∈ (0, 1 / 2)` and `δ > 0`, for all sufficiently large `n`:
`# {k ∈ (n / 2, n] : {T_n / T_k} ≤ η} ≥ (1 / 4 - δ) n` and
`# {k ∈ (n / 2, n] : 1 - η ≤ {T_n / T_k}} ≥ (1 / 4 - δ) n`. -/
theorem tribonacciFract_upperHalf_near01_counts {η δ : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < 1 / 2) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ((1 / 4 : ℝ) - δ) * (n : ℝ) ≤
        (((Finset.Icc (n / 2 + 1) n).filter
          (fun k => tribonacciFractTerm n k ≤ η)).card : ℝ) ∧
      ((1 / 4 : ℝ) - δ) * (n : ℝ) ≤
        (((Finset.Icc (n / 2 + 1) n).filter
          (fun k => 1 - η ≤ tribonacciFractTerm n k)).card : ℝ) := by
  suffices hboth : ∀ σ : ℝ, (σ = -1 ∨ σ = 1) →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ((1 / 4 : ℝ) - δ) * (n : ℝ) ≤
          (((Finset.Icc (n / 2 + 1) n).filter
            (fun k => if σ = -1 then tribonacciFractTerm n k ≤ η
                      else 1 - η ≤ tribonacciFractTerm n k)).card : ℝ) by
    obtain ⟨N₁, hN₁⟩ := hboth (-1) (Or.inl rfl)
    obtain ⟨N₂, hN₂⟩ := hboth 1 (Or.inr rfl)
    refine ⟨max N₁ N₂, fun n hn => ⟨?_, ?_⟩⟩
    · simpa using hN₁ n ((le_max_left _ _).trans hn)
    · simpa [show (1 : ℝ) ≠ -1 by norm_num] using hN₂ n ((le_max_right _ _).trans hn)
  intro σ hσ
  have hσ_ne : ((σ : ℂ)) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  set N : ℕ := ⌊4 / δ⌋₊ + 2
  have hN2 : 2 ≤ N := by omega
  have h1_N : 1 / (N : ℝ) < δ / 4 := by
    have hgt : 4 / δ < (N : ℝ) := by
      dsimp [N]; push_cast; linarith [Nat.lt_floor_add_one (4 / δ)]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have := (div_lt_iff₀ hδ).mp hgt
    linarith
  set γ : ℝ := sliverWidth N
  have hγ_pos : 0 < γ := sliverWidth_pos N
  obtain ⟨B, hB1, hB_pow⟩ := exists_sqrt_neg_zpow_lt (lt_min (by positivity : 0 < η / 16)
    (by positivity : 0 < γ / 4))
  have hdens := tribonacciUnit_re_pos_density hσ_ne
  rw [Metric.tendsto_atTop] at hdens
  obtain ⟨M₁, hM₁⟩ := hdens (δ / 2) (by positivity)
  set N₀ : ℕ := max (2 * M₁ + 4) (⌊16 * ((B + 2 : ℕ) : ℝ) / δ⌋₊ + 4 * B + 8)
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_M1 : 2 * M₁ + 4 ≤ n := (le_max_left _ _).trans hn
  have hn_B : ⌊16 * ((B + 2 : ℕ) : ℝ) / δ⌋₊ + 4 * B + 8 ≤ n := (le_max_right _ _).trans hn
  set M : ℕ := n - n / 2
  have hM_ge_M1 : M₁ ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 1 ≤ M := by omega
    exact_mod_cast this
  let P := (Finset.Icc 1 M).filter (fun d => 0 < ((σ : ℂ) * tribonacciUnit ^ d).re)
  let Z := (Finset.Icc 1 M).filter (fun d => |((1 : ℂ) * tribonacciUnit ^ d).re| ≤ γ)
  have hZ : Z.card ≤ M / N + 1 := sliver_card_le cNormSq_one hN2 M
  have hP_dist := hM₁ M hM_ge_M1
  rw [Real.dist_eq] at hP_dist
  have hP_lb : ((1 / 2 : ℝ) - δ / 2) * (M : ℝ) ≤ (P.card : ℝ) := by
    have h1 := (abs_lt.mp hP_dist).1
    exact (le_div_iff₀ hM_pos).mp (by linarith)
  let G := (Finset.Icc B (M - B)).filter (fun d => γ < σ * (tribonacciUnit ^ d).re)
  have hP_sub : P ⊆ ((G ∪ Z) ∪ Finset.Icc 1 B) ∪ Finset.Icc (M - B + 1) M := by
    intro d hd
    have hd_mem := (Finset.mem_filter.mp hd).1
    have hdI := Finset.mem_Icc.mp hd_mem
    have hdpos : 0 < σ * (tribonacciUnit ^ d).re := by
      simpa [complex_ofReal_mul_re] using (Finset.mem_filter.mp hd).2
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
    by_cases hd_lo : d ≤ B
    · left; right; exact Finset.mem_Icc.mpr ⟨hdI.1, hd_lo⟩
    · by_cases hd_hi : M - B < d
      · right; exact Finset.mem_Icc.mpr ⟨by omega, hdI.2⟩
      · by_cases hγ_lt : γ < σ * (tribonacciUnit ^ d).re
        · left; left; left
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hγ_lt⟩
        · left; left; right
          refine Finset.mem_filter.mpr ⟨hd_mem, ?_⟩
          rw [one_mul]
          rcases hσ with rfl | rfl
          · exact abs_le.mpr ⟨by linarith, by linarith⟩
          · exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hP_card_le : P.card ≤ G.card + (M / N + 1) + B + B := by
    have h1 := (Finset.card_le_card hP_sub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (G ∪ Z) (Finset.Icc 1 B)
    have h3 := Finset.card_union_le G Z
    have hc1 : (Finset.Icc 1 B).card = B := by simp
    have hc2 : (Finset.Icc (M - B + 1) M).card ≤ B := by rw [Nat.card_Icc]; omega
    omega
  let Target := (Finset.Icc (n / 2 + 1) n).filter
    (fun k => if σ = -1 then tribonacciFractTerm n k ≤ η
              else 1 - η ≤ tribonacciFractTerm n k)
  have hG_le_Target : G.card ≤ Target.card := by
    refine Finset.card_le_card_of_injOn (fun d => n - d) ?_ ?_
    · intro d hd
      have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      have hd_str := (Finset.mem_filter.mp hd).2
      simp only [Target, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩,
        upperHalf_pointwise_fract_bound hB1 hη_lt hγ_pos hσ hB_pow hdI.1 hdI.2 hd_str⟩
    · intro a ha b hb hab
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      dsimp at hab
      omega
  have hT_ge_r :
      (P.card : ℝ) - (M : ℝ) / (N : ℝ) - ((2 * B + 1 : ℕ) : ℝ) ≤ (Target.card : ℝ) := by
    have hc : (P.card : ℝ) ≤ ((Target.card + (M / N + 1) + B + B : ℕ) : ℝ) :=
      by exact_mod_cast (hP_card_le.trans (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right hG_le_Target _) _) _))
    have hdiv_r : ((M / N : ℕ) : ℝ) ≤ (M : ℝ) / (N : ℝ) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [le_div_iff₀ hN_pos]; exact_mod_cast Nat.div_mul_le_self M N
    push_cast at hc ⊢
    linarith
  have hMN_lt : (M : ℝ) / (N : ℝ) ≤ (δ / 4) * (M : ℝ) := by
    have : (M : ℝ) / (N : ℝ) = (1 / (N : ℝ)) * (M : ℝ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h1_N.le hM_pos.le
  have h2B_lt : ((2 * B + 1 : ℕ) : ℝ) < (δ / 4) * (n : ℝ) := by
    have h1 : ⌊16 * ((B + 2 : ℕ) : ℝ) / δ⌋₊ + 1 ≤ n := by omega
    have h1r : ((⌊16 * ((B + 2 : ℕ) : ℝ) / δ⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    have hn_gt : 16 * ((B + 2 : ℕ) : ℝ) / δ < (n : ℝ) := by
      linarith [Nat.lt_floor_add_one (16 * ((B + 2 : ℕ) : ℝ) / δ)]
    have := (div_lt_iff₀ hδ).mp hn_gt
    push_cast at this ⊢
    linarith
  have hM_ge_half : (n : ℝ) / 2 ≤ (M : ℝ) := by
    have : n ≤ 2 * M := by omega
    have hr : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast this
    linarith
  by_cases hδ_big : (1 / 4 : ℝ) ≤ δ
  · have hnonpos : ((1 / 4 : ℝ) - δ) * (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact hnonpos.trans (Nat.cast_nonneg _)
  · push Not at hδ_big
    have hc_pos : 0 < (1 / 2 : ℝ) - 3 * δ / 4 := by linarith
    have hmul_half : ((1 / 2 : ℝ) - 3 * δ / 4) * ((n : ℝ) / 2) ≤
        ((1 / 2 : ℝ) - 3 * δ / 4) * (M : ℝ) :=
      mul_le_mul_of_nonneg_left hM_ge_half hc_pos.le
    push_cast at h2B_lt hT_ge_r
    linarith

/-- Pointwise intermediate-slice `(2 n / 5, n / 2]` concentration lemma: for
`2 n / 5 + B + 1 ≤ k ≤ n / 2 - B`, if `s^(-z) < min (η / 16) (r * γ / 2)` for all `z ≥ B` and
`r * γ < σ * (c_2 * ζ^k).re` (`σ ∈ {-1, 1}`, `r > 0`, `γ > 0`), then `{T_n / T_k} ≤ η` (when
`σ = -1`) and `1 - η ≤ {T_n / T_k}` (when `σ = 1`). -/
private theorem midSlice_pointwise_fract_bound
    {n k B : ℕ} {η r γ σ : ℝ}
    (hB1 : 1 ≤ B) (hη_lt : η < 1 / 2) (hr_pos : 0 < r) (hγ_pos : 0 < γ)
    (hσ : σ = -1 ∨ σ = 1)
    (hB_pow : ∀ z : ℤ, z ≤ -(B : ℤ) → tribonacciSqrt ^ z < min (η / 16) (r * γ / 2))
    (hk_lo : 2 * n / 5 + B + 1 ≤ k) (hk_hi : k ≤ n / 2 - B)
    (hk_str : r * γ < σ * (tribonacciOscCoeff * tribonacciUnit ^ k).re) :
    if σ = -1 then tribonacciFractTerm n k ≤ η
    else 1 - η ≤ tribonacciFractTerm n k := by
  have hk_hi_n : k ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have hrem_eq := tribonacciModRem_spectral_eq hk_hi_n
  have hs_pos := tribonacciSqrt_props.2.2.1
  have hs_ne : tribonacciSqrt ≠ 0 := ne_of_gt hs_pos
  have hexp_gap1 : (3 * (k : ℤ) - (n : ℤ)) - (2 * (n : ℤ) - 3 * (k : ℤ)) ≤ -(B : ℤ) := by omega
  have hexp_gap3 : (-(n : ℤ)) - (2 * (n : ℤ) - 3 * (k : ℤ)) ≤ -(B : ℤ) := by omega
  have hexp_den1 : (3 * (k : ℤ) - (n : ℤ)) - 2 * (k : ℤ) ≤ -(B : ℤ) := by omega
  have hexp_den2 : (2 * (n : ℤ) - 3 * (k : ℤ)) - 2 * (k : ℤ) ≤ -(B : ℤ) := by omega
  have hexp_den3 : (-(n : ℤ)) - 2 * (k : ℤ) ≤ -(B : ℤ) := by omega
  set E₂ : ℝ := tribonacciSqrt ^ (2 * (n : ℤ) - 3 * (k : ℤ))
  have hE₂_pos : 0 < E₂ := zpow_pos hs_pos _
  set sub₁ : ℝ := 2 * tribonacciMainCoeff * tribonacciSqrt ^ (3 * (k : ℤ) - (n : ℤ)) *
    (tribonacciUnit ^ (n - k)).re
  set sub₃ : ℝ := 2 * tribonacciSqrt ^ (-(n : ℤ)) *
    (tribonacciOscCoeff * tribonacciUnit ^ (2 * (k : ℤ) - (n : ℤ))).re
  have hsub₁_raw : |sub₁| ≤ tribonacciSqrt ^ (3 * (k : ℤ) - (n : ℤ)) := by
    dsimp [sub₁]
    have hre1 : |(tribonacciUnit ^ (n - k)).re| ≤ 1 :=
      abs_re_le_of_cNormSq_eq_1 (by rw [cNormSq_pow, tribonacciUnit_cNormSq, one_pow])
    have h2c1 : |2 * tribonacciMainCoeff| ≤ 1 := by
      have := tribonacciMainCoeff_bounds.1
      have := tribonacciMainCoeff_bounds.2
      rw [abs_le]; constructor <;> linarith
    have hzp_pos : 0 < tribonacciSqrt ^ (3 * (k : ℤ) - (n : ℤ)) := zpow_pos hs_pos _
    rw [abs_mul, abs_mul, abs_of_pos hzp_pos]
    have hm := mul_le_mul_of_nonneg_right h2c1 hzp_pos.le
    rw [one_mul] at hm
    exact (mul_le_mul hm hre1 (abs_nonneg _) hzp_pos.le).trans_eq (mul_one _)
  have hsub₃_raw : |sub₃| ≤ tribonacciSqrt ^ (-(n : ℤ)) := by
    dsimp [sub₃]
    have hu_m : cNormSq (tribonacciUnit ^ (2 * (k : ℤ) - (n : ℤ))) = 1 :=
      cNormSq_zpow_of_eq_1 tribonacciUnit_cNormSq _
    have ho_le := abs_re_osc_mul_unit_le hu_m
    have hzp_pos : 0 < tribonacciSqrt ^ (-(n : ℤ)) := zpow_pos hs_pos _
    have hrew : 2 * tribonacciSqrt ^ (-(n : ℤ)) *
        (tribonacciOscCoeff * tribonacciUnit ^ (2 * (k : ℤ) - (n : ℤ))).re =
        tribonacciSqrt ^ (-(n : ℤ)) *
          (2 * (tribonacciOscCoeff * tribonacciUnit ^ (2 * (k : ℤ) - (n : ℤ))).re) := by ring
    rw [hrew, abs_mul, abs_of_pos hzp_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left ho_le hzp_pos.le).trans_eq (mul_one _)
  have hsub₁_abs : |sub₁| < (r * γ / 2) * E₂ := by
    calc |sub₁|
        ≤ tribonacciSqrt ^ (3 * (k : ℤ) - (n : ℤ)) := hsub₁_raw
      _ = tribonacciSqrt ^ ((3 * (k : ℤ) - (n : ℤ)) - (2 * (n : ℤ) - 3 * (k : ℤ))) * E₂ := by
          dsimp [E₂]; rw [← zpow_add₀ hs_ne]; congr 1; ring
      _ < (r * γ / 2) * E₂ :=
          mul_lt_mul_of_pos_right (lt_min_iff.mp (hB_pow _ hexp_gap1)).2 hE₂_pos
  have hsub₃_abs : |sub₃| < (r * γ / 2) * E₂ := by
    calc |sub₃|
        ≤ tribonacciSqrt ^ (-(n : ℤ)) := hsub₃_raw
      _ = tribonacciSqrt ^ ((-(n : ℤ)) - (2 * (n : ℤ) - 3 * (k : ℤ))) * E₂ := by
          dsimp [E₂]; rw [← zpow_add₀ hs_ne]; congr 1; ring
      _ < (r * γ / 2) * E₂ :=
          mul_lt_mul_of_pos_right (lt_min_iff.mp (hB_pow _ hexp_gap3)).2 hE₂_pos
  set D₀ : ℝ := tribonacciSqrt ^ (2 * (k : ℤ))
  have hD₀_pos : 0 < D₀ := zpow_pos hs_pos _
  have hη_pos : 0 < η := by
    have hlt := (lt_min_iff.mp (hB_pow (-(B : ℤ)) (le_refl _))).1
    have hpos : 0 < tribonacciSqrt ^ (-(B : ℤ)) := zpow_pos hs_pos _
    linarith
  have hTk_ge : (1 / 4 : ℝ) * D₀ ≤ (tribonacciFwd k : ℝ) := by
    have hsand := (tribonacciFwd_exp_sandwich hk1).1
    have hsq : tribonacciConst ^ k = D₀ := by
      have h2k : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; rfl
      dsimp [D₀]
      rw [← tribonacciSqrt_props.2.2.2, ← pow_mul, ← h2k, zpow_natCast]
    rwa [hsq] at hsand
  have hTk_pos_r : (0 : ℝ) < (tribonacciFwd k : ℝ) := lt_of_lt_of_le (by positivity) hTk_ge
  have hTk_pos_z : (0 : ℤ) < (tribonacciFwd k : ℤ) := by exact_mod_cast hTk_pos_r
  have hrem_abs_le : |(tribonacciModRem n k : ℝ)| / (tribonacciFwd k : ℝ) ≤ η := by
    have ht1 : |sub₁| ≤ (η / 16) * D₀ := by
      calc |sub₁|
          ≤ tribonacciSqrt ^ (3 * (k : ℤ) - (n : ℤ)) := hsub₁_raw
        _ = tribonacciSqrt ^ ((3 * (k : ℤ) - (n : ℤ)) - 2 * (k : ℤ)) * D₀ := by
            dsimp [D₀]; rw [← zpow_add₀ hs_ne]; congr 1; ring
        _ ≤ (η / 16) * D₀ :=
            mul_le_mul_of_nonneg_right (lt_min_iff.mp (hB_pow _ hexp_den1)).1.le hD₀_pos.le
    have ht2 : |2 * E₂ * (tribonacciOscCoeff * tribonacciUnit ^ k).re| ≤ (η / 16) * D₀ := by
      have hu_k : cNormSq (tribonacciUnit ^ k) = 1 := by
        rw [cNormSq_pow, tribonacciUnit_cNormSq, one_pow]
      have ho_le := abs_re_osc_mul_unit_le hu_k
      have hle1 : |2 * E₂ * (tribonacciOscCoeff * tribonacciUnit ^ k).re| ≤ E₂ := by
        have hrew : 2 * E₂ * (tribonacciOscCoeff * tribonacciUnit ^ k).re =
            E₂ * (2 * (tribonacciOscCoeff * tribonacciUnit ^ k).re) := by ring
        rw [hrew, abs_mul, abs_of_pos hE₂_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (mul_le_mul_of_nonneg_left ho_le hE₂_pos.le).trans_eq (mul_one _)
      calc |2 * E₂ * (tribonacciOscCoeff * tribonacciUnit ^ k).re|
          ≤ E₂ := hle1
        _ = tribonacciSqrt ^ ((2 * (n : ℤ) - 3 * (k : ℤ)) - 2 * (k : ℤ)) * D₀ := by
            dsimp [E₂, D₀]; rw [← zpow_add₀ hs_ne]; congr 1; ring
        _ ≤ (η / 16) * D₀ :=
            mul_le_mul_of_nonneg_right (lt_min_iff.mp (hB_pow _ hexp_den2)).1.le hD₀_pos.le
    have ht3 : |sub₃| ≤ (η / 16) * D₀ := by
      calc |sub₃|
          ≤ tribonacciSqrt ^ (-(n : ℤ)) := hsub₃_raw
        _ = tribonacciSqrt ^ ((-(n : ℤ)) - 2 * (k : ℤ)) * D₀ := by
            dsimp [D₀]; rw [← zpow_add₀ hs_ne]; congr 1; ring
        _ ≤ (η / 16) * D₀ :=
            mul_le_mul_of_nonneg_right (lt_min_iff.mp (hB_pow _ hexp_den3)).1.le hD₀_pos.le
    have htot : |(tribonacciModRem n k : ℝ)| ≤ (3 * η / 16) * D₀ := by
      have hrw : (tribonacciModRem n k : ℝ) =
          -sub₁ - (2 * E₂ * (tribonacciOscCoeff * tribonacciUnit ^ k).re) - sub₃ := by
        rw [hrem_eq]; dsimp [sub₁, E₂, sub₃]; ring
      rw [hrw]
      have h1 := abs_sub (-sub₁ - (2 * E₂ * (tribonacciOscCoeff * tribonacciUnit ^ k).re)) sub₃
      have h2 := abs_sub (-sub₁) (2 * E₂ * (tribonacciOscCoeff * tribonacciUnit ^ k).re)
      rw [abs_neg] at h2
      linarith
    rw [div_le_iff₀ hTk_pos_r]
    have hmul := mul_le_mul_of_nonneg_left hTk_ge hη_pos.le
    have hηD : 0 < η * D₀ := mul_pos hη_pos hD₀_pos
    linarith
  have hfract := int_fract_of_dvd_sub_small hTk_pos_z (tribonacciModRem_dvd_sub hk_hi_n)
    (by linarith : η < 1)
  have hrw_rem : (tribonacciModRem n k : ℝ) =
      -sub₁ - 2 * E₂ * (tribonacciOscCoeff * tribonacciUnit ^ k).re - sub₃ := by
    rw [hrem_eq]; dsimp [sub₁, E₂, sub₃]; ring
  rcases hσ with rfl | rfl
  · simp only [↓reduceIte]
    have hneg : r * γ < -(tribonacciOscCoeff * tribonacciUnit ^ k).re := by linarith
    have hmul := mul_lt_mul_of_pos_left hneg (by positivity : 0 < 2 * E₂)
    have hlead_gt : 2 * r * γ * E₂ < -2 * E₂ * (tribonacciOscCoeff * tribonacciUnit ^ k).re := by
      linarith
    have hrem_pos_r : 0 < (tribonacciModRem n k : ℝ) := by
      rw [hrw_rem]
      linarith [(abs_lt.mp hsub₁_abs).2, (abs_lt.mp hsub₃_abs).2,
        show (0 : ℝ) < r * γ * E₂ from mul_pos (mul_pos hr_pos hγ_pos) hE₂_pos]
    have hrem_pos : 0 < tribonacciModRem n k := by exact_mod_cast hrem_pos_r
    rw [abs_of_pos hrem_pos_r] at hrem_abs_le
    exact hfract.1 hrem_pos hrem_abs_le
  · simp only [show (1 : ℝ) ≠ -1 by norm_num, ↓reduceIte]
    have hpos_re : r * γ < (tribonacciOscCoeff * tribonacciUnit ^ k).re := by linarith
    have hmul := mul_lt_mul_of_pos_left hpos_re (by positivity : 0 < 2 * E₂)
    have hlead_lt : -2 * E₂ * (tribonacciOscCoeff * tribonacciUnit ^ k).re < -2 * r * γ * E₂ := by
      linarith
    have hrem_neg_r : (tribonacciModRem n k : ℝ) < 0 := by
      rw [hrw_rem]
      linarith [(abs_lt.mp hsub₁_abs).1, (abs_lt.mp hsub₃_abs).1,
        show (0 : ℝ) < r * γ * E₂ from mul_pos (mul_pos hr_pos hγ_pos) hE₂_pos]
    have hrem_neg : tribonacciModRem n k < 0 := by exact_mod_cast hrem_neg_r
    rw [abs_of_neg hrem_neg_r] at hrem_abs_le
    exact hfract.2 hrem_neg hrem_abs_le

/-- **Intermediate Phase-Transition Slice `(2 n / 5, n / 2]` Near-`{0, 1}` Dichotomy**:
For every `η ∈ (0, 1 / 2)` and `δ > 0`, for all sufficiently large `n`:
`# {k ∈ (2 n / 5, n / 2] : {T_n / T_k} ≤ η} ≥ (1 / 20 - δ) n` and
`# {k ∈ (2 n / 5, n / 2] : 1 - η ≤ {T_n / T_k}} ≥ (1 / 20 - δ) n`. -/
theorem tribonacciFract_midSlice_near01_counts {η δ : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < 1 / 2) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ((1 / 20 : ℝ) - δ) * (n : ℝ) ≤
        (((Finset.Icc (2 * n / 5 + 1) (n / 2)).filter
          (fun k => tribonacciFractTerm n k ≤ η)).card : ℝ) ∧
      ((1 / 20 : ℝ) - δ) * (n : ℝ) ≤
        (((Finset.Icc (2 * n / 5 + 1) (n / 2)).filter
          (fun k => 1 - η ≤ tribonacciFractTerm n k)).card : ℝ) := by
  suffices hboth : ∀ σ : ℝ, (σ = -1 ∨ σ = 1) →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ((1 / 20 : ℝ) - δ) * (n : ℝ) ≤
          (((Finset.Icc (2 * n / 5 + 1) (n / 2)).filter
            (fun k => if σ = -1 then tribonacciFractTerm n k ≤ η
                      else 1 - η ≤ tribonacciFractTerm n k)).card : ℝ) by
    obtain ⟨N₁, hN₁⟩ := hboth (-1) (Or.inl rfl)
    obtain ⟨N₂, hN₂⟩ := hboth 1 (Or.inr rfl)
    refine ⟨max N₁ N₂, fun n hn => ⟨?_, ?_⟩⟩
    · simpa using hN₁ n ((le_max_left _ _).trans hn)
    · simpa [show (1 : ℝ) ≠ -1 by norm_num] using hN₂ n ((le_max_right _ _).trans hn)
  intro σ hσ
  set w : ℂ := ((σ : ℂ)) * tribonacciOscCoeff
  have hw_ne : w ≠ 0 := by
    dsimp [w]
    have hσc : ((σ : ℂ)) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    exact mul_ne_zero hσc tribonacciOscCoeff_ne_zero
  have hwnorm_pos : 0 < cNormSq w := cNormSq_pos_of_ne_zero hw_ne
  set r : ℝ := Real.sqrt (cNormSq w)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hwnorm_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  set u : ℂ := ((r⁻¹ : ℝ) : ℂ) * w
  have hu_norm : cNormSq u = 1 := by
    dsimp [u]
    rw [cNormSq_mul]
    have hcr : cNormSq ((r⁻¹ : ℝ) : ℂ) = (r ^ 2)⁻¹ := by dsimp [cNormSq]; simp [inv_pow]
    rw [hcr, Real.sq_sqrt hwnorm_pos.le, inv_mul_cancel₀ (ne_of_gt hwnorm_pos)]
  set N : ℕ := ⌊4 / δ⌋₊ + 2
  have hN2 : 2 ≤ N := by omega
  have h1_N : 1 / (N : ℝ) < δ / 4 := by
    have hgt : 4 / δ < (N : ℝ) := by
      dsimp [N]; push_cast; linarith [Nat.lt_floor_add_one (4 / δ)]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have := (div_lt_iff₀ hδ).mp hgt
    linarith
  set γ : ℝ := sliverWidth N
  have hγ_pos : 0 < γ := sliverWidth_pos N
  obtain ⟨B, hB1, hB_pow⟩ := exists_sqrt_neg_zpow_lt (lt_min (by positivity : 0 < η / 16)
    (by positivity : 0 < r * γ / 2))
  have hdens := tribonacciUnit_re_pos_density hw_ne
  rw [Metric.tendsto_atTop] at hdens
  obtain ⟨M₁, hM₁⟩ := hdens (δ / 4) (by positivity)
  set N₀ : ℕ := max (5 * M₁ + 20) (⌊32 * ((B + 4 : ℕ) : ℝ) / δ⌋₊ + 20 * B + 40)
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_M1 : 5 * M₁ + 20 ≤ n := (le_max_left _ _).trans hn
  have hn_B : ⌊32 * ((B + 4 : ℕ) : ℝ) / δ⌋₊ + 20 * B + 40 ≤ n := (le_max_right _ _).trans hn
  set K₂ : ℕ := n / 2
  set K₁ : ℕ := 2 * n / 5
  have hK₁_ge : M₁ ≤ K₁ := by omega
  have hK₂_ge : M₁ ≤ K₂ := by omega
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by
    have : 1 ≤ K₁ := by omega
    exact_mod_cast this
  have hK₂_pos : (0 : ℝ) < (K₂ : ℝ) := by
    have : 1 ≤ K₂ := by omega
    exact_mod_cast this
  let P_all : ℕ → Finset ℕ := fun K =>
    (Finset.Icc 1 K).filter (fun k => 0 < (w * tribonacciUnit ^ k).re)
  have hd₂ := hM₁ K₂ hK₂_ge
  have hd₁ := hM₁ K₁ hK₁_ge
  rw [Real.dist_eq] at hd₂ hd₁
  have hP₂_lb : ((1 / 2 : ℝ) - δ / 4) * (K₂ : ℝ) ≤ ((P_all K₂).card : ℝ) :=
    (le_div_iff₀ hK₂_pos).mp (by linarith [(abs_lt.mp hd₂).1])
  have hP₁_ub : ((P_all K₁).card : ℝ) ≤ ((1 / 2 : ℝ) + δ / 4) * (K₁ : ℝ) :=
    (div_le_iff₀ hK₁_pos).mp (by linarith [(abs_lt.mp hd₁).2])
  let P_slice := (Finset.Icc (K₁ + 1) K₂).filter (fun k => 0 < (w * tribonacciUnit ^ k).re)
  have hP₂_sub : P_all K₂ ⊆ P_all K₁ ∪ P_slice := by
    intro k hk
    have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    have hkpos := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_union]
    by_cases hle : k ≤ K₁
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkI.1, hle⟩, hkpos⟩
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkI.2⟩, hkpos⟩
  have hP_slice_lb : (P_all K₂).card ≤ (P_all K₁).card + P_slice.card :=
    (Finset.card_le_card hP₂_sub).trans (Finset.card_union_le _ _)
  let Z := (Finset.Icc 1 K₂).filter (fun k => |(u * tribonacciUnit ^ k).re| ≤ γ)
  have hZ : Z.card ≤ K₂ / N + 1 := sliver_card_le hu_norm hN2 K₂
  let G := (Finset.Icc (K₁ + B + 1) (K₂ - B)).filter
    (fun k => r * γ < (w * tribonacciUnit ^ k).re)
  have hPs_sub :
      P_slice ⊆ ((G ∪ Z) ∪ Finset.Icc (K₁ + 1) (K₁ + B)) ∪ Finset.Icc (K₂ - B + 1) K₂ := by
    intro k hk
    have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    have hkpos := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
    by_cases hk_lo : k ≤ K₁ + B
    · left; right; exact Finset.mem_Icc.mpr ⟨hkI.1, hk_lo⟩
    · by_cases hk_hi : K₂ - B < k
      · right; exact Finset.mem_Icc.mpr ⟨by omega, hkI.2⟩
      · by_cases hstr : r * γ < (w * tribonacciUnit ^ k).re
        · left; left; left
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hstr⟩
        · left; left; right
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkI.2⟩, ?_⟩
          have huw : (u * tribonacciUnit ^ k).re = r⁻¹ * (w * tribonacciUnit ^ k).re := by
            have : u * tribonacciUnit ^ k = ((r⁻¹ : ℝ) : ℂ) * (w * tribonacciUnit ^ k) := by
              dsimp [u]; ring
            rw [this, complex_ofReal_mul_re]
          rw [huw]
          have h0 : 0 < r⁻¹ * (w * tribonacciUnit ^ k).re :=
            mul_pos (inv_pos.mpr hr_pos) hkpos
          have hle_γ : r⁻¹ * (w * tribonacciUnit ^ k).re ≤ γ := by
            have := mul_le_mul_of_nonneg_left (not_lt.mp hstr) (inv_pos.mpr hr_pos).le
            rwa [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul] at this
          exact abs_le.mpr ⟨by linarith, hle_γ⟩
  have hPs_card_le : P_slice.card ≤ G.card + (K₂ / N + 1) + B + B := by
    have h1 := (Finset.card_le_card hPs_sub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (G ∪ Z) (Finset.Icc (K₁ + 1) (K₁ + B))
    have h3 := Finset.card_union_le G Z
    have hc1 : (Finset.Icc (K₁ + 1) (K₁ + B)).card = B := by simp
    have hc2 : (Finset.Icc (K₂ - B + 1) K₂).card ≤ B := by rw [Nat.card_Icc]; omega
    omega
  let Target := (Finset.Icc (K₁ + 1) K₂).filter
    (fun k => if σ = -1 then tribonacciFractTerm n k ≤ η
              else 1 - η ≤ tribonacciFractTerm n k)
  have hG_sub_Target : G ⊆ Target := by
    intro k hk
    have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    have hk_str := (Finset.mem_filter.mp hk).2
    have hw_re : (w * tribonacciUnit ^ k).re =
        σ * (tribonacciOscCoeff * tribonacciUnit ^ k).re := by
      have : w * tribonacciUnit ^ k =
          ((σ : ℂ)) * (tribonacciOscCoeff * tribonacciUnit ^ k) := by dsimp [w]; ring
      rw [this, complex_ofReal_mul_re]
    rw [hw_re] at hk_str
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      midSlice_pointwise_fract_bound hB1 hη_lt hr_pos hγ_pos hσ hB_pow hkI.1 hkI.2 hk_str⟩
  have hG_le_T : G.card ≤ Target.card := Finset.card_le_card hG_sub_Target
  have hT_ge_r :
      ((P_all K₂).card : ℝ) - ((P_all K₁).card : ℝ) -
        (K₂ : ℝ) / (N : ℝ) - ((2 * B + 1 : ℕ) : ℝ) ≤ (Target.card : ℝ) := by
    have hc : (P_all K₂).card ≤ (P_all K₁).card + (Target.card + (K₂ / N + 1) + B + B) :=
      hP_slice_lb.trans (Nat.add_le_add_left
        (hPs_card_le.trans (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.add_le_add_right hG_le_T _) _) _)) _)
    have hcr : ((P_all K₂).card : ℝ) ≤
        (((P_all K₁).card + (Target.card + (K₂ / N + 1) + B + B) : ℕ) : ℝ) := by
      exact_mod_cast hc
    have hdiv_r : ((K₂ / N : ℕ) : ℝ) ≤ (K₂ : ℝ) / (N : ℝ) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [le_div_iff₀ hN_pos]; exact_mod_cast Nat.div_mul_le_self K₂ N
    push_cast at hcr ⊢
    linarith
  have hK₂_approx : (n : ℝ) / 2 - 1 ≤ (K₂ : ℝ) ∧ (K₂ : ℝ) ≤ (n : ℝ) / 2 := by
    have h1 : n ≤ 2 * K₂ + 1 := by dsimp [K₂]; omega
    have h2 : 2 * K₂ ≤ n := by dsimp [K₂]; omega
    have h1r : (n : ℝ) ≤ 2 * (K₂ : ℝ) + 1 := by exact_mod_cast h1
    have h2r : 2 * (K₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    constructor <;> linarith
  have hK₁_ub : (K₁ : ℝ) ≤ 2 * (n : ℝ) / 5 := by
    have h1 : 5 * K₁ ≤ 2 * n := by dsimp [K₁]; omega
    have h1r : 5 * (K₁ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
    linarith
  have hK₂N_le : (K₂ : ℝ) / (N : ℝ) ≤ (δ / 8) * (n : ℝ) := by
    have h1 : (K₂ : ℝ) / (N : ℝ) = (1 / (N : ℝ)) * (K₂ : ℝ) := by ring
    rw [h1]
    have h2 : (1 / (N : ℝ)) * (K₂ : ℝ) ≤ (δ / 4) * ((n : ℝ) / 2) :=
      mul_le_mul h1_N.le hK₂_approx.2 hK₂_pos.le (by positivity)
    linarith
  have hconst_lt : ((2 * B + 2 : ℕ) : ℝ) < (δ / 4) * (n : ℝ) := by
    have h1 : ⌊32 * ((B + 4 : ℕ) : ℝ) / δ⌋₊ + 1 ≤ n := by omega
    have h1r : ((⌊32 * ((B + 4 : ℕ) : ℝ) / δ⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    have hn_gt : 32 * ((B + 4 : ℕ) : ℝ) / δ < (n : ℝ) := by
      linarith [Nat.lt_floor_add_one (32 * ((B + 4 : ℕ) : ℝ) / δ)]
    have := (div_lt_iff₀ hδ).mp hn_gt
    push_cast at this ⊢
    linarith
  by_cases hδ_big : (1 / 20 : ℝ) ≤ δ
  · have hnonpos : ((1 / 20 : ℝ) - δ) * (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact hnonpos.trans (Nat.cast_nonneg _)
  · push Not at hδ_big
    have hc2_pos : 0 < (1 / 2 : ℝ) - δ / 4 := by linarith
    have hc1_pos : 0 < (1 / 2 : ℝ) + δ / 4 := by linarith
    have hlb2 : ((1 / 2 : ℝ) - δ / 4) * ((n : ℝ) / 2 - 1) ≤ ((P_all K₂).card : ℝ) :=
      (mul_le_mul_of_nonneg_left hK₂_approx.1 hc2_pos.le).trans hP₂_lb
    have hub1 : ((P_all K₁).card : ℝ) ≤ ((1 / 2 : ℝ) + δ / 4) * (2 * (n : ℝ) / 5) :=
      hP₁_ub.trans (mul_le_mul_of_nonneg_left hK₁_ub hc1_pos.le)
    push_cast at hconst_lt hT_ge_r
    linarith

/-- Generic slice-sum sandwich from near-`{0, 1}` lower counts on a slice `S_n` of size
`≤ α * n + 1`: if `# {f ≤ η} ≥ (β - δ) n` and `# {f ≥ 1 - η} ≥ (β - δ) n` (`α = 2 β`) for all
`η ∈ (0, 1/2)` and `δ > 0`, then `(∑_{k ∈ S_n} f_n k) / n → β`. -/
private theorem slice_sum_tendsto_of_near01_counts
    {S : ℕ → Finset ℕ} {α β : ℝ} (hα : α = 2 * β) (hβ_pos : 0 < β) (hα_le1 : α ≤ 1)
    (hcard_ub : ∀ n : ℕ, ((S n).card : ℝ) ≤ α * (n : ℝ) + 1)
    (hcounts : ∀ {η δ : ℝ}, 0 < η → η < 1 / 2 → 0 < δ →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        (β - δ) * (n : ℝ) ≤ (((S n).filter (fun k => tribonacciFractTerm n k ≤ η)).card : ℝ) ∧
        (β - δ) * (n : ℝ) ≤
          (((S n).filter (fun k => 1 - η ≤ tribonacciFractTerm n k)).card : ℝ)) :
    Tendsto
      (fun n : ℕ => ((S n).sum (fun k => tribonacciFractTerm n k)) / (n : ℝ))
      atTop (nhds β) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (ε / 4) (1 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_lt : η < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη_le_ε : η ≤ ε / 4 := min_le_left _ _
  set δ : ℝ := min (ε / 4) (β / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_ε : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_β : δ ≤ β / 2 := min_le_right _ _
  obtain ⟨N₁, hN₁⟩ := hcounts hη_pos hη_lt hδ_pos
  set N₀ : ℕ := max N₁ (⌊8 / ε⌋₊ + 4)
  refine ⟨N₀, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : ⌊8 / ε⌋₊ + 4 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  obtain ⟨hA_lb, hB_lb⟩ := hN₁ n hn1
  let A := (S n).filter (fun k => tribonacciFractTerm n k ≤ η)
  let B := (S n).filter (fun k => 1 - η ≤ tribonacciFractTerm n k)
  have hsum_lb : (β - δ) * (1 - η) * (n : ℝ) ≤ (S n).sum (fun k => tribonacciFractTerm n k) := by
    have hsub : B ⊆ S n := Finset.filter_subset _ _
    have hnonneg : ∀ k ∈ S n, k ∉ B → 0 ≤ tribonacciFractTerm n k :=
      fun _ _ _ => Int.fract_nonneg _
    have hB_sum : (B.card : ℝ) * (1 - η) ≤ B.sum (fun k => tribonacciFractTerm n k) := by
      have h1 : B.sum (fun _ => (1 - η)) ≤ B.sum (fun k => tribonacciFractTerm n k) :=
        Finset.sum_le_sum (fun _ hk => (Finset.mem_filter.mp hk).2)
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact h1
    have h1 := hB_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg)
    have h2 : (β - δ) * (n : ℝ) * (1 - η) ≤ (B.card : ℝ) * (1 - η) :=
      mul_le_mul_of_nonneg_right hB_lb (by linarith)
    linarith
  have hsum_ub : (S n).sum (fun k => tribonacciFractTerm n k) ≤
      ((S n).card : ℝ) - (1 - η) * (A.card : ℝ) := by
    let Ac := (S n).filter (fun k => ¬ (tribonacciFractTerm n k ≤ η))
    have hsplit : (S n).sum (fun k => tribonacciFractTerm n k) =
        A.sum (fun k => tribonacciFractTerm n k) + Ac.sum (fun k => tribonacciFractTerm n k) :=
      (Finset.sum_filter_add_sum_filter_not (S n) (fun k => tribonacciFractTerm n k ≤ η) _).symm
    have hcard_split : A.card + Ac.card = (S n).card :=
      card_filter_add_not (S n) (fun k => tribonacciFractTerm n k ≤ η)
    have hA_ub : A.sum (fun k => tribonacciFractTerm n k) ≤ (A.card : ℝ) * η := by
      have h1 : A.sum (fun k => tribonacciFractTerm n k) ≤ A.sum (fun _ => η) :=
        Finset.sum_le_sum (fun _ hk => (Finset.mem_filter.mp hk).2)
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact h1
    have hAc_ub : Ac.sum (fun k => tribonacciFractTerm n k) ≤ (Ac.card : ℝ) := by
      have h1 : Ac.sum (fun k => tribonacciFractTerm n k) ≤ Ac.sum (fun _ => (1 : ℝ)) :=
        Finset.sum_le_sum (fun _ _ => (Int.fract_lt_one _).le)
      simpa using h1
    have hAc_r : (Ac.card : ℝ) = ((S n).card : ℝ) - (A.card : ℝ) := by
      have hc : (A.card : ℝ) + (Ac.card : ℝ) = ((S n).card : ℝ) := by exact_mod_cast hcard_split
      linarith
    linarith
  have h2_div_n : 2 / (n : ℝ) < ε / 4 := by
    have hgt : 8 / ε < (n : ℝ) := by
      have h1 : ⌊8 / ε⌋₊ + 1 ≤ n := by omega
      have h1r : ((⌊8 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.lt_floor_add_one (8 / ε)]
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hq_lb : (β - δ) * (1 - η) ≤
        ((S n).sum (fun k => tribonacciFractTerm n k)) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]; linarith
    have hβ_sub : β - δ ≤ 1 := by linarith
    have hprod_le : (β - δ) * η ≤ 1 * (ε / 4) :=
      mul_le_mul hβ_sub hη_le_ε hη_pos.le (by norm_num)
    nlinarith
  · have hSc : ((S n).card : ℝ) ≤ α * (n : ℝ) + 1 := hcard_ub n
    have h1mη_pos : 0 < 1 - η := by linarith
    have hmulA : (1 - η) * ((β - δ) * (n : ℝ)) ≤ (1 - η) * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_left hA_lb h1mη_pos.le
    have hnum_ub : (S n).sum (fun k => tribonacciFractTerm n k) ≤
        (β + δ + (β - δ) * η) * (n : ℝ) + 1 := by
      nlinarith
    have hq_ub : ((S n).sum (fun k => tribonacciFractTerm n k)) / (n : ℝ) ≤
        β + δ + (β - δ) * η + 1 / (n : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hnum_ub hn_pos.le
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have heq : ((β + δ + (β - δ) * η) * (n : ℝ) + 1) / (n : ℝ) =
          β + δ + (β - δ) * η + 1 / (n : ℝ) := by field_simp [hn_ne]
      linarith
    have hβ_sub : β - δ ≤ 1 := by linarith
    have hprod_le : (β - δ) * η ≤ 1 * (ε / 4) :=
      mul_le_mul hβ_sub hη_le_ε hη_pos.le (by norm_num)
    have h1_n : 1 / (n : ℝ) < ε / 4 := by
      have : 1 / (n : ℝ) ≤ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hn_pos.le
      linarith
    linarith

/-- **Unconditional Upper-Half Settlement (`(n / 2, n]`)**:
`lim_{n → ∞} (1 / n) ∑_{k = ⌊n / 2⌋ + 1}^n {T_n / T_k} = 1 / 4`. -/
theorem tribonacciFractSum_upperHalf_tendsto :
    Tendsto
      (fun n : ℕ =>
        ((Finset.Icc (n / 2 + 1) n).sum
          (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))) / (n : ℝ))
      atTop (nhds (1 / 4 : ℝ)) :=
  slice_sum_tendsto_of_near01_counts
    (S := fun n => Finset.Icc (n / 2 + 1) n) (α := (1 / 2 : ℝ)) (β := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (fun n => by
      have hc : (Finset.Icc (n / 2 + 1) n).card = n - n / 2 := by simp
      rw [hc]
      have hnat : 2 * (n - n / 2) ≤ n + 1 := by omega
      have hr : (2 : ℝ) * ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hnat
      linarith)
    (fun hη1 hη2 hδ => tribonacciFract_upperHalf_near01_counts hη1 hη2 hδ)

/-- **Unconditional Intermediate Phase-Transition Slice Settlement (`(2 n / 5, n / 2]`)**:
`lim_{n → ∞} (1 / n) ∑_{k = ⌊2 n / 5⌋ + 1}^{⌊n / 2⌋} {T_n / T_k} = 1 / 20`. -/
theorem tribonacciFractSum_midSlice_tendsto :
    Tendsto
      (fun n : ℕ =>
        ((Finset.Icc (2 * n / 5 + 1) (n / 2)).sum
          (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))) / (n : ℝ))
      atTop (nhds (1 / 20 : ℝ)) :=
  slice_sum_tendsto_of_near01_counts
    (S := fun n => Finset.Icc (2 * n / 5 + 1) (n / 2)) (α := (1 / 10 : ℝ)) (β := (1 / 20 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (fun n => by
      have hc : (Finset.Icc (2 * n / 5 + 1) (n / 2)).card = n / 2 - 2 * n / 5 := by simp
      rw [hc]
      have hnat : 10 * (n / 2 - 2 * n / 5) ≤ n + 10 := by omega
      have hr : (10 : ℝ) * ((n / 2 - 2 * n / 5 : ℕ) : ℝ) ≤ (n : ℝ) + 10 := by exact_mod_cast hnat
      linarith)
    (fun hη1 hη2 hδ => tribonacciFract_midSlice_near01_counts hη1 hη2 hδ)

/-- **Unconditional Settlement of Three-Fifths `(2 n / 5, n]` of Cloitre's §7 Sum**:
`lim_{n → ∞} (1 / n) ∑_{k = ⌊2 n / 5⌋ + 1}^n {T_n / T_k} = 3 / 10`. -/
theorem tribonacciFractSum_above_2_div_5_tendsto :
    Tendsto
      (fun n : ℕ =>
        ((Finset.Icc (2 * n / 5 + 1) n).sum
          (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))) / (n : ℝ))
      atTop (nhds (3 / 10 : ℝ)) := by
  have hadd := tribonacciFractSum_midSlice_tendsto.add tribonacciFractSum_upperHalf_tendsto
  have h3_10 : (1 / 20 : ℝ) + (1 / 4 : ℝ) = (3 / 10 : ℝ) := by norm_num
  rw [h3_10] at hadd
  refine hadd.congr ?_
  intro n
  rw [← add_div]
  congr 1
  have hunion : Finset.Icc (2 * n / 5 + 1) (n / 2) ∪ Finset.Icc (n / 2 + 1) n =
      Finset.Icc (2 * n / 5 + 1) n := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc (2 * n / 5 + 1) (n / 2)) (Finset.Icc (n / 2 + 1) n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  rw [← Finset.sum_union hdisj, hunion]

private theorem icc_split_2_div_5 (n : ℕ) :
    tribonacciFractSum n =
      (Finset.Icc 1 (2 * n / 5)).sum
        (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ))) +
      (Finset.Icc (2 * n / 5 + 1) n).sum
        (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ))) := by
  dsimp [tribonacciFractSum]
  have hunion : Finset.Icc 1 (2 * n / 5) ∪ Finset.Icc (2 * n / 5 + 1) n = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (2 * n / 5)) (Finset.Icc (2 * n / 5 + 1) n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  rw [← hunion, Finset.sum_union hdisj]

/-- **Unconditional Asymptotic Window Bounds on Cloitre's Full Sum `𝒯(n)`**:
For every `ε > 0`, for all sufficiently large `n`,
`(3 / 10 - ε) n ≤ 𝒯(n) ≤ (7 / 10 + ε) n`. -/
theorem tribonacciFractSum_asymptotic_window {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ((3 / 10 : ℝ) - ε) * (n : ℝ) ≤ tribonacciFractSum n ∧
      tribonacciFractSum n ≤ ((7 / 10 : ℝ) + ε) * (n : ℝ) := by
  have hlim := tribonacciFractSum_above_2_div_5_tendsto
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N₁, hN₁⟩ := hlim ε hε
  refine ⟨max N₁ 1, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := (le_max_right _ _).trans hn
    exact_mod_cast this
  have hdist := hN₁ n hn1
  rw [Real.dist_eq, abs_lt] at hdist
  set S_top := (Finset.Icc (2 * n / 5 + 1) n).sum
    (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))
  set S_bot := (Finset.Icc 1 (2 * n / 5)).sum
    (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))
  have htop_lb : ((3 / 10 : ℝ) - ε) * (n : ℝ) ≤ S_top :=
    (le_div_iff₀ hn_pos).mp (by linarith [hdist.1])
  have htop_ub : S_top ≤ ((3 / 10 : ℝ) + ε) * (n : ℝ) :=
    (div_le_iff₀ hn_pos).mp (by linarith [hdist.2])
  have hbot_lb : 0 ≤ S_bot :=
    Finset.sum_nonneg (fun _ _ => Int.fract_nonneg _)
  have hbot_ub : S_bot ≤ (2 / 5 : ℝ) * (n : ℝ) := by
    have h1 : S_bot ≤ (Finset.Icc 1 (2 * n / 5)).sum (fun _ => (1 : ℝ)) :=
      Finset.sum_le_sum (fun _ _ => (Int.fract_lt_one _).le)
    simp at h1
    have h2 : 5 * (2 * n / 5) ≤ 2 * n := by omega
    have h2r : (5 : ℝ) * ((2 * n / 5 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h2
    linarith
  rw [icc_split_2_div_5 n]
  exact ⟨by linarith, by linarith⟩

/-- **Exact Non-Weakening Reduction of Cloitre's §7 Problem to the Lower `(0, 2 n / 5]` Range**:
`𝒯(n) - (1 / 2) n = o(n)` holds **if and only if**
`lim_{n → ∞} (1 / n) ∑_{k = 1}^{⌊2 n / 5⌋} {T_n / T_k} = 1 / 5`. -/
theorem tribonacciFractSum_lower_2_div_5_reduction :
    Asymptotics.IsLittleO atTop
      (fun n : ℕ => tribonacciFractSum n - (1 / 2 : ℝ) * (n : ℝ))
      (fun n : ℕ => (n : ℝ)) ↔
    Tendsto
      (fun n : ℕ =>
        ((Finset.Icc 1 (2 * n / 5)).sum
          (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))) / (n : ℝ))
      atTop (nhds (1 / 5 : ℝ)) := by
  have hiff : Asymptotics.IsLittleO atTop
      (fun n : ℕ => tribonacciFractSum n - (1 / 2 : ℝ) * (n : ℝ))
      (fun n : ℕ => (n : ℝ)) ↔
      Tendsto (fun n : ℕ => (tribonacciFractSum n - (1 / 2 : ℝ) * (n : ℝ)) / (n : ℝ))
        atTop (nhds 0) := by
    refine Asymptotics.isLittleO_iff_tendsto' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn h0
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hiff]
  set f_all : ℕ → ℝ := fun n => tribonacciFractSum n / (n : ℝ)
  set f_bot : ℕ → ℝ := fun n =>
    ((Finset.Icc 1 (2 * n / 5)).sum
      (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))) / (n : ℝ)
  set f_top : ℕ → ℝ := fun n =>
    ((Finset.Icc (2 * n / 5 + 1) n).sum
      (fun k => Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)))) / (n : ℝ)
  have hsplit_fn : ∀ n : ℕ, f_all n = f_bot n + f_top n := by
    intro n; dsimp [f_all, f_bot, f_top]; rw [icc_split_2_div_5 n, add_div]
  have htop := tribonacciFractSum_above_2_div_5_tendsto
  constructor
  · intro h0
    have hall : Tendsto f_all atTop (nhds (1 / 2 : ℝ)) := by
      have h1 := h0.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        exact ne_of_gt this
      dsimp [f_all]
      field_simp [hn_ne]
      ring
    have hsub := hall.sub htop
    have hval : (1 / 2 : ℝ) - (3 / 10 : ℝ) = (1 / 5 : ℝ) := by norm_num
    rw [hval] at hsub
    refine hsub.congr ?_
    intro n; rw [hsplit_fn n]; ring
  · intro hbot
    have hall := hbot.add htop
    have hval : (1 / 5 : ℝ) + (3 / 10 : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hval] at hall
    have hsub := hall.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      exact ne_of_gt this
    rw [← hsplit_fn n]
    dsimp [f_all]
    field_simp [hn_ne]

/-! ## Section 4: Linear `Ω(n)` Obstruction to Cloitre's Quotient-Profile Decomposition -/

/-- Universal bimodal `L¹` lower bound: if `A, B ⊆ S` are disjoint subsets with `f k ≤ η` on `A`
and `1 - η ≤ f k` on `B` (`η < 1 / 2`), then for **every** constant `c : ℝ`,
`∑_{k ∈ S} |f k - c| ≥ min(#A, #B) * (1 - 2 η)`. -/
private theorem bimodal_l1_deviation_ge
    {S A B : Finset ℕ} {f : ℕ → ℝ} {η : ℝ} (_hη : η < 1 / 2)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hdisj : Disjoint A B)
    (hA : ∀ k ∈ A, f k ≤ η) (hB : ∀ k ∈ B, 1 - η ≤ f k) (c : ℝ) :
    (min (A.card : ℝ) (B.card : ℝ)) * (1 - 2 * η) ≤ S.sum (fun k => |f k - c|) := by
  have hunion_sub : A ∪ B ⊆ S := Finset.union_subset hAS hBS
  have hsum_ge : A.sum (fun k => |f k - c|) + B.sum (fun k => |f k - c|) ≤
      S.sum (fun k => |f k - c|) := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hunion_sub (fun _ _ _ => abs_nonneg _)
  have hA_sum : (A.card : ℝ) * max (c - η) 0 ≤ A.sum (fun k => |f k - c|) := by
    have h1 : A.sum (fun _ => max (c - η) 0) ≤ A.sum (fun k => |f k - c|) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      have hfk := hA k hk
      exact max_le (by linarith [neg_abs_le (f k - c)]) (abs_nonneg _)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hB_sum : (B.card : ℝ) * max (1 - η - c) 0 ≤ B.sum (fun k => |f k - c|) := by
    have h1 : B.sum (fun _ => max (1 - η - c) 0) ≤ B.sum (fun k => |f k - c|) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      have hfk := hB k hk
      exact max_le (by linarith [le_abs_self (f k - c)]) (abs_nonneg _)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  set m : ℝ := min (A.card : ℝ) (B.card : ℝ)
  have hmA : m ≤ (A.card : ℝ) := min_le_left _ _
  have hmB : m ≤ (B.card : ℝ) := min_le_right _ _
  have hm1 : m * max (c - η) 0 ≤ (A.card : ℝ) * max (c - η) 0 :=
    mul_le_mul_of_nonneg_right hmA (le_max_right _ _)
  have hm2 : m * max (1 - η - c) 0 ≤ (B.card : ℝ) * max (1 - η - c) 0 :=
    mul_le_mul_of_nonneg_right hmB (le_max_right _ _)
  have hmax_sum : 1 - 2 * η ≤ max (c - η) 0 + max (1 - η - c) 0 := by
    have h1 := le_max_left (c - η) 0
    have h2 := le_max_left (1 - η - c) 0
    linarith
  have hm_nonneg : 0 ≤ m := le_min (by positivity) (by positivity)
  have hm_comb : m * (1 - 2 * η) ≤ m * max (c - η) 0 + m * max (1 - η - c) 0 := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hmax_sum hm_nonneg
  linarith

/-- **Linear `Ω(n)` Obstruction to Quotient-Profile Decompositions on `𝒯(n)`**:
For **every** sequence of quotient profiles `ω : ℕ → ℕ → ℝ` (even `n`-dependent!) and every
`ε > 0`, for all sufficiently large `n`,
`∑_{k = 1}^n |{T_n / T_k} - ω n (n / k)| ≥ (3 / 10 - ε) n`.
In particular, no profile `ω(⌊n / k⌋)` can approximate `{T_n / T_k}` within `o(n)` in `L¹` (or
equivalently without signed cancellation external to `⌊n / k⌋`). -/
theorem tribonacciFractSum_quotient_profile_obstruction
    (ω : ℕ → ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ((3 / 10 : ℝ) - ε) * (n : ℝ) ≤
        (Finset.Icc 1 n).sum
          (fun k => |Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)) - ω n (n / k)|) := by
  set η : ℝ := min (ε / 4) (1 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_lt : η < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη_le : η ≤ ε / 4 := min_le_left _ _
  set δ : ℝ := min (ε / 4) (1 / 40)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨N₁, hN₁⟩ := tribonacciFract_upperHalf_near01_counts hη_pos hη_lt hδ_pos
  obtain ⟨N₂, hN₂⟩ := tribonacciFract_midSlice_near01_counts hη_pos hη_lt hδ_pos
  refine ⟨max (max N₁ N₂) 10, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn10 : 10 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hU0, hU1⟩ := hN₁ n hn1
  obtain ⟨hM0, hM1⟩ := hN₂ n hn2
  let S_up := Finset.Icc (n / 2 + 1) n
  let S_mid := Finset.Icc (2 * n / 5 + 1) (n / 2)
  have hdiv_up : ∀ k ∈ S_up, n / k = 1 := by
    intro k hk
    have hkI := Finset.mem_Icc.mp hk
    have h1 : 1 ≤ n / k := Nat.div_pos hkI.2 (by omega)
    have h2 : n / k < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  have hdiv_mid : ∀ k ∈ S_mid, n / k = 2 := by
    intro k hk
    have hkI := Finset.mem_Icc.mp hk
    have h1 : 2 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h2 : n / k < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  have hdisj_slices : Disjoint S_mid S_up := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [S_mid, S_up, Finset.mem_Icc] at hk1 hk2
    omega
  have hsub_all : S_mid ∪ S_up ⊆ Finset.Icc 1 n := by
    intro k hk
    simp only [S_mid, S_up, Finset.mem_union, Finset.mem_Icc] at hk ⊢
    omega
  let AU := S_up.filter (fun k => tribonacciFractTerm n k ≤ η)
  let BU := S_up.filter (fun k => 1 - η ≤ tribonacciFractTerm n k)
  have hdisj_U : Disjoint AU BU := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    linarith
  have hU_dev := bimodal_l1_deviation_ge hη_lt (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hdisj_U
    (fun _ hk => (Finset.mem_filter.mp hk).2)
    (fun _ hk => (Finset.mem_filter.mp hk).2) (ω n 1)
  have hU_eq : S_up.sum (fun k => |tribonacciFractTerm n k - ω n 1|) =
      S_up.sum (fun k => |Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)) - ω n (n / k)|) := by
    refine Finset.sum_congr rfl ?_
    intro k hk; rw [hdiv_up k hk]; rfl
  let AM := S_mid.filter (fun k => tribonacciFractTerm n k ≤ η)
  let BM := S_mid.filter (fun k => 1 - η ≤ tribonacciFractTerm n k)
  have hdisj_M : Disjoint AM BM := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    linarith
  have hM_dev := bimodal_l1_deviation_ge hη_lt (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hdisj_M
    (fun _ hk => (Finset.mem_filter.mp hk).2)
    (fun _ hk => (Finset.mem_filter.mp hk).2) (ω n 2)
  have hM_eq : S_mid.sum (fun k => |tribonacciFractTerm n k - ω n 2|) =
      S_mid.sum (fun k => |Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)) - ω n (n / k)|) := by
    refine Finset.sum_congr rfl ?_
    intro k hk; rw [hdiv_mid k hk]; rfl
  have htot_ge :
      S_mid.sum (fun k => |tribonacciFractTerm n k - ω n 2|) +
        S_up.sum (fun k => |tribonacciFractTerm n k - ω n 1|) ≤
      (Finset.Icc 1 n).sum
        (fun k => |Int.fract ((tribonacciFwd n : ℝ) / (tribonacciFwd k : ℝ)) - ω n (n / k)|) := by
    rw [hM_eq, hU_eq, ← Finset.sum_union hdisj_slices]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun _ _ _ => abs_nonneg _)
  have hmin_U : ((1 / 4 : ℝ) - δ) * (n : ℝ) ≤ min (AU.card : ℝ) (BU.card : ℝ) :=
    le_min hU0 hU1
  have hmin_M : ((1 / 20 : ℝ) - δ) * (n : ℝ) ≤ min (AM.card : ℝ) (BM.card : ℝ) :=
    le_min hM0 hM1
  have h1m2η_pos : 0 < 1 - 2 * η := by linarith
  have hlb_U : ((1 / 4 : ℝ) - δ) * (n : ℝ) * (1 - 2 * η) ≤
      S_up.sum (fun k => |tribonacciFractTerm n k - ω n 1|) :=
    (mul_le_mul_of_nonneg_right hmin_U h1m2η_pos.le).trans hU_dev
  have hlb_M : ((1 / 20 : ℝ) - δ) * (n : ℝ) * (1 - 2 * η) ≤
      S_mid.sum (fun k => |tribonacciFractTerm n k - ω n 2|) :=
    (mul_le_mul_of_nonneg_right hmin_M h1m2η_pos.le).trans hM_dev
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hcoef_ge : (3 / 10 : ℝ) - ε ≤ ((1 / 4 : ℝ) - δ + ((1 / 20 : ℝ) - δ)) * (1 - 2 * η) := by
    have hδ_pos_le : δ ≤ 1 / 40 := min_le_right _ _
    nlinarith
  have hmul_n := mul_le_mul_of_nonneg_right hcoef_ge hn_nonneg
  linarith

end TruthMines.GaussCircleAndDirichletDivisor
