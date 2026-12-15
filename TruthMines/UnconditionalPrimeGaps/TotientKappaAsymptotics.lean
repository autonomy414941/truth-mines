import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Uniform Reciprocal-Totient Log-Moment Asymptotics via Möbius–Kappa Convolution

Unconditional, `tsum`-free 1D asymptotic engine for reciprocal-totient sums restricted to
squarefree integers coprime to an arbitrary squarefree wheel modulus `W`:

$$\sum_{\substack{1 \le r \le \lfloor Z \rfloor_+ \\ \mathrm{Squarefree}\, r,\; \gcd(r, W) = 1}}
  \frac{(\log r)^e}{\varphi(r)}
  = \frac{\varphi(W)}{W} \cdot \frac{(\log Z)^{e + 1}}{e + 1}
    + O_{\omega(W),\, e}\!\left((1 + \log Z)^e\right).$$

Crucially, the implied error constant depends **only** on `e` and an upper bound `ω_max` on
`W.primeFactors.card` (`ω(W) ≤ ω_max`), and is **100% independent of the size of the primes
dividing `W`**. In particular, for the Siegel-excised wheel `W' = W₀ * p_bad` (`p_bad > w₀`),
`ω(W') ≤ w₀ + 1`, so the asymptotic holds uniformly across arbitrarily large `p_bad` (including
`p_bad > Z`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open MeasureTheory

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Elementary `rpow`-Free Fourth-Root and Log-Power Helpers -/

/-- Algebraic fourth root `x^{1/4} = √(√x)` on `[0, ∞)`, avoiding `Real.rpow` overhead. -/
noncomputable def fourthRoot (x : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt x)

lemma fourthRoot_nonneg (x : ℝ) : 0 ≤ fourthRoot x :=
  Real.sqrt_nonneg _

lemma fourthRoot_pos {x : ℝ} (hx : 0 < x) : 0 < fourthRoot x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)

lemma fourthRoot_one : fourthRoot 1 = 1 := by
  simp [fourthRoot]

lemma fourthRoot_mono {x y : ℝ} (h : x ≤ y) : fourthRoot x ≤ fourthRoot y :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

lemma one_le_fourthRoot {x : ℝ} (hx : 1 ≤ x) : 1 ≤ fourthRoot x := by
  rw [← fourthRoot_one]
  exact fourthRoot_mono hx

lemma fourthRoot_mul {x y : ℝ} (hx : 0 ≤ x) :
    fourthRoot (x * y) = fourthRoot x * fourthRoot y := by
  unfold fourthRoot
  rw [Real.sqrt_mul hx, Real.sqrt_mul (Real.sqrt_nonneg x)]

lemma fourthRoot_sq {x : ℝ} (hx : 0 ≤ x) :
    fourthRoot (x ^ 2) = Real.sqrt x := by
  unfold fourthRoot
  rw [Real.sqrt_sq hx]

lemma fourthRoot_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (fourthRoot x) ^ 4 = x := by
  unfold fourthRoot
  have h1 : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x :=
    Real.sq_sqrt (Real.sqrt_nonneg x)
  calc (Real.sqrt (Real.sqrt x)) ^ 4
      = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt x) ^ 2 := by rw [h1]
    _ = x := Real.sq_sqrt hx

/-- Explicit uniform domination `(log x)^e ≤ 4^e * e! * x^{1/4}` for all `e : ℕ` and `x ≥ 1`. -/
theorem log_pow_le_mul_fourthRoot (e : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ e ≤ (((4 ^ e * e.factorial : ℕ) : ℝ)) * fourthRoot x := by
  have hx0 : 0 ≤ x := by linarith
  have hu1 : 1 ≤ fourthRoot x := one_le_fourthRoot hx
  have hu_pos : 0 < fourthRoot x := by linarith
  let t : ℝ := Real.log (fourthRoot x)
  have ht_nn : 0 ≤ t := Real.log_nonneg hu1
  have hlog_eq : Real.log x = 4 * t := by
    conv_lhs => rw [← fourthRoot_pow_four hx0]
    rw [Real.log_pow]
    norm_num [t]
  have hexp_t : Real.exp t = fourthRoot x := Real.exp_log hu_pos
  have hpow := Real.pow_div_factorial_le_exp t ht_nn e
  rw [hexp_t] at hpow
  have hfac_pos : (0 : ℝ) < (e.factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos e)
  have htle : t ^ e ≤ (e.factorial : ℝ) * fourthRoot x := by
    have := (div_le_iff₀ hfac_pos).mp hpow
    linarith
  rw [hlog_eq, mul_pow]
  push_cast
  calc (4 : ℝ) ^ e * t ^ e
      ≤ (4 : ℝ) ^ e * ((e.factorial : ℝ) * fourthRoot x) :=
        mul_le_mul_of_nonneg_left htle (by positivity)
    _ = ((4 : ℝ) ^ e * (e.factorial : ℝ)) * fourthRoot x := by ring

lemma div_fourthRoot_mul_log_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log x / fourthRoot x ≤ 4 := by
  have h1 := log_pow_le_mul_fourthRoot 1 hx
  simp only [pow_one, Nat.factorial_one, mul_one, Nat.cast_ofNat] at h1
  have hpos : 0 < fourthRoot x := fourthRoot_pos (by linarith)
  rwa [div_le_iff₀ hpos]

/-- Telescoping bound `∑_{b=1}^N 1 / b^2 ≤ 2` for all `N : ℕ`. -/
lemma sum_Icc_one_inv_sq_le_two (N : ℕ) :
    (∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / ((b : ℝ) ^ 2)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext b
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.cast_one, one_pow, div_one]
  have hsub : Finset.Icc 2 N ⊆ (Finset.range (N - 1)).map ⟨(· + 2), add_left_injective 2⟩ := by
    intro b hb
    rcases Finset.mem_Icc.mp hb with ⟨hb2, hbN⟩
    exact Finset.mem_map.mpr ⟨b - 2, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq
    (Finset.sum_map _ _ (fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)))
  have h2 : (∑ m ∈ Finset.range (N - 1), (1 : ℝ) / (((m + 2 : ℕ) : ℝ) ^ 2)) ≤
      (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) - (1 : ℝ) / (((N - 1) + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_sub' (fun j : ℕ => (1 : ℝ) / (((j + 1 : ℕ) : ℝ))) (N - 1)]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hj2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    have hstep : ((j + 1 + 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hstep]
    have hdiff : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ) =
        (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
      field_simp [hj1.ne', hj2.ne']
      push_cast; ring
    rw [hdiff]
    refine div_le_div_of_nonneg_left zero_le_one (mul_pos hj1 hj2) ?_
    have hle : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j + 1 ≤ j + 2)
    nlinarith
  have hnn : (0 : ℝ) ≤ (1 : ℝ) / (((N - 1) + 1 : ℕ) : ℝ) := by positivity
  dsimp only [Function.Embedding.coeFn_mk] at h1
  simp only [zero_add, Nat.cast_one, div_one] at h2
  linarith

/-- Telescoping bound `∑_{m=2}^M 1 / (m √m) ≤ 2` for all `M : ℕ`. -/
lemma sum_Icc_two_inv_mul_sqrt_le_two (M : ℕ) :
    (∑ m ∈ Finset.Icc 2 M, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))) ≤ 2 := by
  have hsub : Finset.Icc 2 M ⊆ (Finset.range M).map ⟨(· + 2), add_left_injective 2⟩ := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk2, hkM⟩
    exact Finset.mem_map.mpr ⟨k - 2, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq
    (Finset.sum_map _ _
      (fun m : ℕ => (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))))
  have h2 : (∑ j ∈ Finset.range M,
      (1 : ℝ) / (((j + 2 : ℕ) : ℝ) * Real.sqrt ((j + 2 : ℕ) : ℝ))) ≤
      2 / Real.sqrt ((0 + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_sub' (fun j : ℕ => 2 / Real.sqrt ((j + 1 : ℕ) : ℝ)) M]
    refine Finset.sum_le_sum (fun j _ => ?_)
    set a := Real.sqrt ((j + 1 : ℕ) : ℝ)
    set b := Real.sqrt ((j + 2 : ℕ) : ℝ)
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (j + 1))
    have hsq : b ^ 2 - a ^ 2 = 1 := by
      dsimp [a, b]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast; ring
    have hdiff : 2 / a - 2 / b = 2 / (a * b * (b + a)) := by
      have hba : 0 < b + a := by positivity
      field_simp [ha.ne', hb.ne', hba.ne']
      nlinarith
    have hj : j + 1 + 1 = j + 2 := by omega
    rw [hj, hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    have hb2 : b * b = ((j + 2 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hab hb.le]
  dsimp only [Function.Embedding.coeFn_mk] at h1
  simp only [zero_add, Nat.cast_one, Real.sqrt_one, div_one] at h2
  have hnn : (0 : ℝ) ≤ 2 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by positivity
  linarith

/-- Mean-value power difference bound `v^e - u^e ≤ e * v^{e - 1} * (v - u)` for `0 ≤ u ≤ v`. -/
lemma pow_sub_pow_le_mul_sub (e : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    v ^ e - u ^ e ≤ (e : ℝ) * v ^ (e - 1) * (v - u) := by
  induction e with
  | zero => simp
  | succ e ih =>
    simp only [Nat.add_sub_cancel]
    cases e with
    | zero => simp
    | succ k =>
      have hv : 0 ≤ v := le_trans hu huv
      have hdiff_nn : 0 ≤ v ^ (k + 1) - u ^ (k + 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ hu huv (k + 1))
      calc v ^ (k + 1 + 1) - u ^ (k + 1 + 1)
          = (v - u) * v ^ (k + 1) + u * (v ^ (k + 1) - u ^ (k + 1)) := by
            simp only [pow_succ]; ring
        _ ≤ (v - u) * v ^ (k + 1) + v * (v ^ (k + 1) - u ^ (k + 1)) := by
            linarith [mul_le_mul_of_nonneg_right huv hdiff_nn]
        _ ≤ (v - u) * v ^ (k + 1) + v * (((k + 1 : ℕ) : ℝ) * v ^ k * (v - u)) := by
            have hstep := mul_le_mul_of_nonneg_left ih hv
            simpa [Nat.add_sub_cancel] using add_le_add_left hstep ((v - u) * v ^ (k + 1))
        _ = ((k + 1 + 1 : ℕ) : ℝ) * v ^ (k + 1) * (v - u) := by
            rw [pow_succ' v k]
            push_cast; ring

private lemma intervalIntegral_log_pow_div_self (e : ℕ) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, (Real.log x) ^ e / x) =
      ((Real.log b) ^ (e + 1) - (Real.log a) ^ (e + 1)) / ((e : ℝ) + 1) := by
  let F : ℝ → ℝ := fun x => (Real.log x) ^ (e + 1) / ((e : ℝ) + 1)
  have he1 : ((e : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F ((Real.log x) ^ e / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hd := ((Real.hasDerivAt_log hx_pos.ne').pow (e + 1)).div_const ((e : ℝ) + 1)
    convert hd using 1
    push_cast
    field_simp [he1, hx_pos.ne']
  have hcont : ContinuousOn (fun x : ℝ => (Real.log x) ^ e / x) (Set.Icc a b) := by
    refine ((Real.continuousOn_log.mono ?_).pow e).div continuousOn_id (fun x hx => ?_)
    · intro x hx; simp; linarith [hx.1]
    · linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
  dsimp [F]
  ring

/-- **Uniform 1D Harmonic Log-Power Integral Approximation**:
For all `e : ℕ` and `Z ≥ 1`,
$$\left|\sum_{b=1}^{\lfloor Z \rfloor_+} \frac{(\log b)^e}{b}
  - \frac{(\log Z)^{e + 1}}{e + 1}\right|
  \;\le\; (2 e + 4) \, (1 + \log Z)^e.$$ -/
theorem sum_inv_mul_log_pow_approx (e : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) :
    |(∑ b ∈ Finset.Icc 1 ⌊Z⌋₊, (Real.log (b : ℝ)) ^ e / (b : ℝ)) -
        (Real.log Z) ^ (e + 1) / ((e : ℝ) + 1)| ≤
      (2 * (e : ℝ) + 4) * (1 + Real.log Z) ^ e := by
  let N : ℕ := ⌊Z⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hZ)
  have hNR_le_Z : (N : ℝ) ≤ Z := Nat.floor_le (by linarith)
  have hZ_lt_N1 : Z < (N : ℝ) + 1 := Nat.lt_floor_add_one Z
  have hlogZ_nn : 0 ≤ Real.log Z := Real.log_nonneg hZ
  let L : ℝ := 1 + Real.log Z
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hint_total : (∫ x in (1 : ℝ)..Z, (Real.log x) ^ e / x) =
      (Real.log Z) ^ (e + 1) / ((e : ℝ) + 1) := by
    rw [intervalIntegral_log_pow_div_self e le_rfl hZ]
    simp [Real.log_one, zero_pow (Nat.succ_ne_zero e)]
  have hint_N : (∫ x in (1 : ℝ)..(N : ℝ), (Real.log x) ^ e / x) =
      ∑ b ∈ Finset.Icc 1 (N - 1), ∫ x in (b : ℝ)..((b + 1 : ℕ) : ℝ), (Real.log x) ^ e / x := by
    rw [intervalIntegral_log_pow_div_self e le_rfl (by exact_mod_cast hN1)]
    simp only [Real.log_one, zero_pow (Nat.succ_ne_zero e), sub_zero]
    have hmap : Finset.Icc 1 (N - 1) =
        (Finset.range (N - 1)).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext b
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
      constructor
      · rintro ⟨hb1, hbN⟩
        exact ⟨b - 1, by omega, by dsimp; omega⟩
      · rintro ⟨j, hj, rfl⟩
        dsimp; omega
    rw [hmap, Finset.sum_map]
    have hcongr : ∀ j ∈ Finset.range (N - 1),
        (∫ x in (((j + 1 : ℕ) : ℝ))..(((j + 1 + 1 : ℕ) : ℝ)), (Real.log x) ^ e / x) =
          (Real.log (((j + 1 + 1 : ℕ) : ℝ))) ^ (e + 1) / ((e : ℝ) + 1) -
            (Real.log (((j + 1 : ℕ) : ℝ))) ^ (e + 1) / ((e : ℝ) + 1) := by
      intro j _
      rw [intervalIntegral_log_pow_div_self e
        (by exact_mod_cast (by omega : 1 ≤ j + 1))
        (by exact_mod_cast (by omega : j + 1 ≤ j + 1 + 1))]
      ring
    dsimp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl hcongr,
      Finset.sum_range_sub
        (fun j : ℕ => (Real.log (((j + 1 : ℕ) : ℝ))) ^ (e + 1) / ((e : ℝ) + 1)) (N - 1)]
    have hN_sub : (N - 1) + 1 = N := by omega
    rw [hN_sub]
    simp [Real.log_one, zero_pow (Nat.succ_ne_zero e)]
  have hunit_err : ∀ b ∈ Finset.Icc 1 (N - 1),
      |(Real.log (b : ℝ)) ^ e / (b : ℝ) -
          (∫ x in (b : ℝ)..((b + 1 : ℕ) : ℝ), (Real.log x) ^ e / x)| ≤
        (((e : ℝ) + 1) * L ^ e) / ((b : ℝ) ^ 2) := by
    intro b hb
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbN1⟩
    have hb_le_N : b + 1 ≤ N := by omega
    have hbR1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    have hbR_pos : (0 : ℝ) < (b : ℝ) := by linarith
    have hb1_le_Z : ((b + 1 : ℕ) : ℝ) ≤ Z :=
      le_trans (by exact_mod_cast hb_le_N) hNR_le_Z
    have hconst_int : (∫ _x in (b : ℝ)..((b + 1 : ℕ) : ℝ),
        (Real.log (b : ℝ)) ^ e / (b : ℝ)) = (Real.log (b : ℝ)) ^ e / (b : ℝ) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      push_cast; ring
    rw [← hconst_int]
    have hb_le_b1 : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ b)
    have hcont_f : ContinuousOn (fun x : ℝ => (Real.log x) ^ e / x)
        (Set.Icc (b : ℝ) ((b + 1 : ℕ) : ℝ)) := by
      refine ((Real.continuousOn_log.mono ?_).pow e).div continuousOn_id (fun x hx => ?_)
      · intro x hx; simp; linarith [hx.1]
      · linarith [hx.1]
    rw [← intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _)
      (hcont_f.intervalIntegrable_of_Icc hb_le_b1)]
    have hpt : ∀ x ∈ Set.Ioc (b : ℝ) ((b + 1 : ℕ) : ℝ),
        ‖(Real.log (b : ℝ)) ^ e / (b : ℝ) - (Real.log x) ^ e / x‖ ≤
          (((e : ℝ) + 1) * L ^ e) / ((b : ℝ) ^ 2) := by
      intro x hx
      rcases hx with ⟨hbx, hxb1⟩
      have hx_pos : 0 < x := lt_trans hbR_pos hbx
      have hx_le_Z : x ≤ Z := le_trans hxb1 hb1_le_Z
      have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg hbR1
      have hlog_mono : Real.log (b : ℝ) ≤ Real.log x := Real.log_le_log hbR_pos hbx.le
      have hlogx_le_L : Real.log x ≤ L := by
        have := Real.log_le_log hx_pos hx_le_Z
        dsimp [L]; linarith
      have hlog_diff : Real.log x - Real.log (b : ℝ) ≤ 1 / (b : ℝ) := by
        rw [← Real.log_div hx_pos.ne' hbR_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hbR_pos)
        have h2 : x / (b : ℝ) - 1 ≤ 1 / (b : ℝ) := by
          have hxb : x ≤ (b : ℝ) + 1 := by simpa using hxb1
          rw [div_sub_one hbR_pos.ne']
          exact div_le_div_of_nonneg_right (by linarith) hbR_pos.le
        linarith
      have hpow_diff : (Real.log x) ^ e - (Real.log (b : ℝ)) ^ e ≤
          (e : ℝ) * L ^ e * (1 / (b : ℝ)) := by
        have h1 := pow_sub_pow_le_mul_sub e hlogb_nn hlog_mono
        have h2 : (Real.log x) ^ (e - 1) ≤ L ^ e := by
          calc (Real.log x) ^ (e - 1)
              ≤ L ^ (e - 1) := pow_le_pow_left₀ (le_trans hlogb_nn hlog_mono) hlogx_le_L _
            _ ≤ L ^ e := pow_le_pow_right₀ (by dsimp [L]; linarith) (Nat.sub_le e 1)
        calc (Real.log x) ^ e - (Real.log (b : ℝ)) ^ e
            ≤ (e : ℝ) * (Real.log x) ^ (e - 1) * (Real.log x - Real.log (b : ℝ)) := h1
          _ ≤ (e : ℝ) * L ^ e * (1 / (b : ℝ)) := by
              have hsub_nn : 0 ≤ Real.log x - Real.log (b : ℝ) := sub_nonneg.mpr hlog_mono
              refine mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg e)) hlog_diff
                hsub_nn (by positivity)
      rw [Real.norm_eq_abs]
      have hsplit_diff :
          (Real.log (b : ℝ)) ^ e / (b : ℝ) - (Real.log x) ^ e / x =
            (Real.log (b : ℝ)) ^ e * (1 / (b : ℝ) - 1 / x) -
              ((Real.log x) ^ e - (Real.log (b : ℝ)) ^ e) / x := by
        field_simp [hbR_pos.ne', hx_pos.ne']
        ring
      rw [hsplit_diff]
      have hinv_diff_nn : 0 ≤ 1 / (b : ℝ) - 1 / x :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hbR_pos hbx.le)
      have hinv_diff_le : 1 / (b : ℝ) - 1 / x ≤ 1 / ((b : ℝ) ^ 2) := by
        have heq : 1 / (b : ℝ) - 1 / x = (x - (b : ℝ)) / ((b : ℝ) * x) := by
          field_simp [hbR_pos.ne', hx_pos.ne']
        rw [heq]
        have hxb : x - (b : ℝ) ≤ 1 := by
          have : x ≤ (b : ℝ) + 1 := by simpa using hxb1
          linarith
        calc (x - (b : ℝ)) / ((b : ℝ) * x)
            ≤ 1 / ((b : ℝ) * x) := div_le_div_of_nonneg_right hxb (by positivity)
          _ ≤ 1 / ((b : ℝ) ^ 2) := by
              rw [sq]
              exact div_le_div_of_nonneg_left zero_le_one (mul_pos hbR_pos hbR_pos)
                (mul_le_mul_of_nonneg_left hbx.le hbR_pos.le)
      have hterm1 : (Real.log (b : ℝ)) ^ e * (1 / (b : ℝ) - 1 / x) ≤ L ^ e / ((b : ℝ) ^ 2) := by
        have hlb : (Real.log (b : ℝ)) ^ e ≤ L ^ e :=
          pow_le_pow_left₀ hlogb_nn (le_trans hlog_mono hlogx_le_L) e
        calc (Real.log (b : ℝ)) ^ e * (1 / (b : ℝ) - 1 / x)
            ≤ L ^ e * (1 / ((b : ℝ) ^ 2)) :=
              mul_le_mul hlb hinv_diff_le hinv_diff_nn (by positivity)
          _ = L ^ e / ((b : ℝ) ^ 2) := by ring
      have hterm2_nn : 0 ≤ ((Real.log x) ^ e - (Real.log (b : ℝ)) ^ e) / x :=
        div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hlogb_nn hlog_mono e)) hx_pos.le
      have hterm2 : ((Real.log x) ^ e - (Real.log (b : ℝ)) ^ e) / x ≤
          ((e : ℝ) * L ^ e) / ((b : ℝ) ^ 2) := by
        calc ((Real.log x) ^ e - (Real.log (b : ℝ)) ^ e) / x
            ≤ ((Real.log x) ^ e - (Real.log (b : ℝ)) ^ e) / (b : ℝ) :=
              div_le_div_of_nonneg_left
                (sub_nonneg.mpr (pow_le_pow_left₀ hlogb_nn hlog_mono e)) hbR_pos hbx.le
          _ ≤ ((e : ℝ) * L ^ e * (1 / (b : ℝ))) / (b : ℝ) :=
              div_le_div_of_nonneg_right hpow_diff hbR_pos.le
          _ = ((e : ℝ) * L ^ e) / ((b : ℝ) ^ 2) := by ring
      have habs_sub : ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B → |A - B| ≤ A + B := by
        intro A B hA hB
        rw [abs_le]; constructor <;> linarith
      calc |(Real.log (b : ℝ)) ^ e * (1 / (b : ℝ) - 1 / x) -
              ((Real.log x) ^ e - (Real.log (b : ℝ)) ^ e) / x|
          ≤ (Real.log (b : ℝ)) ^ e * (1 / (b : ℝ) - 1 / x) +
              ((Real.log x) ^ e - (Real.log (b : ℝ)) ^ e) / x :=
            habs_sub (mul_nonneg (pow_nonneg hlogb_nn e) hinv_diff_nn) hterm2_nn
        _ ≤ L ^ e / ((b : ℝ) ^ 2) + ((e : ℝ) * L ^ e) / ((b : ℝ) ^ 2) :=
            add_le_add hterm1 hterm2
        _ = (((e : ℝ) + 1) * L ^ e) / ((b : ℝ) ^ 2) := by ring
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (b : ℝ))
      (b := ((b + 1 : ℕ) : ℝ)) (C := (((e : ℝ) + 1) * L ^ e) / ((b : ℝ) ^ 2))
      (fun x hx => by rw [Set.uIoc_of_le hb_le_b1] at hx; exact hpt x hx)
    rw [Real.norm_eq_abs] at hbound
    have hlen : |(((b + 1 : ℕ) : ℝ) - (b : ℝ))| = 1 := by
      have : ((b + 1 : ℕ) : ℝ) - (b : ℝ) = 1 := by push_cast; ring
      rw [this, abs_one]
    rw [hlen, mul_one] at hbound
    exact hbound
  have hsum_split : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
    ext b
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [show ⌊Z⌋₊ = N from rfl, hsum_split, Finset.sum_insert (fun hmem => by have := (Finset.mem_Icc.mp hmem).2; omega)]
  have hint_split : (Real.log Z) ^ (e + 1) / ((e : ℝ) + 1) =
      (∑ b ∈ Finset.Icc 1 (N - 1), ∫ x in (b : ℝ)..((b + 1 : ℕ) : ℝ), (Real.log x) ^ e / x) +
        (∫ x in (N : ℝ)..Z, (Real.log x) ^ e / x) := by
    rw [← hint_total, ← hint_N]
    have hcont1 : ContinuousOn (fun x : ℝ => (Real.log x) ^ e / x) (Set.Icc (1 : ℝ) Z) := by
      refine ((Real.continuousOn_log.mono ?_).pow e).div continuousOn_id (fun x hx => ?_)
      · intro x hx; simp; linarith [hx.1]
      · linarith [hx.1]
    have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hcont1.mono (Set.Icc_subset_Icc_right hNR_le_Z)).intervalIntegrable_of_Icc hNR1)
      ((hcont1.mono (Set.Icc_subset_Icc_left hNR1)).intervalIntegrable_of_Icc hNR_le_Z)).symm
  rw [hint_split]
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have htermN : |(Real.log (N : ℝ)) ^ e / (N : ℝ)| ≤ L ^ e := by
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR1
    rw [abs_of_nonneg (div_nonneg (pow_nonneg hlogN_nn e) hNR_pos.le)]
    calc (Real.log (N : ℝ)) ^ e / (N : ℝ)
        ≤ (Real.log (N : ℝ)) ^ e := div_le_self (pow_nonneg hlogN_nn e) hNR1
      _ ≤ L ^ e := pow_le_pow_left₀ hlogN_nn
          (by have := Real.log_le_log hNR_pos hNR_le_Z; dsimp [L]; linarith) e
  have htail_int : |∫ x in (N : ℝ)..Z, (Real.log x) ^ e / x| ≤ L ^ e := by
    have hpt : ∀ x ∈ Set.uIoc (N : ℝ) Z, ‖(Real.log x) ^ e / x‖ ≤ L ^ e := by
      intro x hx
      rw [Set.uIoc_of_le hNR_le_Z] at hx
      have hx1 : 1 ≤ x := le_trans hNR1 hx.1.le
      have hx_pos : 0 < x := by linarith
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hlogx_nn e) hx_pos.le)]
      calc (Real.log x) ^ e / x
          ≤ (Real.log x) ^ e := div_le_self (pow_nonneg hlogx_nn e) hx1
        _ ≤ L ^ e := pow_le_pow_left₀ hlogx_nn
            (by have := Real.log_le_log hx_pos hx.2; dsimp [L]; linarith) e
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := L ^ e) hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hNR_le_Z)] at hb
    calc |∫ x in (N : ℝ)..Z, (Real.log x) ^ e / x|
        ≤ L ^ e * (Z - (N : ℝ)) := hb
      _ ≤ L ^ e * 1 := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hL_pos.le e)
      _ = L ^ e := mul_one _
  have hsum_err : |(∑ b ∈ Finset.Icc 1 (N - 1), (Real.log (b : ℝ)) ^ e / (b : ℝ)) -
      (∑ b ∈ Finset.Icc 1 (N - 1), ∫ x in (b : ℝ)..((b + 1 : ℕ) : ℝ), (Real.log x) ^ e / x)| ≤
      2 * ((e : ℝ) + 1) * L ^ e := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ b ∈ Finset.Icc 1 (N - 1),
            ((Real.log (b : ℝ)) ^ e / (b : ℝ) -
              ∫ x in (b : ℝ)..((b + 1 : ℕ) : ℝ), (Real.log x) ^ e / x)|
        ≤ ∑ b ∈ Finset.Icc 1 (N - 1),
            |(Real.log (b : ℝ)) ^ e / (b : ℝ) -
              ∫ x in (b : ℝ)..((b + 1 : ℕ) : ℝ), (Real.log x) ^ e / x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.Icc 1 (N - 1), (((e : ℝ) + 1) * L ^ e) * ((1 : ℝ) / ((b : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum (fun b hb => ?_)
          exact (hunit_err b hb).trans_eq (mul_one_div _ _).symm
      _ = (((e : ℝ) + 1) * L ^ e) * ∑ b ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / ((b : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (((e : ℝ) + 1) * L ^ e) * 2 :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_inv_sq_le_two (N - 1))
            (mul_nonneg (by positivity) (pow_nonneg hL_pos.le e))
      _ = 2 * ((e : ℝ) + 1) * L ^ e := by ring
  have htri : ∀ (u v w z : ℝ), |(u + v) - (w + z)| ≤ |u| + |v - w| + |z| := by
    intro u v w z
    have h1 : (u + v) - (w + z) = (u + (v - w)) - z := by ring
    rw [h1]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
  calc |((Real.log (N : ℝ)) ^ e / (N : ℝ) +
          ∑ b ∈ Finset.Icc 1 (N - 1), (Real.log (b : ℝ)) ^ e / (b : ℝ)) -
        ((∑ b ∈ Finset.Icc 1 (N - 1),
            ∫ x in (b : ℝ)..((b + 1 : ℕ) : ℝ), (Real.log x) ^ e / x) +
          ∫ x in (N : ℝ)..Z, (Real.log x) ^ e / x)|
      ≤ |(Real.log (N : ℝ)) ^ e / (N : ℝ)| +
          |(∑ b ∈ Finset.Icc 1 (N - 1), (Real.log (b : ℝ)) ^ e / (b : ℝ)) -
            (∑ b ∈ Finset.Icc 1 (N - 1),
              ∫ x in (b : ℝ)..((b + 1 : ℕ) : ℝ), (Real.log x) ^ e / x)| +
          |∫ x in (N : ℝ)..Z, (Real.log x) ^ e / x| := htri _ _ _ _
    _ ≤ L ^ e + 2 * ((e : ℝ) + 1) * L ^ e + L ^ e :=
        add_le_add (add_le_add htermN hsum_err) htail_int
    _ = (2 * (e : ℝ) + 4) * L ^ e := by ring

/-! ## Section 2: Möbius–Kappa Convolution `kappaW` and Finite Cube-Free Euler Product -/

/-- Multiplicative arithmetic function `r ↦ (r / φ(r)) * 1_{Squarefree r ∧ Coprime r W}`. -/
noncomputable def totientRatioSqFree (W : ℕ) : ArithmeticFunction ℝ where
  toFun r :=
    if r = 0 then 0
    else
      if Squarefree r ∧ Nat.Coprime r W then (r : ℝ) / (r.totient : ℝ) else 0
  map_zero' := rfl

lemma totientRatioSqFree_apply (W r : ℕ) :
    totientRatioSqFree W r =
      if r = 0 then 0
      else
        if Squarefree r ∧ Nat.Coprime r W then (r : ℝ) / (r.totient : ℝ) else 0 := rfl

lemma isMultiplicative_totientRatioSqFree (W : ℕ) :
    (totientRatioSqFree W).IsMultiplicative := by
  classical
  refine ⟨?_, ?_⟩
  · simp [totientRatioSqFree_apply, Squarefree]
  · intro m n hcop
    by_cases hm0 : m = 0
    · subst hm0; simp [totientRatioSqFree_apply]
    by_cases hn0 : n = 0
    · subst hn0; simp [totientRatioSqFree_apply]
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
    simp only [totientRatioSqFree_apply, hm0, hn0, hmn0, ↓reduceIte]
    have hsq_iff : Squarefree (m * n) ↔ Squarefree m ∧ Squarefree n := by
      rw [Nat.squarefree_mul_iff]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hcop, h.1, h.2⟩⟩
    have hcop_iff : Nat.Coprime (m * n) W ↔ Nat.Coprime m W ∧ Nat.Coprime n W :=
      Nat.coprime_mul_iff_left
    by_cases hcond : (Squarefree m ∧ Nat.Coprime m W) ∧ (Squarefree n ∧ Nat.Coprime n W)
    · rcases hcond with ⟨⟨hsqm, hcm⟩, ⟨hsqn, hcn⟩⟩
      have hsqmn : Squarefree (m * n) := hsq_iff.mpr ⟨hsqm, hsqn⟩
      have hcmn : Nat.Coprime (m * n) W := hcop_iff.mpr ⟨hcm, hcn⟩
      rw [if_pos ⟨hsqmn, hcmn⟩,
        if_pos ⟨hsqm, hcm⟩,
        if_pos ⟨hsqn, hcn⟩, Nat.totient_mul hcop]
      push_cast
      ring
    · have hnot_mn : ¬ (Squarefree (m * n) ∧ Nat.Coprime (m * n) W) := by
        rw [hsq_iff, hcop_iff]; tauto
      simp only [hnot_mn, ↓reduceIte]
      by_cases hm_ok : Squarefree m ∧ Nat.Coprime m W
      · have hn_bad : ¬ (Squarefree n ∧ Nat.Coprime n W) := fun hn_ok => hcond ⟨hm_ok, hn_ok⟩
        simp [hm_ok, hn_bad]
      · simp [hm_ok]

/-- Möbius-inverted numerator `K_W = H_W * μ` satisfying `∑_{a ∣ r} K_W(a) = H_W(r)`. -/
noncomputable def kappaMulId (W : ℕ) : ArithmeticFunction ℝ :=
  totientRatioSqFree W * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

lemma isMultiplicative_kappaMulId (W : ℕ) :
    (kappaMulId W).IsMultiplicative :=
  (isMultiplicative_totientRatioSqFree W).mul
    ArithmeticFunction.isMultiplicative_moebius.intCast

lemma sum_divisors_kappaMulId (W r : ℕ) :
    (∑ a ∈ r.divisors, kappaMulId W a) = totientRatioSqFree W r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have h1 : ∀ a ∈ r.divisors,
      kappaMulId W a =
        ∑ d ∈ r.divisors,
          if d ∣ a then totientRatioSqFree W d * ((ArithmeticFunction.moebius (a / d) : ℤ) : ℝ)
          else 0 := by
    intro a ha
    unfold kappaMulId
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal
        (fun x y => totientRatioSqFree W x * (ArithmeticFunction.moebius : ArithmeticFunction ℝ) y),
      ← Finset.sum_filter]
    simp only [ArithmeticFunction.intCoe_apply]
    have hsub : r.divisors.filter (· ∣ a) = a.divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      have har : a ∣ r := (Nat.mem_divisors.mp ha).1
      have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero hr0 har
      exact ⟨fun ⟨_, hda⟩ => ⟨hda, ha0⟩, fun ⟨hda, _⟩ => ⟨⟨dvd_trans hda har, hr0⟩, hda⟩⟩
    rw [hsub]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hinner : ∀ d ∈ r.divisors,
      (∑ a ∈ r.divisors,
        if d ∣ a then totientRatioSqFree W d * ((ArithmeticFunction.moebius (a / d) : ℤ) : ℝ)
        else 0) =
      if d = r then totientRatioSqFree W r else 0 := by
    intro d hd
    have hdr : d ∣ r := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hr0 hdr
    let m : ℕ := r / d
    have hdm : d * m = r := Nat.mul_div_cancel' hdr
    rw [← Finset.sum_filter]
    have himg : r.divisors.filter (d ∣ ·) = m.divisors.image (d * ·) := by
      ext a
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨har, _⟩, k, rfl⟩
        have hm0 : m ≠ 0 := fun h0 => hr0 (by rw [← hdm, h0, mul_zero])
        refine ⟨k, ⟨(mul_dvd_mul_iff_left hd0).mp (by rwa [hdm]), hm0⟩, rfl⟩
      · rintro ⟨k, ⟨hkm, _⟩, rfl⟩
        exact ⟨⟨hdm ▸ mul_dvd_mul_left d hkm, hr0⟩, ⟨k, rfl⟩⟩
    rw [himg, Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hd0 hxy)]
    have hq : ∀ k ∈ m.divisors,
        totientRatioSqFree W d * ((ArithmeticFunction.moebius ((d * k) / d) : ℤ) : ℝ) =
          totientRatioSqFree W d * ((ArithmeticFunction.moebius k : ℤ) : ℝ) := by
      intro k _
      rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd0)]
    rw [Finset.sum_congr rfl hq, ← Finset.mul_sum]
    have hmu : (∑ k ∈ m.divisors, ((ArithmeticFunction.moebius k : ℤ) : ℝ)) =
        if m = 1 then 1 else 0 := by
      have hz : (∑ k ∈ m.divisors, ArithmeticFunction.moebius k) = if m = 1 then 1 else 0 := by
        rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
          ArithmeticFunction.one_apply]
      simpa only [Int.cast_sum, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero] using
        congrArg (Int.cast (R := ℝ)) hz
    rw [hmu]
    by_cases hm1 : m = 1
    · have hdr_eq : d = r := by rw [← hdm, hm1, mul_one]
      simp [hm1, hdr_eq]
    · have hdr_ne : d ≠ r := fun heq => hm1 (by
        have : d * m = d * 1 := by rw [hdm, heq, mul_one]
        exact mul_left_cancel₀ hd0 this)
      simp [hm1, hdr_ne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [Nat.mem_divisors.mpr ⟨dvd_rfl, hr0⟩]

/-- The exact Dirichlet perturbation `κ_W(a) = K_W(a) / a` such that `g_W = id⁻¹ * κ_W`. -/
noncomputable def kappaW (W a : ℕ) : ℝ :=
  if a = 0 then 0 else kappaMulId W a / (a : ℝ)

lemma kappaW_one (W : ℕ) : kappaW W 1 = 1 := by
  unfold kappaW
  simp [(isMultiplicative_kappaMulId W).map_one]

lemma kappaW_mul_of_coprime (W : ℕ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    kappaW W (m * n) = kappaW W m * kappaW W n := by
  by_cases hm0 : m = 0
  · subst hm0; simp [kappaW]
  by_cases hn0 : n = 0
  · subst hn0; simp [kappaW]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  simp only [kappaW, hm0, hn0, hmn0, ↓reduceIte,
    (isMultiplicative_kappaMulId W).map_mul_of_coprime hcop, Nat.cast_mul]
  ring

/-- **Fundamental Divisor Decomposition of `1_{SqFree(r) ∧ (r, W) = 1} / φ(r)`**:
For every `r ≥ 1`,
$$\sum_{a \in r.\mathrm{divisors}} \frac{\kappa_W(a)}{r / a}
  = \begin{cases} 1 / \varphi(r) & \mathrm{Squarefree}\, r \land \mathrm{Coprime}\, r\, W, \\
                  0 & \text{otherwise.} \end{cases}$$ -/
theorem sum_divisors_kappaW_div (W : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ a ∈ r.divisors, kappaW W a / ((r / a : ℕ) : ℝ)) =
      if Squarefree r ∧ Nat.Coprime r W then 1 / (r.totient : ℝ) else 0 := by
  classical
  have hr0 : r ≠ 0 := by omega
  have hrR : (r : ℝ) ≠ 0 := by positivity
  have hterm : ∀ a ∈ r.divisors, kappaW W a / ((r / a : ℕ) : ℝ) = kappaMulId W a / (r : ℝ) := by
    intro a ha
    have ha_dvd : a ∣ r := Nat.dvd_of_mem_divisors ha
    have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero hr0 ha_dvd
    have hmul : (a : ℝ) * ((r / a : ℕ) : ℝ) = (r : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' ha_dvd
    simp only [kappaW, ha0, ↓reduceIte, div_div, hmul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, sum_divisors_kappaMulId]
  simp only [totientRatioSqFree_apply, hr0, ↓reduceIte]
  split_ifs
  · field_simp [hrR]
  · simp

private lemma kappaMulId_prime_pow_succ (W : ℕ) {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    kappaMulId W (p ^ (k + 1)) =
      totientRatioSqFree W (p ^ (k + 1)) - totientRatioSqFree W (p ^ k) := by
  unfold kappaMulId
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal
      (fun x y => totientRatioSqFree W x * (ArithmeticFunction.moebius : ArithmeticFunction ℝ) y),
    Nat.divisors_prime_pow hp (k + 1), Finset.sum_map]
  dsimp only [Function.Embedding.coeFn_mk]
  simp only [ArithmeticFunction.intCoe_apply]
  have hcongr : ∀ j ∈ Finset.range (k + 1 + 1),
      totientRatioSqFree W (p ^ j) *
        ((ArithmeticFunction.moebius (p ^ (k + 1) / p ^ j) : ℤ) : ℝ) =
      totientRatioSqFree W (p ^ j) *
        ((ArithmeticFunction.moebius (p ^ (k + 1 - j)) : ℤ) : ℝ) := by
    intro j hj
    have hle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.pow_div hle hp.pos]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_range_succ, Finset.sum_range_succ]
  have hlow : ∑ j ∈ Finset.range k,
      totientRatioSqFree W (p ^ j) *
        ((ArithmeticFunction.moebius (p ^ (k + 1 - j)) : ℤ) : ℝ) = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hexp : 2 ≤ k + 1 - j := by omega
    have hnot_sq : ¬ Squarefree (p ^ (k + 1 - j)) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
      omega
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]
    simp
  rw [hlow, zero_add]
  have hsub1 : k + 1 - k = 1 := by omega
  have hsub0 : k + 1 - (k + 1) = 0 := by omega
  rw [hsub1, hsub0, pow_one, pow_zero, ArithmeticFunction.moebius_apply_prime hp,
    ArithmeticFunction.moebius_apply_one]
  push_cast
  ring

lemma kappaW_prime_dvd (W : ℕ) {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ W) :
    kappaW W p = -1 / (p : ℝ) := by
  classical
  have h := kappaMulId_prime_pow_succ W hp 0
  simp only [zero_add, pow_one, pow_zero] at h
  have hnot_cop : ¬ Nat.Coprime p W := by
    rw [hp.coprime_iff_not_dvd]; exact not_not.mpr hdvd
  have hp1 : totientRatioSqFree W 1 = 1 := (isMultiplicative_totientRatioSqFree W).map_one
  have hpp : totientRatioSqFree W p = 0 := by
    simp [totientRatioSqFree_apply, hp.ne_zero, hnot_cop]
  unfold kappaW
  simp only [hp.ne_zero, ↓reduceIte, h, hpp, hp1]
  ring

lemma kappaW_prime_sq_dvd (W : ℕ) {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ W) :
    kappaW W (p ^ 2) = 0 := by
  classical
  have h := kappaMulId_prime_pow_succ W hp 1
  have hnot_cop : ¬ Nat.Coprime p W := by
    rw [hp.coprime_iff_not_dvd]; exact not_not.mpr hdvd
  have hnot_sq : ¬ Squarefree (p ^ 2) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]; omega
  have hp1 : totientRatioSqFree W p = 0 := by
    simp [totientRatioSqFree_apply, hp.ne_zero, hnot_cop]
  have hp2 : totientRatioSqFree W (p ^ 2) = 0 := by
    simp [totientRatioSqFree_apply, hnot_sq]
  unfold kappaW
  simp [h, hp1, hp2]

lemma kappaW_prime_not_dvd (W : ℕ) {p : ℕ} (hp : Nat.Prime p) (hndvd : ¬ (p ∣ W)) :
    kappaW W p = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  classical
  have h := kappaMulId_prime_pow_succ W hp 0
  simp only [zero_add, pow_one, pow_zero] at h
  have hcop : Nat.Coprime p W := hp.coprime_iff_not_dvd.mpr hndvd
  have hp1 : totientRatioSqFree W 1 = 1 := (isMultiplicative_totientRatioSqFree W).map_one
  have hpp : totientRatioSqFree W p = (p : ℝ) / ((p : ℝ) - 1) := by
    rw [totientRatioSqFree_apply, if_neg hp.ne_zero,
      if_pos ⟨hp.squarefree, hcop⟩,
      Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1R : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  unfold kappaW
  simp only [hp.ne_zero, ↓reduceIte, h, hpp, hp1]
  field_simp [hpR, hp1R]
  ring

lemma kappaW_prime_sq_not_dvd (W : ℕ) {p : ℕ} (hp : Nat.Prime p) (hndvd : ¬ (p ∣ W)) :
    kappaW W (p ^ 2) = -1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  classical
  have h := kappaMulId_prime_pow_succ W hp 1
  simp only [pow_one] at h
  have hcop : Nat.Coprime p W := hp.coprime_iff_not_dvd.mpr hndvd
  have hnot_sq : ¬ Squarefree (p ^ 2) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]; omega
  have hpp : totientRatioSqFree W p = (p : ℝ) / ((p : ℝ) - 1) := by
    rw [totientRatioSqFree_apply, if_neg hp.ne_zero,
      if_pos ⟨hp.squarefree, hcop⟩,
      Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hp2 : totientRatioSqFree W (p ^ 2) = 0 := by
    simp [totientRatioSqFree_apply, hnot_sq]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1R : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  unfold kappaW
  simp only [pow_ne_zero 2 hp.ne_zero, ↓reduceIte, h, hpp, hp2, Nat.cast_pow]
  field_simp [hpR, hp1R]
  ring

lemma kappaW_prime_pow_ge_three (W : ℕ) {p k : ℕ} (hp : Nat.Prime p) (hk : 3 ≤ k) :
    kappaW W (p ^ k) = 0 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have h := kappaMulId_prime_pow_succ W hp (m + 2)
  have hns1 : ¬ Squarefree (p ^ (m + 3)) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]; omega
  have hns2 : ¬ Squarefree (p ^ (m + 2)) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]; omega
  have h1 : totientRatioSqFree W (p ^ (m + 3)) = 0 := by
    simp [totientRatioSqFree_apply, hns1]
  have h2 : totientRatioSqFree W (p ^ (m + 2)) = 0 := by
    simp [totientRatioSqFree_apply, hns2]
  unfold kappaW
  change (if p ^ (m + 3) = 0 then 0 else kappaMulId W (p ^ ((m + 2) + 1)) / _) = 0
  simp [h, h1, h2]

lemma one_add_kappaW_prime_add_sq (W : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    1 + kappaW W p + kappaW W (p ^ 2) =
      if p ∣ W then 1 - 1 / (p : ℝ) else 1 := by
  by_cases hdvd : p ∣ W
  · simp only [hdvd, ↓reduceIte, kappaW_prime_dvd W hp hdvd, kappaW_prime_sq_dvd W hp hdvd]
    ring
  · simp only [hdvd, ↓reduceIte, kappaW_prime_not_dvd W hp hdvd,
      kappaW_prime_sq_not_dvd W hp hdvd]
    ring

/-! ### Finite cube-free Euler-product expansion -/

/-- The finite set of positive cube-free integers supported on a finite prime set `S`. -/
def cubeFreeSet (S : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 (∏ p ∈ S, p ^ 2)).filter
    (fun a => a.primeFactors ⊆ S ∧ ∀ p ∈ S, a.factorization p ≤ 2)

private lemma mem_cubeFreeSet_iff {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {a : ℕ} :
    a ∈ cubeFreeSet S ↔
      1 ≤ a ∧ a.primeFactors ⊆ S ∧ ∀ p ∈ S, a.factorization p ≤ 2 := by
  unfold cubeFreeSet
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h => ⟨h.1.1, h.2.1, h.2.2⟩, fun ⟨ha1, hpf, hfac⟩ => ⟨⟨ha1, ?_⟩, hpf, hfac⟩⟩
  have ha0 : a ≠ 0 := by omega
  have hprod_pos : 0 < ∏ p ∈ S, p ^ 2 :=
    Finset.prod_pos (fun p hp => pow_pos (hS p hp).pos 2)
  apply Nat.le_of_dvd hprod_pos
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization ha0]
  have hsub : (∏ p ∈ a.primeFactors, p ^ a.factorization p) ∣
      ∏ p ∈ S, p ^ a.factorization p :=
    Finset.prod_dvd_prod_of_subset _ _ _ hpf
  refine dvd_trans hsub (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_))
  exact Nat.pow_dvd_pow p (hfac p hp)

private lemma sum_cubeFreeSet_multiplicative {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {Φ : ℕ → ℝ} (h1 : Φ 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → Φ (m * n) = Φ m * Φ n) :
    (∑ a ∈ cubeFreeSet S, Φ a) = ∏ p ∈ S, (1 + Φ p + Φ (p ^ 2)) := by
  induction S using Finset.cons_induction with
  | empty =>
    have heq : cubeFreeSet ∅ = {1} := by
      ext a
      rw [mem_cubeFreeSet_iff (by simp)]
      simp only [Finset.subset_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        and_true, Finset.mem_singleton]
      constructor
      · rintro ⟨ha1, hpf⟩
        by_contra hne
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
        have : p ∈ (∅ : Finset ℕ) := by
          rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
        exact Finset.notMem_empty p this
      · rintro rfl; simp
    rw [heq, Finset.sum_singleton, Finset.prod_empty, h1]
  | cons p T hpT ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_cons_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    have hcop_elem : ∀ e : ℕ, ∀ b ∈ cubeFreeSet T, Nat.Coprime (p ^ e) b := by
      intro e b hb
      rw [mem_cubeFreeSet_iff hT] at hb
      refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr (fun hdvd => hpT ?_))
      exact hb.2.1 (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩)
    have hbij : cubeFreeSet (Finset.cons p T hpT) =
        (Finset.range 3 ×ˢ cubeFreeSet T).image (fun eb : ℕ × ℕ => p ^ eb.1 * eb.2) := by
      ext a
      rw [mem_cubeFreeSet_iff hS]
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨ha1, hpf, hfac⟩
        have ha0 : a ≠ 0 := by omega
        let e : ℕ := a.factorization p
        have he_lt : e < 3 := Nat.lt_succ_of_le (hfac p (Finset.mem_cons_self p T))
        have hdvd_pe : p ^ e ∣ a := Nat.ordProj_dvd a p
        let b : ℕ := a / p ^ e
        have hab : p ^ e * b = a := Nat.mul_div_cancel' hdvd_pe
        have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (fun hb0 => by rw [hb0, mul_zero] at hab; omega)
        have hb_ndvd : ¬ (p ∣ b) := Nat.not_dvd_ordCompl hp ha0
        refine ⟨(e, b), ⟨he_lt, (mem_cubeFreeSet_iff hT).mpr ⟨hb1, ?_, ?_⟩⟩, hab⟩
        · intro q hqb
          have hqa : q ∈ a.primeFactors := Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hqb,
              dvd_trans (Nat.dvd_of_mem_primeFactors hqb) (Nat.div_dvd_of_dvd hdvd_pe), ha0⟩
          rcases Finset.mem_cons.mp (hpf hqa) with rfl | hqT
          · exact absurd (Nat.dvd_of_mem_primeFactors hqb) hb_ndvd
          · exact hqT
        · intro q hqT
          have hqp : q ≠ p := fun h => hpT (h ▸ hqT)
          have hpq : p ≠ q := hqp.symm
          have hfa := hfac q (Finset.mem_cons_of_mem hqT)
          rw [← hab, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (by omega),
            Finsupp.add_apply, hp.factorization_pow] at hfa
          simp only [Finsupp.single_apply, hpq, ↓reduceIte, zero_add] at hfa
          exact hfa
      · rintro ⟨⟨e, b⟩, ⟨_, hbT⟩, rfl⟩
        rw [mem_cubeFreeSet_iff hT] at hbT
        rcases hbT with ⟨hb1, hb_pf, hb_fac⟩
        have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
        have ha1 : 1 ≤ p ^ e * b := Nat.mul_pos hpe_pos hb1
        refine ⟨ha1, ?_, ?_⟩
        · intro q hqa
          have hq_pr := Nat.prime_of_mem_primeFactors hqa
          rcases hq_pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hqa) with hqpe | hqb
          · have hqp : q = p := ((hp.dvd_iff_eq hq_pr.ne_one).mp (hq_pr.dvd_of_dvd_pow hqpe)).symm
            exact hqp.symm ▸ Finset.mem_cons_self p T
          · exact Finset.mem_cons_of_mem (hb_pf (Nat.mem_primeFactors.mpr ⟨hq_pr, hqb, by omega⟩))
        · intro q hq_cons
          rw [Nat.factorization_mul hpe_pos.ne' (by omega), Finsupp.add_apply,
            hp.factorization_pow]
          rcases Finset.mem_cons.mp hq_cons with rfl | hqT
          · simp only [Finsupp.single_eq_same]
            have hqb0 : b.factorization q = 0 :=
              Nat.factorization_eq_zero_of_not_dvd (fun hd =>
                hpT (hb_pf (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)))
            rw [hqb0]; omega
          · have hqp : p ≠ q := fun h => hpT (h ▸ hqT)
            simp only [Finsupp.single_apply, hqp, ↓reduceIte, zero_add]
            exact hb_fac q hqT
    have hinj : Set.InjOn (fun eb : ℕ × ℕ => p ^ eb.1 * eb.2)
        ↑(Finset.range 3 ×ˢ cubeFreeSet T) := by
      intro ⟨e₁, b₁⟩ h₁ ⟨e₂, b₂⟩ h₂ heq
      dsimp only at heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₁) with ⟨_, hb₁⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₂) with ⟨_, hb₂⟩
      have hb1_pos : 0 < b₁ := ((mem_cubeFreeSet_iff hT).mp hb₁).1
      have hb2_pos : 0 < b₂ := ((mem_cubeFreeSet_iff hT).mp hb₂).1
      have hnb1 : b₁.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          hpT (((mem_cubeFreeSet_iff hT).mp hb₁).2.1
            (Nat.mem_primeFactors.mpr ⟨hp, hd, hb1_pos.ne'⟩)))
      have hnb2 : b₂.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          hpT (((mem_cubeFreeSet_iff hT).mp hb₂).2.1
            (Nat.mem_primeFactors.mpr ⟨hp, hd, hb2_pos.ne'⟩)))
      have hf := congrArg (fun n : ℕ => n.factorization p) heq
      rw [Nat.factorization_mul (pow_ne_zero e₁ hp.ne_zero) hb1_pos.ne',
        Nat.factorization_mul (pow_ne_zero e₂ hp.ne_zero) hb2_pos.ne',
        Finsupp.add_apply, Finsupp.add_apply, hp.factorization_pow, hp.factorization_pow,
        Finsupp.single_eq_same, Finsupp.single_eq_same, hnb1, hnb2, add_zero, add_zero] at hf
      subst hf
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e₁) heq)
    rw [hbij, Finset.sum_image hinj, Finset.sum_product, Finset.prod_cons, ← ih hT]
    have hrow : ∀ e ∈ Finset.range 3,
        (∑ b ∈ cubeFreeSet T, Φ (p ^ e * b)) = Φ (p ^ e) * ∑ b ∈ cubeFreeSet T, Φ b := by
      intro e _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b hb => hmul (hcop_elem e b hb))
    rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, h1]

private lemma mem_cubeFreeSet_primesUpTo_of_kappaW_ne_zero {W M a : ℕ}
    (ha_le : a ≤ M) (hne : kappaW W a ≠ 0) :
    a ∈ cubeFreeSet ((Finset.Icc 1 M).filter Nat.Prime) := by
  have ha0 : a ≠ 0 := fun h0 => hne (by simp [kappaW, h0])
  have hS : ∀ p ∈ (Finset.Icc 1 M).filter Nat.Prime, Nat.Prime p :=
    fun _ hp => (Finset.mem_filter.mp hp).2
  rw [mem_cubeFreeSet_iff hS]
  refine ⟨Nat.pos_of_ne_zero ha0, ?_, ?_⟩
  · intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hp_dvd, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hp_pr.one_le, le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hp_dvd) ha_le⟩, hp_pr⟩
  · intro p hp
    have hp_pr : Nat.Prime p := hS p hp
    by_contra hgt
    push Not at hgt
    let e := a.factorization p
    have he3 : 3 ≤ e := hgt
    have hdvd_pe : p ^ e ∣ a := Nat.ordProj_dvd a p
    let b := a / p ^ e
    have hab : p ^ e * b = a := Nat.mul_div_cancel' hdvd_pe
    have hcop : Nat.Coprime (p ^ e) b :=
      Nat.Coprime.pow_left e (hp_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp_pr ha0))
    have hzero : kappaW W a = 0 := by
      rw [← hab, kappaW_mul_of_coprime W hcop, kappaW_prime_pow_ge_three W hp_pr he3, zero_mul]
    exact hne hzero

/-- **Uniform Fourth-Root Moment Bound for `kappaW`**:
For every `W ≥ 1` with `W.primeFactors.card ≤ ω_max` and every finite set of primes `S`,
$$\sum_{a \in \mathrm{cubeFreeSet}(S)} |\kappa_W(a)| \, a^{1/4} \;\le\; 2^{\omega_{\max}} e^8.$$ -/
theorem sum_cubeFreeSet_abs_kappaW_mul_fourthRoot_le {W ω_max : ℕ}
    (hW : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ a ∈ cubeFreeSet S, |kappaW W a| * fourthRoot (a : ℝ)) ≤
      (2 : ℝ) ^ ω_max * Real.exp 8 := by
  let Φ : ℕ → ℝ := fun a => |kappaW W a| * fourthRoot (a : ℝ)
  have h1 : Φ 1 = 1 := by simp [Φ, kappaW_one, fourthRoot_one]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → Φ (m * n) = Φ m * Φ n := by
    intro m n hcop
    dsimp [Φ]
    rw [kappaW_mul_of_coprime W hcop, abs_mul, Nat.cast_mul,
      fourthRoot_mul (Nat.cast_nonneg m)]
    ring
  rw [show (∑ a ∈ cubeFreeSet S, |kappaW W a| * fourthRoot (a : ℝ)) =
      ∑ a ∈ cubeFreeSet S, Φ a from rfl,
    sum_cubeFreeSet_multiplicative hS h1 hmul,
    ← Finset.prod_filter_mul_prod_filter_not S (· ∣ W)]
  -- Primes dividing `W`: at most `ω_max` primes, each factor `≤ 2`.
  have hdvd_bound : (∏ p ∈ S.filter (· ∣ W), (1 + Φ p + Φ (p ^ 2))) ≤ (2 : ℝ) ^ ω_max := by
    have hsub_pf : S.filter (· ∣ W) ⊆ W.primeFactors := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hpW⟩
      exact Nat.mem_primeFactors.mpr ⟨hS p hpS, hpW, by omega⟩
    have hcard : (S.filter (· ∣ W)).card ≤ ω_max :=
      le_trans (Finset.card_le_card hsub_pf) hω
    calc (∏ p ∈ S.filter (· ∣ W), (1 + Φ p + Φ (p ^ 2)))
        ≤ ∏ _p ∈ S.filter (· ∣ W), (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun p _ => by dsimp [Φ]; nlinarith [abs_nonneg (kappaW W p), fourthRoot_nonneg (p : ℝ), abs_nonneg (kappaW W (p ^ 2)), fourthRoot_nonneg ((p ^ 2 : ℕ) : ℝ)]) (fun p hp => ?_)
          rcases Finset.mem_filter.mp hp with ⟨hpS, hpW⟩
          have hp_pr := hS p hpS
          dsimp [Φ]
          rw [kappaW_prime_dvd W hp_pr hpW, kappaW_prime_sq_dvd W hp_pr hpW]
          simp only [abs_zero, zero_mul, add_zero]
          have hpR1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_le
          have hpR_pos : (0 : ℝ) < (p : ℝ) := by linarith
          have habs : |(-1 : ℝ) / (p : ℝ)| = 1 / (p : ℝ) := by
            rw [abs_div, abs_neg, abs_one, abs_of_pos hpR_pos]
          rw [habs]
          have hfr_le : fourthRoot (p : ℝ) ≤ (p : ℝ) := by
            have hu1 : 1 ≤ fourthRoot (p : ℝ) := one_le_fourthRoot hpR1
            have hpow : fourthRoot (p : ℝ) ^ 1 ≤ fourthRoot (p : ℝ) ^ 4 :=
              pow_le_pow_right₀ hu1 (by omega)
            simpa [fourthRoot_pow_four hpR_pos.le] using hpow
          have hdiv_le : (1 / (p : ℝ)) * fourthRoot (p : ℝ) ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one hpR_pos]
            exact hfr_le
          linarith
      _ = (2 : ℝ) ^ (S.filter (· ∣ W)).card := by simp
      _ ≤ (2 : ℝ) ^ ω_max := pow_le_pow_right₀ (by norm_num) hcard
  -- Primes not dividing `W`: factor `≤ exp(4 / (p √p))`, product `≤ exp 8`.
  have hndvd_bound : (∏ p ∈ S.filter (fun p => ¬ (p ∣ W)), (1 + Φ p + Φ (p ^ 2))) ≤
      Real.exp 8 := by
    let M_S : ℕ := S.sup id
    have hsub_M : S.filter (fun p => ¬ (p ∣ W)) ⊆ Finset.Icc 2 M_S := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, _⟩
      exact Finset.mem_Icc.mpr ⟨(hS p hpS).two_le, Finset.le_sup (f := id) hpS⟩
    calc (∏ p ∈ S.filter (fun p => ¬ (p ∣ W)), (1 + Φ p + Φ (p ^ 2)))
        ≤ ∏ p ∈ S.filter (fun p => ¬ (p ∣ W)),
            Real.exp (4 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
          refine Finset.prod_le_prod₀ (fun p _ => by dsimp [Φ]; nlinarith [abs_nonneg (kappaW W p), fourthRoot_nonneg (p : ℝ), abs_nonneg (kappaW W (p ^ 2)), fourthRoot_nonneg ((p ^ 2 : ℕ) : ℝ)]) (fun p hp => ?_)
          rcases Finset.mem_filter.mp hp with ⟨hpS, hndvd⟩
          have hp_pr := hS p hpS
          have hpR2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
          have hpR_pos : (0 : ℝ) < (p : ℝ) := by linarith
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          dsimp [Φ]
          rw [kappaW_prime_not_dvd W hp_pr hndvd, kappaW_prime_sq_not_dvd W hp_pr hndvd,
            Nat.cast_pow, fourthRoot_sq hpR_pos.le]
          have habs1 : |1 / ((p : ℝ) * ((p : ℝ) - 1))| = 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
            abs_of_pos (by positivity)
          have habs2 : |(-1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))| =
              1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [abs_div, abs_neg, abs_one, abs_of_pos (mul_pos hpR_pos hp1_pos)]
          rw [habs1, habs2]
          have hfr_le_sqrt : fourthRoot (p : ℝ) ≤ Real.sqrt (p : ℝ) := by
            have hu1 : 1 ≤ fourthRoot (p : ℝ) := one_le_fourthRoot (by linarith)
            have hsq_u : (fourthRoot (p : ℝ)) ^ 2 = Real.sqrt (p : ℝ) :=
              Real.sq_sqrt (Real.sqrt_nonneg _)
            nlinarith
          have hp1_ge_half : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
          have hterm_le :
              (1 / ((p : ℝ) * ((p : ℝ) - 1))) * fourthRoot (p : ℝ) +
                (1 / ((p : ℝ) * ((p : ℝ) - 1))) * Real.sqrt (p : ℝ) ≤
              4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
            have hnum :
                (1 / ((p : ℝ) * ((p : ℝ) - 1))) * fourthRoot (p : ℝ) +
                  (1 / ((p : ℝ) * ((p : ℝ) - 1))) * Real.sqrt (p : ℝ) ≤
                (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1)) := by
              have : (1 / ((p : ℝ) * ((p : ℝ) - 1))) * fourthRoot (p : ℝ) +
                  (1 / ((p : ℝ) * ((p : ℝ) - 1))) * Real.sqrt (p : ℝ) =
                  (fourthRoot (p : ℝ) + Real.sqrt (p : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1)) := by
                ring
              rw [this]
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
            have hden :
                (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
                (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) * ((p : ℝ) / 2)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hp1_ge_half hpR_pos.le)
            have hsimp :
                (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) * ((p : ℝ) / 2)) =
                4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
              have hsqp : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
                Real.mul_self_sqrt hpR_pos.le
              have hsp_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpR_pos).ne'
              field_simp [hpR_pos.ne', hsp_ne]
              nlinarith
            linarith
          have hexp_step := Real.add_one_le_exp (4 / ((p : ℝ) * Real.sqrt (p : ℝ)))
          linarith
      _ = Real.exp (∑ p ∈ S.filter (fun p => ¬ (p ∣ W)),
            4 / ((p : ℝ) * Real.sqrt (p : ℝ))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 8 := by
          apply Real.exp_le_exp.mpr
          have h4 : (∑ p ∈ S.filter (fun p => ¬ (p ∣ W)),
              4 / ((p : ℝ) * Real.sqrt (p : ℝ))) =
              4 * ∑ p ∈ S.filter (fun p => ¬ (p ∣ W)),
                (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun p _ => by ring)
          rw [h4]
          have hsub_sum :
              (∑ p ∈ S.filter (fun p => ¬ (p ∣ W)),
                (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) ≤
              ∑ m ∈ Finset.Icc 2 M_S, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_M (fun _ _ _ => by positivity)
          linarith [sum_Icc_two_inv_mul_sqrt_le_two M_S]
  exact mul_le_mul hdvd_bound hndvd_bound
    (Finset.prod_nonneg (fun p _ => by dsimp [Φ]; nlinarith [abs_nonneg (kappaW W p), fourthRoot_nonneg (p : ℝ), abs_nonneg (kappaW W (p ^ 2)), fourthRoot_nonneg ((p ^ 2 : ℕ) : ℝ)])) (by positivity)

/-- Partial-sum corollary `∑_{a=1}^M |κ_W(a)| a^{1/4} ≤ 2^{ω_max} e^8` for all `M : ℕ`. -/
theorem sum_Icc_abs_kappaW_mul_fourthRoot_le {W ω_max : ℕ}
    (hW : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max) (M : ℕ) :
    (∑ a ∈ Finset.Icc 1 M, |kappaW W a| * fourthRoot (a : ℝ)) ≤
      (2 : ℝ) ^ ω_max * Real.exp 8 := by
  let S := (Finset.Icc 1 M).filter Nat.Prime
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  have hfilt : (∑ a ∈ Finset.Icc 1 M, |kappaW W a| * fourthRoot (a : ℝ)) =
      ∑ a ∈ (Finset.Icc 1 M).filter (fun a => kappaW W a ≠ 0),
        |kappaW W a| * fourthRoot (a : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h0 : kappaW W a = 0
    · simp [h0]
    · simp [h0]
  rw [hfilt]
  have hsub : (Finset.Icc 1 M).filter (fun a => kappaW W a ≠ 0) ⊆ cubeFreeSet S := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haI, hne⟩
    exact mem_cubeFreeSet_primesUpTo_of_kappaW_ne_zero (Finset.mem_Icc.mp haI).2 hne
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (abs_nonneg _) (fourthRoot_nonneg _))).trans
    (sum_cubeFreeSet_abs_kappaW_mul_fourthRoot_le hW hω hS)

/-- **Uniform `tsum`-Free Totient-Ratio Approximation for `∑_{a ≤ Z} κ_W(a)`**:
For every `W ≥ 1` (`W.primeFactors.card ≤ ω_max`) and `Z ≥ 1`,
$$\left|\sum_{a=1}^{\lfloor Z \rfloor_+} \kappa_W(a) - \frac{\varphi(W)}{W}\right|
  \;\le\; \frac{2^{\omega_{\max}} e^8}{Z^{1/4}}.$$ -/
theorem sum_kappaW_Icc_approx_totient_ratio {W ω_max : ℕ}
    (hW : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max) {Z : ℝ} (hZ : 1 ≤ Z) :
    |(∑ a ∈ Finset.Icc 1 ⌊Z⌋₊, kappaW W a) - (W.totient : ℝ) / (W : ℝ)| ≤
      ((2 : ℝ) ^ ω_max * Real.exp 8) / fourthRoot Z := by
  let M : ℕ := max ⌊Z⌋₊ W
  let S : Finset ℕ := (Finset.Icc 1 M).filter Nat.Prime
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  have heuler : (∑ a ∈ cubeFreeSet S, kappaW W a) = (W.totient : ℝ) / (W : ℝ) := by
    rw [sum_cubeFreeSet_multiplicative hS (kappaW_one W) (kappaW_mul_of_coprime W)]
    have hcongr : ∀ p ∈ S, 1 + kappaW W p + kappaW W (p ^ 2) =
        if p ∣ W then 1 - 1 / (p : ℝ) else 1 :=
      fun p hp => one_add_kappaW_prime_add_sq W (hS p hp)
    rw [Finset.prod_congr rfl hcongr, ← Finset.prod_filter (p := (· ∣ W))]
    have hpf_eq : S.filter (· ∣ W) = W.primeFactors := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨_, hp_pr⟩, hpW⟩
        exact ⟨hp_pr, hpW, by omega⟩
      · rintro ⟨hp_pr, hpW, _⟩
        refine ⟨⟨⟨hp_pr.one_le, le_trans (Nat.le_of_dvd hW hpW) (le_max_right _ _)⟩, hp_pr⟩, hpW⟩
    rw [hpf_eq]
    have htot : (W.totient : ℝ) = (W : ℝ) * ∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) := by
      simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors W)
    have hWR : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [htot, mul_div_cancel_left₀ _ hWR]
  let A : Finset ℕ := (Finset.Icc 1 ⌊Z⌋₊).filter (fun a => kappaW W a ≠ 0)
  have hsumA : (∑ a ∈ Finset.Icc 1 ⌊Z⌋₊, kappaW W a) = ∑ a ∈ A, kappaW W a := by
    dsimp [A]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h0 : kappaW W a = 0 <;> simp [h0]
  have hA_sub : A ⊆ cubeFreeSet S := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haI, hne⟩
    exact mem_cubeFreeSet_primesUpTo_of_kappaW_ne_zero
      (le_trans (Finset.mem_Icc.mp haI).2 (le_max_left _ _)) hne
  rw [hsumA, ← heuler, ← Finset.sum_sdiff hA_sub]
  have hcancel : (∑ a ∈ A, kappaW W a) - ((∑ a ∈ cubeFreeSet S \ A, kappaW W a) +
      ∑ a ∈ A, kappaW W a) = -(∑ a ∈ cubeFreeSet S \ A, kappaW W a) := by ring
  rw [hcancel, abs_neg]
  have hfrZ_pos : 0 < fourthRoot Z := fourthRoot_pos (by linarith)
  calc |∑ a ∈ cubeFreeSet S \ A, kappaW W a|
      ≤ ∑ a ∈ cubeFreeSet S \ A, |kappaW W a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ cubeFreeSet S \ A, |kappaW W a| * (fourthRoot (a : ℝ) / fourthRoot Z) := by
        refine Finset.sum_le_sum (fun a ha => ?_)
        by_cases h0 : kappaW W a = 0
        · simp [h0]
        · rcases Finset.mem_sdiff.mp ha with ⟨haC, ha_notA⟩
          have ha1 : 1 ≤ a := ((mem_cubeFreeSet_iff hS).mp haC).1
          have hgt : ⌊Z⌋₊ < a := by
            by_contra hle
            push Not at hle
            exact ha_notA (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, hle⟩, h0⟩)
          have hZ_lt_a : Z ≤ (a : ℝ) := (Nat.lt_floor_add_one Z).le.trans (by exact_mod_cast hgt)
          have hrat : 1 ≤ fourthRoot (a : ℝ) / fourthRoot Z :=
            (one_le_div hfrZ_pos).mpr (fourthRoot_mono hZ_lt_a)
          exact le_mul_of_one_le_right (abs_nonneg _) hrat
    _ = (∑ a ∈ cubeFreeSet S \ A, |kappaW W a| * fourthRoot (a : ℝ)) / fourthRoot Z := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun a _ => by ring)
    _ ≤ (∑ a ∈ cubeFreeSet S, |kappaW W a| * fourthRoot (a : ℝ)) / fourthRoot Z :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => mul_nonneg (abs_nonneg _) (fourthRoot_nonneg _)))
          hfrZ_pos.le
    _ ≤ ((2 : ℝ) ^ ω_max * Real.exp 8) / fourthRoot Z :=
        div_le_div_of_nonneg_right
          (sum_cubeFreeSet_abs_kappaW_mul_fourthRoot_le hW hω hS) hfrZ_pos.le

/-! ## Section 3: Uniform 1D Reciprocal-Totient Log-Moment Theorem -/

lemma floor_div_nat_eq {Z : ℝ} (hZ : 0 ≤ Z) {a : ℕ} (ha : 1 ≤ a) :
    ⌊Z / (a : ℝ)⌋₊ = ⌊Z⌋₊ / a := by
  have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hdiv_nn : 0 ≤ Z / (a : ℝ) := div_nonneg hZ haR_pos.le
  have hiff : ∀ q : ℕ, q ≤ ⌊Z / (a : ℝ)⌋₊ ↔ q ≤ ⌊Z⌋₊ / a := by
    intro q
    rw [Nat.le_floor_iff hdiv_nn, le_div_iff₀ haR_pos, ← Nat.cast_mul, ← Nat.le_floor_iff hZ,
      Nat.le_div_iff_mul_le ha]
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Explicit error constant for `sum_totient_inv_log_pow_approx`, depending ONLY on `ω_max` and `e`. -/
noncomputable def totientLogErrConst (ω_max e : ℕ) : ℝ :=
  ((2 : ℝ) ^ ω_max * Real.exp 8) *
    ((2 * (e : ℝ) + 12) +
      5 * ∑ j ∈ Finset.range e, (e.choose j : ℝ) * (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ)))

lemma totientLogErrConst_pos (ω_max e : ℕ) : 0 < totientLogErrConst ω_max e := by
  unfold totientLogErrConst
  have hsum_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range e,
      (e.choose j : ℝ) * (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ)) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h1 : (0 : ℝ) < (2 * (e : ℝ) + 12) +
      5 * ∑ j ∈ Finset.range e, (e.choose j : ℝ) * (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ)) :=
    by linarith
  exact mul_pos (by positivity) h1

/-- **Uniform 1D Reciprocal-Totient Log-Moment Asymptotic**:
For every `W ≥ 1` with `W.primeFactors.card ≤ ω_max`, every `e : ℕ`, and every `Z ≥ 1`,
$$\left|\sum_{\substack{1 \le r \le \lfloor Z \rfloor_+ \\ \mathrm{Squarefree}\, r \land \gcd(r, W) = 1}}
  \frac{(\log r)^e}{\varphi(r)}
  - \frac{\varphi(W)}{W} \cdot \frac{(\log Z)^{e + 1}}{e + 1}\right|
  \;\le\; \mathrm{totientLogErrConst}(\omega_{\max}, e) \cdot (1 + \log Z)^e.$$ -/
theorem sum_totient_inv_log_pow_approx {W ω_max : ℕ}
    (hW : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max) (e : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) :
    |(∑ r ∈ (Finset.Icc 1 ⌊Z⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
        (Real.log (r : ℝ)) ^ e / (r.totient : ℝ)) -
      ((W.totient : ℝ) / (W : ℝ)) * ((Real.log Z) ^ (e + 1) / ((e : ℝ) + 1))| ≤
      totientLogErrConst ω_max e * (1 + Real.log Z) ^ e := by
  classical
  let N : ℕ := ⌊Z⌋₊
  let L : ℝ := 1 + Real.log Z
  let K : ℝ := (2 : ℝ) ^ ω_max * Real.exp 8
  have hZ0 : 0 ≤ Z := by linarith
  have hlogZ_nn : 0 ≤ Real.log Z := Real.log_nonneg hZ
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hL_nn : 0 ≤ L := by linarith
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hK_bound : (∑ a ∈ Finset.Icc 1 N, |kappaW W a| * fourthRoot (a : ℝ)) ≤ K :=
    sum_Icc_abs_kappaW_mul_fourthRoot_le hW hω N
  have hK_abs_bound : (∑ a ∈ Finset.Icc 1 N, |kappaW W a|) ≤ K := by
    refine (Finset.sum_le_sum (fun a ha => ?_)).trans hK_bound
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_fourthRoot ha1)
  -- Step 1: Double-sum convolution identity `∑_{r ≤ N} g_W(r) (log r)^e = ∑_{a ≤ N} κ_W(a) ∑_{b ≤ N/a} (log(ab))^e / b`.
  have hconv : (∑ r ∈ (Finset.Icc 1 N).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
      (Real.log (r : ℝ)) ^ e / (r.totient : ℝ)) =
      ∑ a ∈ Finset.Icc 1 N, kappaW W a *
        ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (((a * b : ℕ) : ℝ))) ^ e / (b : ℝ) := by
    rw [Finset.sum_filter]
    have hrw : ∀ r ∈ Finset.Icc 1 N,
        (if Squarefree r ∧ Nat.Coprime r W then (Real.log (r : ℝ)) ^ e / (r.totient : ℝ) else 0) =
        ∑ a ∈ Finset.Icc 1 N,
          if a ∣ r then kappaW W a * ((Real.log (r : ℝ)) ^ e / ((r / a : ℕ) : ℝ)) else 0 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrN : r ≤ N := (Finset.mem_Icc.mp hr).2
      have hdiv := sum_divisors_kappaW_div W hr1
      have h1 : (if Squarefree r ∧ Nat.Coprime r W then
          (Real.log (r : ℝ)) ^ e / (r.totient : ℝ) else 0) =
          (if Squarefree r ∧ Nat.Coprime r W then 1 / (r.totient : ℝ) else 0) *
            (Real.log (r : ℝ)) ^ e := by
        split_ifs <;> ring
      rw [h1, ← hdiv, Finset.sum_mul, ← Finset.sum_filter]
      have hset : (Finset.Icc 1 N).filter (· ∣ r) = r.divisors := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, had⟩ => ⟨had, by omega⟩,
          fun ⟨had, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos had hr1, le_trans (Nat.le_of_dvd hr1 had) hrN⟩,
            had⟩⟩
      rw [hset]
      refine Finset.sum_congr rfl (fun a _ => by ring)
    rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have himg : (Finset.Icc 1 N).filter (a ∣ ·) = (Finset.Icc 1 (N / a)).image (a * ·) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hr1, hrN⟩, b, rfl⟩
        have hb1 : 1 ≤ b := by
          by_contra hb0; have : b = 0 := by omega
          subst this; simp at hr1
        exact ⟨b, ⟨hb1, (Nat.le_div_iff_mul_le ha1).mpr (by simpa [mul_comm] using hrN)⟩, rfl⟩
      · rintro ⟨b, ⟨hb1, hbN⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos ha1 hb1,
          by simpa [mul_comm] using (Nat.le_div_iff_mul_le ha1).mp hbN⟩, ⟨b, rfl⟩⟩
    rw [himg, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left ha1 hxy)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Nat.mul_div_cancel_left b ha1]
  rw [show ⌊Z⌋₊ = N from rfl, hconv]
  -- Step 2: Split `(log(ab))^e = (log b)^e + ∑_{j < e} C(e, j) (log b)^j (log a)^{e - j}`.
  have hbinom_split :
      (∑ a ∈ Finset.Icc 1 N, kappaW W a *
        ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (((a * b : ℕ) : ℝ))) ^ e / (b : ℝ)) =
      (∑ a ∈ Finset.Icc 1 N, kappaW W a *
        ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ e / (b : ℝ)) +
      (∑ j ∈ Finset.range e, (e.choose j : ℝ) *
        ∑ a ∈ Finset.Icc 1 N, (kappaW W a * (Real.log (a : ℝ)) ^ (e - j)) *
          ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ j / (b : ℝ)) := by
    have hper_ab : ∀ a ∈ Finset.Icc 1 N, ∀ b ∈ Finset.Icc 1 (N / a),
        (Real.log (((a * b : ℕ) : ℝ))) ^ e / (b : ℝ) =
          (Real.log (b : ℝ)) ^ e / (b : ℝ) +
            ∑ j ∈ Finset.range e,
              (e.choose j : ℝ) * (Real.log (a : ℝ)) ^ (e - j) *
                ((Real.log (b : ℝ)) ^ j / (b : ℝ)) := by
      intro a ha b hb
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).1
      rw [Nat.cast_mul, Real.log_mul ha_pos.ne' hb_pos.ne', add_comm (Real.log (a : ℝ)),
        add_pow (Real.log (b : ℝ)) (Real.log (a : ℝ)) e, Finset.sum_range_succ, add_comm, add_div]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have hper_a : ∀ a ∈ Finset.Icc 1 N,
        kappaW W a * (∑ b ∈ Finset.Icc 1 (N / a), (Real.log (((a * b : ℕ) : ℝ))) ^ e / (b : ℝ)) =
        (kappaW W a * ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ e / (b : ℝ)) +
          ∑ j ∈ Finset.range e, (e.choose j : ℝ) *
            ((kappaW W a * (Real.log (a : ℝ)) ^ (e - j)) *
              ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ j / (b : ℝ)) := by
      intro a ha
      rw [Finset.sum_congr rfl (hper_ab a ha), Finset.sum_add_distrib, mul_add]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    rw [Finset.sum_congr rfl hper_a, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
  rw [hbinom_split]
  -- Bound the lower binomial remainder (`j < e`).
  have hrem_j :
      |∑ j ∈ Finset.range e, (e.choose j : ℝ) *
        ∑ a ∈ Finset.Icc 1 N, (kappaW W a * (Real.log (a : ℝ)) ^ (e - j)) *
          ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ j / (b : ℝ)| ≤
      (K * (5 * ∑ j ∈ Finset.range e,
        (e.choose j : ℝ) * (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ)))) * L ^ e := by
    have hharm_5 : ∀ M : ℕ, M ≤ N →
        (∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / (b : ℝ)) ≤ 5 * L := by
      intro M hMN
      calc (∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / (b : ℝ))
          ≤ ∑ b ∈ Finset.Icc 1 N, (Real.log (b : ℝ)) ^ 0 / (b : ℝ) := by
            simp only [pow_zero]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN)
              (fun _ _ _ => by positivity)
        _ ≤ Real.log Z + 4 := by
            have h0 := sum_inv_mul_log_pow_approx 0 hZ
            dsimp only [N]
            simp only [zero_add, pow_one, Nat.cast_zero, div_one, mul_zero, pow_zero, mul_one] at h0 ⊢
            linarith [(abs_le.mp h0).2]
        _ ≤ 5 * L := by dsimp [L]; linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_j : ∀ j ∈ Finset.range e,
        |(e.choose j : ℝ) * ∑ a ∈ Finset.Icc 1 N, (kappaW W a * (Real.log (a : ℝ)) ^ (e - j)) *
            ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ j / (b : ℝ)| ≤
        ((e.choose j : ℝ) * (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ)) * K * 5) * L ^ e := by
      intro j hj
      have hj_lt : j < e := Finset.mem_range.mp hj
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hper_a :
          |∑ a ∈ Finset.Icc 1 N, (kappaW W a * (Real.log (a : ℝ)) ^ (e - j)) *
              ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ j / (b : ℝ)| ≤
          (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ) * K) * (5 * L ^ e) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ a ∈ Finset.Icc 1 N,
              |(kappaW W a * (Real.log (a : ℝ)) ^ (e - j)) *
                ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ j / (b : ℝ)|)
            ≤ ∑ a ∈ Finset.Icc 1 N,
                (|kappaW W a| * ((((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ)) *
                  fourthRoot (a : ℝ))) * (5 * L ^ e) := by
              refine Finset.sum_le_sum (fun a ha => ?_)
              rcases Finset.mem_Icc.mp ha with ⟨ha1, haN⟩
              have haR1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
              have hloga_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg haR1
              have hb_sum_nn : 0 ≤ ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ j / (b : ℝ) :=
                Finset.sum_nonneg (fun b hb =>
                  div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hb).1)) j)
                    (Nat.cast_nonneg b))
              rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hloga_nn _), abs_of_nonneg hb_sum_nn]
              have h1 : (Real.log (a : ℝ)) ^ (e - j) ≤
                  (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ)) * fourthRoot (a : ℝ) :=
                log_pow_le_mul_fourthRoot (e - j) haR1
              have h2 : (∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ j / (b : ℝ)) ≤
                  5 * L ^ e := by
                calc (∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ j / (b : ℝ))
                    ≤ ∑ b ∈ Finset.Icc 1 (N / a), L ^ j * ((1 : ℝ) / (b : ℝ)) := by
                      refine Finset.sum_le_sum (fun b hb => ?_)
                      rcases Finset.mem_Icc.mp hb with ⟨hb1, hbNa⟩
                      have hbZ : (b : ℝ) ≤ Z :=
                        le_trans (by exact_mod_cast (le_trans hbNa (Nat.div_le_self N a)))
                          (Nat.floor_le hZ0)
                      have hlb : Real.log (b : ℝ) ≤ L := by
                        have := Real.log_le_log (by exact_mod_cast hb1) hbZ
                        dsimp [L]; linarith
                      rw [mul_one_div]
                      exact div_le_div_of_nonneg_right
                        (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hb1)) hlb j)
                        (Nat.cast_nonneg b)
                  _ = L ^ j * ∑ b ∈ Finset.Icc 1 (N / a), (1 : ℝ) / (b : ℝ) := by
                      rw [← Finset.mul_sum]
                  _ ≤ L ^ j * (5 * L) :=
                      mul_le_mul_of_nonneg_left (hharm_5 (N / a) (Nat.div_le_self N a))
                        (pow_nonneg hL_nn j)
                  _ = 5 * L ^ (j + 1) := by rw [pow_succ]; ring
                  _ ≤ 5 * L ^ e :=
                      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by norm_num)
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 hb_sum_nn
                (mul_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (fourthRoot_nonneg _)))
          _ = (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ)) *
                (∑ a ∈ Finset.Icc 1 N, |kappaW W a| * fourthRoot (a : ℝ)) * (5 * L ^ e) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun a _ => by ring)
          _ ≤ (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ)) * K * (5 * L ^ e) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hK_bound (Nat.cast_nonneg _))
                (mul_nonneg (by norm_num) (pow_nonneg hL_nn e))
          _ = (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ) * K) * (5 * L ^ e) := by ring
      calc (e.choose j : ℝ) *
            |∑ a ∈ Finset.Icc 1 N, (kappaW W a * (Real.log (a : ℝ)) ^ (e - j)) *
              ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ j / (b : ℝ)|
          ≤ (e.choose j : ℝ) *
              ((((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ) * K) * (5 * L ^ e)) :=
            mul_le_mul_of_nonneg_left hper_a (Nat.cast_nonneg _)
        _ = ((e.choose j : ℝ) * (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ)) * K * 5) * L ^ e :=
            by ring
    calc (∑ j ∈ Finset.range e,
            |(e.choose j : ℝ) * ∑ a ∈ Finset.Icc 1 N,
              (kappaW W a * (Real.log (a : ℝ)) ^ (e - j)) *
                ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ j / (b : ℝ)|)
        ≤ ∑ j ∈ Finset.range e,
            ((e.choose j : ℝ) * (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ)) * K * 5) * L ^ e :=
          Finset.sum_le_sum hper_j
      _ = (K * (5 * ∑ j ∈ Finset.range e,
            (e.choose j : ℝ) * (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ)))) * L ^ e := by
          rw [← Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun j _ => by ring)
  -- Step 3: Bound the `j = e` main term against `(φ(W)/W) * (log Z)^{e+1} / (e + 1)`.
  have hmain_e :
      |(∑ a ∈ Finset.Icc 1 N, kappaW W a *
          ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ e / (b : ℝ)) -
        ((W.totient : ℝ) / (W : ℝ)) * ((Real.log Z) ^ (e + 1) / ((e : ℝ) + 1))| ≤
      (K * (2 * (e : ℝ) + 12)) * L ^ e := by
    -- 3a: Approximate inner `b`-sum by `(log(Z/a))^{e+1} / (e + 1)`.
    have h3a :
        |(∑ a ∈ Finset.Icc 1 N, kappaW W a *
            ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ e / (b : ℝ)) -
          (∑ a ∈ Finset.Icc 1 N, kappaW W a *
            ((Real.log (Z / (a : ℝ))) ^ (e + 1) / ((e : ℝ) + 1)))| ≤
        (K * (2 * (e : ℝ) + 4)) * L ^ e := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ a ∈ Finset.Icc 1 N,
              |kappaW W a * ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ e / (b : ℝ) -
                kappaW W a * ((Real.log (Z / (a : ℝ))) ^ (e + 1) / ((e : ℝ) + 1))|)
          ≤ ∑ a ∈ Finset.Icc 1 N, |kappaW W a| * ((2 * (e : ℝ) + 4) * L ^ e) := by
            refine Finset.sum_le_sum (fun a ha => ?_)
            rcases Finset.mem_Icc.mp ha with ⟨ha1, haN⟩
            have haR1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
            have haR_le_Z : (a : ℝ) ≤ Z :=
              le_trans (by exact_mod_cast haN) (Nat.floor_le hZ0)
            have hZa1 : 1 ≤ Z / (a : ℝ) := (one_le_div (by positivity)).mpr haR_le_Z
            have hfl : N / a = ⌊Z / (a : ℝ)⌋₊ := (floor_div_nat_eq hZ0 ha1).symm
            rw [← mul_sub, abs_mul, hfl]
            have happ := sum_inv_mul_log_pow_approx e hZa1
            have hZa_le_Z : Z / (a : ℝ) ≤ Z := div_le_self hZ0 haR1
            have hLZa : 1 + Real.log (Z / (a : ℝ)) ≤ L := by
              have := Real.log_le_log (by linarith) hZa_le_Z
              dsimp [L]; linarith
            have hpowL : (1 + Real.log (Z / (a : ℝ))) ^ e ≤ L ^ e :=
              pow_le_pow_left₀ (by have := Real.log_nonneg hZa1; linarith) hLZa e
            exact mul_le_mul_of_nonneg_left
              (happ.trans (mul_le_mul_of_nonneg_left hpowL (by positivity)))
              (abs_nonneg _)
        _ = (∑ a ∈ Finset.Icc 1 N, |kappaW W a|) * ((2 * (e : ℝ) + 4) * L ^ e) := by
            rw [← Finset.sum_mul]
        _ ≤ K * ((2 * (e : ℝ) + 4) * L ^ e) :=
            mul_le_mul_of_nonneg_right hK_abs_bound
              (mul_nonneg (by positivity) (pow_nonneg hL_nn e))
        _ = (K * (2 * (e : ℝ) + 4)) * L ^ e := by ring
    -- 3b: Replace `(log(Z/a))^{e+1}` by `(log Z)^{e+1}`.
    have h3b :
        |(∑ a ∈ Finset.Icc 1 N, kappaW W a *
            ((Real.log (Z / (a : ℝ))) ^ (e + 1) / ((e : ℝ) + 1))) -
          (∑ a ∈ Finset.Icc 1 N, kappaW W a) *
            ((Real.log Z) ^ (e + 1) / ((e : ℝ) + 1))| ≤
        (4 * K) * L ^ e := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ a ∈ Finset.Icc 1 N,
              |kappaW W a * ((Real.log (Z / (a : ℝ))) ^ (e + 1) / ((e : ℝ) + 1)) -
                kappaW W a * ((Real.log Z) ^ (e + 1) / ((e : ℝ) + 1))|)
          ≤ ∑ a ∈ Finset.Icc 1 N, (|kappaW W a| * fourthRoot (a : ℝ)) * (4 * L ^ e) := by
            refine Finset.sum_le_sum (fun a ha => ?_)
            rcases Finset.mem_Icc.mp ha with ⟨ha1, haN⟩
            have haR1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
            have haR_pos : (0 : ℝ) < (a : ℝ) := by linarith
            have haR_le_Z : (a : ℝ) ≤ Z :=
              le_trans (by exact_mod_cast haN) (Nat.floor_le hZ0)
            have hZa1 : 1 ≤ Z / (a : ℝ) := (one_le_div haR_pos).mpr haR_le_Z
            have hZa_le_Z : Z / (a : ℝ) ≤ Z := div_le_self hZ0 haR1
            have hlogZa_nn : 0 ≤ Real.log (Z / (a : ℝ)) := Real.log_nonneg hZa1
            have hlogZa_le : Real.log (Z / (a : ℝ)) ≤ Real.log Z :=
              Real.log_le_log (by linarith) hZa_le_Z
            have hdiff_nn : 0 ≤ (Real.log Z) ^ (e + 1) - (Real.log (Z / (a : ℝ))) ^ (e + 1) :=
              sub_nonneg.mpr (pow_le_pow_left₀ hlogZa_nn hlogZa_le (e + 1))
            have hdiff_le :
                ((Real.log Z) ^ (e + 1) - (Real.log (Z / (a : ℝ))) ^ (e + 1)) / ((e : ℝ) + 1) ≤
                (4 * fourthRoot (a : ℝ)) * L ^ e := by
              have hmv := pow_sub_pow_le_mul_sub (e + 1) hlogZa_nn hlogZa_le
              simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hmv
              have hsub_log : Real.log Z - Real.log (Z / (a : ℝ)) = Real.log (a : ℝ) := by
                rw [Real.log_div (by linarith) haR_pos.ne']
                ring
              rw [hsub_log] at hmv
              have he1_pos : (0 : ℝ) < (e : ℝ) + 1 := by positivity
              have hdiv1 :
                  ((Real.log Z) ^ (e + 1) - (Real.log (Z / (a : ℝ))) ^ (e + 1)) / ((e : ℝ) + 1) ≤
                  (Real.log Z) ^ e * Real.log (a : ℝ) := by
                rw [div_le_iff₀ he1_pos]
                linarith
              have hla : Real.log (a : ℝ) ≤ 4 * fourthRoot (a : ℝ) := by
                simpa using log_pow_le_mul_fourthRoot 1 haR1
              have hlZ : (Real.log Z) ^ e ≤ L ^ e :=
                pow_le_pow_left₀ hlogZ_nn (by dsimp [L]; linarith) e
              calc ((Real.log Z) ^ (e + 1) - (Real.log (Z / (a : ℝ))) ^ (e + 1)) / ((e : ℝ) + 1)
                  ≤ (Real.log Z) ^ e * Real.log (a : ℝ) := hdiv1
                _ ≤ L ^ e * (4 * fourthRoot (a : ℝ)) :=
                    mul_le_mul hlZ hla (Real.log_nonneg haR1) (pow_nonneg hL_nn e)
                _ = (4 * fourthRoot (a : ℝ)) * L ^ e := by ring
            have habs_d :
                |((Real.log (Z / (a : ℝ))) ^ (e + 1) / ((e : ℝ) + 1)) -
                  ((Real.log Z) ^ (e + 1) / ((e : ℝ) + 1))| =
                ((Real.log Z) ^ (e + 1) - (Real.log (Z / (a : ℝ))) ^ (e + 1)) / ((e : ℝ) + 1) := by
              rw [← neg_sub ((Real.log Z) ^ (e + 1) / ((e : ℝ) + 1)), abs_neg, ← sub_div,
                abs_of_nonneg (div_nonneg hdiff_nn (by positivity))]
            rw [← mul_sub, abs_mul, habs_d]
            calc |kappaW W a| *
                  (((Real.log Z) ^ (e + 1) - (Real.log (Z / (a : ℝ))) ^ (e + 1)) / ((e : ℝ) + 1))
                ≤ |kappaW W a| * ((4 * fourthRoot (a : ℝ)) * L ^ e) :=
                  mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
              _ = (|kappaW W a| * fourthRoot (a : ℝ)) * (4 * L ^ e) := by ring
        _ = (∑ a ∈ Finset.Icc 1 N, |kappaW W a| * fourthRoot (a : ℝ)) * (4 * L ^ e) := by
            rw [← Finset.sum_mul]
        _ ≤ K * (4 * L ^ e) :=
            mul_le_mul_of_nonneg_right hK_bound (mul_nonneg (by norm_num) (pow_nonneg hL_nn e))
        _ = (4 * K) * L ^ e := by ring
    -- 3c: Replace `∑_{a ≤ N} κ_W(a)` by `φ(W) / W`.
    have h3c :
        |(∑ a ∈ Finset.Icc 1 N, kappaW W a) * ((Real.log Z) ^ (e + 1) / ((e : ℝ) + 1)) -
          ((W.totient : ℝ) / (W : ℝ)) * ((Real.log Z) ^ (e + 1) / ((e : ℝ) + 1))| ≤
        (4 * K) * L ^ e := by
      rw [← sub_mul, abs_mul,
        abs_of_nonneg (div_nonneg (pow_nonneg hlogZ_nn (e + 1)) (by positivity))]
      have hkap := sum_kappaW_Icc_approx_totient_ratio hW hω hZ
      have he1_ge1 : (1 : ℝ) ≤ (e : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) e]
      calc |(∑ a ∈ Finset.Icc 1 N, kappaW W a) - (W.totient : ℝ) / (W : ℝ)| *
              ((Real.log Z) ^ (e + 1) / ((e : ℝ) + 1))
          ≤ (K / fourthRoot Z) * ((Real.log Z) ^ (e + 1)) := by
            refine mul_le_mul hkap
              (div_le_self (pow_nonneg hlogZ_nn (e + 1)) he1_ge1)
              (div_nonneg (pow_nonneg hlogZ_nn (e + 1)) (by linarith))
              (div_nonneg hK_nn (fourthRoot_nonneg Z))
        _ = K * (Real.log Z / fourthRoot Z) * (Real.log Z) ^ e := by
            rw [pow_succ]
            ring
        _ ≤ K * 4 * L ^ e := by
            have h1 := div_fourthRoot_mul_log_le hZ
            have h2 : (Real.log Z) ^ e ≤ L ^ e :=
              pow_le_pow_left₀ hlogZ_nn (by dsimp [L]; linarith) e
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hK_nn) h2
              (pow_nonneg hlogZ_nn e) (mul_nonneg hK_nn (by norm_num))
        _ = (4 * K) * L ^ e := by ring
    have htri3 : ∀ (x y z w : ℝ), |x - w| ≤ |x - y| + |y - z| + |z - w| := by
      intro x y z w
      have : x - w = (x - y) + (y - z) + (z - w) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    calc |(∑ a ∈ Finset.Icc 1 N, kappaW W a *
            ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ e / (b : ℝ)) -
          ((W.totient : ℝ) / (W : ℝ)) * ((Real.log Z) ^ (e + 1) / ((e : ℝ) + 1))|
        ≤ (K * (2 * (e : ℝ) + 4)) * L ^ e + (4 * K) * L ^ e + (4 * K) * L ^ e :=
          (htri3 _ _ _ _).trans (add_le_add (add_le_add h3a h3b) h3c)
      _ = (K * (2 * (e : ℝ) + 12)) * L ^ e := by ring
  -- Combine `hmain_e` and `hrem_j`.
  have htri2 : ∀ (A B M_val : ℝ), |(A + B) - M_val| ≤ |A - M_val| + |B| := by
    intro A B M_val
    have : (A + B) - M_val = (A - M_val) + B := by ring
    rw [this]
    exact abs_add_le _ _
  calc |((∑ a ∈ Finset.Icc 1 N, kappaW W a *
            ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ e / (b : ℝ)) +
          (∑ j ∈ Finset.range e, (e.choose j : ℝ) *
            ∑ a ∈ Finset.Icc 1 N, (kappaW W a * (Real.log (a : ℝ)) ^ (e - j)) *
              ∑ b ∈ Finset.Icc 1 (N / a), (Real.log (b : ℝ)) ^ j / (b : ℝ))) -
        ((W.totient : ℝ) / (W : ℝ)) * ((Real.log Z) ^ (e + 1) / ((e : ℝ) + 1))|
      ≤ (K * (2 * (e : ℝ) + 12)) * L ^ e +
          (K * (5 * ∑ j ∈ Finset.range e,
            (e.choose j : ℝ) * (((4 ^ (e - j) * (e - j).factorial : ℕ) : ℝ)))) * L ^ e :=
        (htri2 _ _ _).trans (add_le_add hmain_e hrem_j)
    _ = totientLogErrConst ω_max e * L ^ e := by
        unfold totientLogErrConst
        dsimp [K]
        ring

end TruthMines.UnconditionalPrimeGaps
