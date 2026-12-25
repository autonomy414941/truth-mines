module

public import TruthMines.Results.JacobiCubePartialSums.Alternating
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Positivity and monotonicity of the Jacobi cube series on `(0, 1)`

For `0 < z < 1` we prove `P(z) > 0` and `z P'(z) < 0`, where
`P(z) = ∑_{k ≥ 0} (-1)^k (2k+1) z^{k(k+1)}`.

Instead of Jacobi's product formula `P(z) = ∏ (1 - z^{2m})^3`, the proof uses the modular
transformation of the odd Hurwitz theta kernel that Mathlib proves
(`HurwitzZeta.oddKernel_functional_equation`). At the shift `a = 1/4` both kernels are values of
`P`:

* `oddKernel (1/4) x = (1/4) e^{-π x/16} P(e^{-π x/4})`,
* `sinKernel (1/4) t = 2 e^{-π t} P(e^{-4π t})`,

so for `s > 0`
`s^3 e^{-π s^2/16} P(e^{-π s^2/4}) = 8 e^{-π/s^2} P(e^{-4π/s^2})`.
When `s^2 ≥ 2` the point `z = e^{-π s^2/4}` is at most `1/2`, and the alternating-series bounds
give both signs directly. When `s^2 < 2` the dual point `e^{-4π/s^2}` is below `e^{-2π}`; the
identity transports positivity, and differentiating it in `s` transports the sign of `z P'(z)`.
-/

set_option autoImplicit false

@[expose] public section


namespace TruthMines.Results.JacobiCubePartialSums

open Finset Filter Topology Real HurwitzZeta

/-! ### Small arguments -/

lemma term_strictAnti {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) : StrictAnti (term z) := by
  refine strictAnti_nat_of_succ_lt fun k => ?_
  have hexp : (k + 1) * (k + 1 + 1) = k * (k + 1) + (2 * k + 2) := by ring
  have hzp : z ^ (2 * k + 2) ≤ z ^ 2 :=
    pow_le_pow_of_le_one hz0.le (by linarith) (by omega)
  have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith
  have hpos : 0 < z ^ (k * (k + 1)) := pow_pos hz0 _
  unfold term
  rw [hexp, pow_add]
  push_cast
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (2 * (k : ℝ) + 3) * z ^ (2 * k + 2) < 2 * k + 1 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right h1 hpos]

lemma derivTerm_succ_strictAnti {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    StrictAnti fun k => derivTerm z (k + 1) := by
  refine strictAnti_nat_of_succ_lt fun k => ?_
  have hexp : (k + 1 + 1) * (k + 1 + 1 + 1) = (k + 1) * (k + 1 + 1) + (2 * k + 4) := by ring
  have hzp : z ^ (2 * k + 4) ≤ z ^ 4 :=
    pow_le_pow_of_le_one hz0.le (by linarith) (by omega)
  have hz4 : z ^ 4 ≤ 1 / 16 := by
    have : z ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have hpos : 0 < z ^ ((k + 1) * (k + 1 + 1)) := pow_pos hz0 _
  simp only [derivTerm, term]
  rw [hexp, pow_add]
  push_cast
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : ((k : ℝ) + 2) * (k + 2 + 1) * (2 * (k + 2) + 1) * z ^ (2 * k + 4) <
      ((k : ℝ) + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) := by
    have hc : (0 : ℝ) ≤ ((k : ℝ) + 2) * (k + 2 + 1) * (2 * (k + 2) + 1) := by positivity
    have := mul_le_mul_of_nonneg_left (hzp.trans hz4) hc
    nlinarith
  nlinarith [mul_lt_mul_of_pos_right h1 hpos]

/-- The series `z P'(z)` written with the coefficients `c_k(z)`. -/
lemma mul_jacobiCubeSeriesDeriv (z : ℝ) :
    z * jacobiCubeSeriesDeriv z = ∑' k, (-1 : ℝ) ^ k * derivTerm z k := by
  rw [jacobiCubeSeriesDeriv, ← tsum_mul_left]
  exact tsum_congr fun k => mul_jacobiCubeSeriesDeriv_term z k

/-- Since `c_0 = 0`, `z P'(z) = -∑_i (-1)^i c_{i+1}(z)`. -/
lemma tsum_derivTerm_eq_neg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∑' k, (-1 : ℝ) ^ k * derivTerm z k = -∑' i, (-1 : ℝ) ^ i * derivTerm z (i + 1) := by
  have hs := summable_alternating (summable_derivTerm hz0 hz1) (derivTerm_nonneg hz0)
  rw [hs.tsum_eq_zero_add, ← tsum_neg]
  simp only [derivTerm_zero, mul_zero, zero_add, pow_succ]
  exact tsum_congr fun i => by ring

lemma jacobiCubeSeries_small_bounds {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    1 - 3 * z ^ 2 ≤ jacobiCubeSeries z ∧ jacobiCubeSeries z ≤ 1 := by
  have h := alternating_tsum_bounds (term z) (term_strictAnti hz0 hz1).antitone
    (term_nonneg hz0.le) (summable_term hz0.le (by linarith))
  rw [term_zero, term_one] at h
  exact h

lemma jacobiCubeSeries_small_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    0 < jacobiCubeSeries z := by
  have := (jacobiCubeSeries_small_bounds hz0 hz1).1
  nlinarith

lemma mulDeriv_small_bounds {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    -(6 * z ^ 2) ≤ ∑' k, (-1 : ℝ) ^ k * derivTerm z k ∧
      ∑' k, (-1 : ℝ) ^ k * derivTerm z k < 0 := by
  have hsum : Summable fun i => derivTerm z (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_derivTerm hz0.le (by linarith))
  have hanti := derivTerm_succ_strictAnti hz0 hz1
  have h := alternating_tsum_bounds (fun i => derivTerm z (i + 1)) hanti.antitone
    (fun i => derivTerm_nonneg hz0.le _) hsum
  have hpos := alternating_tsum_pos (fun i => derivTerm z (i + 1)) hanti
    (fun i => derivTerm_nonneg hz0.le _) hsum
  rw [tsum_derivTerm_eq_neg hz0.le (by linarith)]
  simp only [zero_add, derivTerm_one] at h
  constructor <;> linarith [h.2]

/-! ### Differentiability of `P` -/

lemma hasDerivAt_jacobiCubeSeries {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt jacobiCubeSeries (jacobiCubeSeriesDeriv z) z := by
  set r : ℝ := (1 + z) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hzr : z < r := by rw [hr]; linarith
  have hu : Summable fun n : ℕ => derivTerm r n / r :=
    (summable_derivTerm hr0.le hr1).div_const r
  have key := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r) (y₀ := z) (y := z)
    (g := fun (n : ℕ) (y : ℝ) => (-1 : ℝ) ^ n * term y n)
    (g' := fun (n : ℕ) (y : ℝ) =>
      (-1 : ℝ) ^ n * ((2 * n + 1) * (((n * (n + 1) : ℕ) : ℝ) * y ^ (n * (n + 1) - 1))))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => by
      unfold term
      exact ((hasDerivAt_pow (n * (n + 1)) y).const_mul (2 * (n : ℝ) + 1)).const_mul _)
    (fun n y hy => by
      have hy' : |y| ≤ r := (abs_lt.mpr ⟨hy.1, hy.2⟩).le
      have hcoef : (0 : ℝ) ≤ (2 * n + 1) * ((n * (n + 1) : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hr0, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + 1),
        Nat.abs_cast]
      have hp : |y| ^ (n * (n + 1) - 1) ≤ r ^ (n * (n + 1) - 1) :=
        pow_le_pow_left₀ (abs_nonneg y) hy' _
      have := natCast_mul_mul_pow_sub_one (n * (n + 1)) r
      simp only [derivTerm, term]
      nlinarith [mul_le_mul_of_nonneg_left hp hcoef])
    ⟨by linarith, hzr⟩
    (summable_alternating (summable_term hz0.le hz1) (term_nonneg hz0.le))
    ⟨by linarith, hzr⟩
  exact key

/-! ### The theta transformation at shift `1/4` -/

private lemma theta_term (x : ℝ) (k : ℕ) (c : ℝ) (hc : c = (-1 : ℝ) ^ k * (2 * k + 1) / 4) :
    c * rexp (-π * c ^ 2 * x) =
      1 / 4 * rexp (-π * x / 16) * ((-1 : ℝ) ^ k * term (rexp (-π * x / 4)) k) := by
  have hc2 : c ^ 2 = (2 * k + 1) ^ 2 / 16 := by
    rw [hc, div_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  unfold term
  rw [← Real.exp_nat_mul, hc2]
  have hE : rexp (-π * ((2 * k + 1) ^ 2 / 16) * x) =
      rexp (-π * x / 16) * rexp (((k * (k + 1) : ℕ) : ℝ) * (-π * x / 4)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hE, hc]
  ring

lemma oddKernel_quarter {x : ℝ} (hx : 0 < x) :
    oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x =
      1 / 4 * rexp (-π * x / 16) * jacobiCubeSeries (rexp (-π * x / 4)) := by
  have h := hasSum_int_oddKernel (1 / 4 : ℝ) hx
  set f : ℕ → ℝ := fun k => 1 / 4 * rexp (-π * x / 16) *
    ((-1 : ℝ) ^ k * term (rexp (-π * x / 4)) k) with hf
  have key : ∀ n : ℤ, ((n : ℝ) + 1 / 4) * rexp (-π * ((n : ℝ) + 1 / 4) ^ 2 * x) =
      f (Equiv.intEquivNat n) := by
    intro n
    rcases n with m | m
    · have he : Equiv.intEquivNat (Int.ofNat m) = 2 * m := by
        have : Equiv.intEquivNatSumNat (m : ℤ) = Sum.inl m := rfl
        simp [Equiv.intEquivNat, this]
      rw [he, hf]
      apply theta_term
      rw [pow_mul]
      push_cast
      norm_num
      ring
    · have he : Equiv.intEquivNat (Int.negSucc m) = 2 * m + 1 := by
        have : Equiv.intEquivNatSumNat (Int.negSucc m) = Sum.inr m := rfl
        simp [Equiv.intEquivNat, this]
      rw [he, hf]
      apply theta_term
      rw [pow_succ, pow_mul, Int.cast_negSucc]
      push_cast
      norm_num
      ring
  have h2 : HasSum (f ∘ Equiv.intEquivNat) (oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x) := by
    convert h using 1
    funext n
    exact (key n).symm
  rw [Equiv.hasSum_iff] at h2
  rw [← h2.tsum_eq, hf, tsum_mul_left, jacobiCubeSeries]

lemma sinKernel_quarter {t : ℝ} (ht : 0 < t) :
    sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t =
      2 * rexp (-π * t) * jacobiCubeSeries (rexp (-4 * π * t)) := by
  have h := hasSum_nat_sinKernel (1 / 4 : ℝ) ht
  set g : ℕ → ℕ := fun j => 2 * j + 1 with hg
  have hginj : Function.Injective g := fun a b hab => by simp only [hg] at hab; omega
  have hzero : ∀ n ∉ Set.range g,
      2 * (n : ℝ) * Real.sin (2 * π * (1 / 4) * n) * rexp (-π * n ^ 2 * t) = 0 := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · have : 2 * π * (1 / 4) * (n : ℝ) = r * π := by rw [hr]; push_cast; ring
      rw [this, Real.sin_nat_mul_pi]
      ring
    · exact absurd ⟨r, by rw [hr]⟩ hn
  rw [← hginj.hasSum_iff hzero] at h
  have hterm : ∀ j : ℕ,
      ((fun n : ℕ => 2 * (n : ℝ) * Real.sin (2 * π * (1 / 4) * n) * rexp (-π * n ^ 2 * t)) ∘ g)
        j = 2 * rexp (-π * t) * ((-1 : ℝ) ^ j * term (rexp (-4 * π * t)) j) := by
    intro j
    simp only [Function.comp, hg, term]
    have hs : 2 * π * (1 / 4) * ((2 * j + 1 : ℕ) : ℝ) = j * π + π / 2 := by push_cast; ring
    rw [hs, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← Real.exp_nat_mul]
    have hE : rexp (-π * ((2 * j + 1 : ℕ) : ℝ) ^ 2 * t) =
        rexp (-π * t) * rexp (((j * (j + 1) : ℕ) : ℝ) * (-4 * π * t)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hE]
    push_cast
    ring
  rw [funext hterm] at h
  rw [← h.tsum_eq, tsum_mul_left, jacobiCubeSeries]

/-- The transformation identity
`s^3 e^{-π s^2/16} P(e^{-π s^2/4}) = 8 e^{-π/s^2} P(e^{-4π/s^2})` for `s > 0`. -/
lemma theta_identity {s : ℝ} (hs : 0 < s) :
    s ^ 3 * rexp (-π * s ^ 2 / 16) * jacobiCubeSeries (rexp (-π * s ^ 2 / 4)) =
      8 * rexp (-π / s ^ 2) * jacobiCubeSeries (rexp (-4 * π / s ^ 2)) := by
  have hx : 0 < s ^ 2 := by positivity
  have hfe := oddKernel_functional_equation ((1 / 4 : ℝ) : UnitAddCircle) (s ^ 2)
  rw [oddKernel_quarter hx, sinKernel_quarter (by positivity)] at hfe
  have hpow : (s ^ 2) ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hs.le]
    norm_num
  rw [hpow, mul_one_div, mul_one_div] at hfe
  have hs3 : s ^ 3 ≠ 0 := by positivity
  field_simp at hfe
  have e1 : -π * s ^ 2 / 16 = -(π * s ^ 2 / 16) := by ring
  have e2 : -π * s ^ 2 / 4 = -(π * s ^ 2 / 4) := by ring
  have e3 : -π / s ^ 2 = -(π / s ^ 2) := by ring
  have e4 : -4 * π / s ^ 2 = -(4 * π / s ^ 2) := by ring
  rw [e1, e2, e3, e4]
  linear_combination hfe

/-! ### Numerical facts -/

lemma exp_neg_pi_div_two_le : rexp (-(π / 2)) ≤ 1 / 2 := by
  have h := Real.add_one_le_exp (π / 2)
  have hpi := Real.pi_gt_three
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

lemma exp_neg_two_pi_le : rexp (-(2 * π)) ≤ 1 / 32 := by
  have h := Real.add_one_le_exp (π / 2)
  have hpi := Real.pi_gt_three
  have h4 : rexp (2 * π) = rexp (π / 2) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hb : (5 / 2 : ℝ) ≤ rexp (π / 2) := by linarith
  have h32 : (32 : ℝ) ≤ rexp (2 * π) := by
    rw [h4]
    calc (32 : ℝ) ≤ (5 / 2) ^ 4 := by norm_num
      _ ≤ rexp (π / 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hb 4
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-! ### Differentiating the transformation identity -/

lemma exp_neg_mul_sq_lt_one {s : ℝ} (hs : 0 < s) : rexp (-π * s ^ 2 / 4) < 1 := by
  have h : -π * s ^ 2 / 4 < 0 := by
    have := mul_pos Real.pi_pos (pow_pos hs 2)
    linarith
  exact (Real.exp_lt_exp.mpr h).trans_eq Real.exp_zero

lemma hasDerivAt_theta_lhs {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun s => s ^ 3 * rexp (-π * s ^ 2 / 16) * jacobiCubeSeries (rexp (-π * s ^ 2 / 4)))
      (3 * s ^ 2 * rexp (-π * s ^ 2 / 16) * jacobiCubeSeries (rexp (-π * s ^ 2 / 4)) -
        π / 8 * s ^ 4 * rexp (-π * s ^ 2 / 16) * jacobiCubeSeries (rexp (-π * s ^ 2 / 4)) -
        π / 2 * s ^ 4 * rexp (-π * s ^ 2 / 16) *
          (rexp (-π * s ^ 2 / 4) * jacobiCubeSeriesDeriv (rexp (-π * s ^ 2 / 4)))) s := by
  have h1 := hasDerivAt_pow 3 s
  have h2 := (((hasDerivAt_pow 2 s).const_mul (-π)).div_const 16).exp
  have hA := (((hasDerivAt_pow 2 s).const_mul (-π)).div_const 4).exp
  have h3 := (hasDerivAt_jacobiCubeSeries (Real.exp_pos _) (exp_neg_mul_sq_lt_one hs)).comp s hA
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  ring

lemma hasDerivAt_theta_rhs {s : ℝ} (hs : 0 < s) (hb1 : rexp (-4 * π / s ^ 2) < 1) :
    HasDerivAt
      (fun s => 8 * rexp (-π / s ^ 2) * jacobiCubeSeries (rexp (-4 * π / s ^ 2)))
      (16 * π * rexp (-π / s ^ 2) * jacobiCubeSeries (rexp (-4 * π / s ^ 2)) / s ^ 3 +
        64 * π * rexp (-π / s ^ 2) *
          (rexp (-4 * π / s ^ 2) * jacobiCubeSeriesDeriv (rexp (-4 * π / s ^ 2))) / s ^ 3) s := by
  have hne : s ^ 2 ≠ 0 := by positivity
  have hF := ((hasDerivAt_const s (-π)).div (hasDerivAt_pow 2 s) hne).exp
  have hB := ((hasDerivAt_const s (-4 * π)).div (hasDerivAt_pow 2 s) hne).exp
  have h3 := (hasDerivAt_jacobiCubeSeries (Real.exp_pos _) hb1).comp s hB
  refine ((hF.const_mul 8).mul h3).congr_deriv ?_
  simp only [Function.comp_apply, Pi.div_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl,
    pow_one]
  field_simp
  ring

/-! ### Main analytic statement -/

/-- For `s > 0` and `z = e^{-π s^2/4}`: `P(z) > 0` and `z P'(z) < 0`. -/
lemma jacobiCubeSeries_signs_exp {s : ℝ} (hs : 0 < s) :
    0 < jacobiCubeSeries (rexp (-π * s ^ 2 / 4)) ∧
      ∑' k, (-1 : ℝ) ^ k * derivTerm (rexp (-π * s ^ 2 / 4)) k < 0 := by
  have ha0 : 0 < rexp (-π * s ^ 2 / 4) := Real.exp_pos _
  have hpi := Real.pi_gt_three
  have hs2pos : 0 < s ^ 2 := by positivity
  rcases le_or_gt 2 (s ^ 2) with hs2 | hs2
  · -- `z ≤ e^{-π/2} ≤ 1/2`: direct alternating bounds
    have ha1 : rexp (-π * s ^ 2 / 4) ≤ 1 / 2 := by
      refine le_trans ?_ exp_neg_pi_div_two_le
      rw [Real.exp_le_exp]
      nlinarith
    exact ⟨jacobiCubeSeries_small_pos ha0 ha1, (mulDeriv_small_bounds ha0 ha1).2⟩
  · -- the dual point `b = e^{-4π/s^2}` is below `e^{-2π}`
    have hb0 : 0 < rexp (-4 * π / s ^ 2) := Real.exp_pos _
    have hb32 : rexp (-4 * π / s ^ 2) ≤ 1 / 32 := by
      refine le_trans ?_ exp_neg_two_pi_le
      rw [Real.exp_le_exp, div_le_iff₀ hs2pos]
      nlinarith
    have hb1 : rexp (-4 * π / s ^ 2) ≤ 1 / 2 := by linarith
    have hI := theta_identity hs
    have heq : (fun s => s ^ 3 * rexp (-π * s ^ 2 / 16) * jacobiCubeSeries (rexp (-π * s ^ 2 / 4)))
        =ᶠ[𝓝 s] (fun s => 8 * rexp (-π / s ^ 2) * jacobiCubeSeries (rexp (-4 * π / s ^ 2))) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      exact theta_identity hu
    have hD := (hasDerivAt_theta_lhs hs).unique
      ((hasDerivAt_theta_rhs hs (by linarith)).congr_of_eventuallyEq heq)
    obtain ⟨hC1, hC2⟩ := jacobiCubeSeries_small_bounds hb0 hb1
    obtain ⟨hY1, hY2⟩ := mulDeriv_small_bounds hb0 hb1
    rw [← mul_jacobiCubeSeriesDeriv] at hY1 hY2 ⊢
    have hE0 : 0 < rexp (-π * s ^ 2 / 16) := Real.exp_pos _
    have hF0 : 0 < rexp (-π / s ^ 2) := Real.exp_pos _
    set a := rexp (-π * s ^ 2 / 4)
    set b := rexp (-4 * π / s ^ 2)
    set E := rexp (-π * s ^ 2 / 16)
    set F := rexp (-π / s ^ 2)
    set X := a * jacobiCubeSeriesDeriv a
    set Y := b * jacobiCubeSeriesDeriv b
    set C := jacobiCubeSeries b
    set Pa := jacobiCubeSeries a
    have hCpos : 0 < C := by nlinarith
    have hs3 : 0 < s ^ 3 := by positivity
    have hPa : 0 < Pa := by
      have h3E : 0 < s ^ 3 * E := by positivity
      have : 0 < s ^ 3 * E * Pa := by rw [hI]; positivity
      exact pos_of_mul_pos_right this h3E.le
    refine ⟨hPa, ?_⟩
    have hD3 : 3 * s ^ 5 * E * Pa - π / 8 * s ^ 7 * E * Pa - π / 2 * s ^ 7 * E * X =
        16 * π * F * C + 64 * π * F * Y := by
      have hs3' : s ^ 3 ≠ 0 := hs3.ne'
      have hcancel : s ^ 3 * (16 * π * F * C / s ^ 3 + 64 * π * F * Y / s ^ 3) =
          16 * π * F * C + 64 * π * F * Y := by
        field_simp
      linear_combination s ^ 3 * hD + hcancel
    have hkey : π / 2 * s ^ 7 * E * X =
        8 * F * (3 * s ^ 2 * C - π / 8 * s ^ 4 * C - 2 * π * C - 8 * π * Y) := by
      linear_combination -hD3 + (3 * s ^ 2 - π / 8 * s ^ 4) * hI
    have hpi2 := Real.pi_gt_d2
    have hpi3 := Real.pi_lt_d2
    have hbr : 3 * s ^ 2 * C - π / 8 * s ^ 4 * C - 2 * π * C - 8 * π * Y < 0 := by
      have k1 : s ^ 2 * C ≤ 2 * C := mul_le_mul_of_nonneg_right hs2.le hCpos.le
      have k2 : 0 ≤ π / 8 * s ^ 4 * C := by positivity
      have hb2 : b ^ 2 ≤ 1 / 1024 := by
        have := pow_le_pow_left₀ hb0.le hb32 2
        norm_num at this ⊢
        linarith
      have k3 : (6 - 2 * π) * C ≤ (6 - 2 * π) * (1 - 3 * b ^ 2) :=
        mul_le_mul_of_nonpos_left hC1 (by linarith)
      have k4 : b ^ 2 * (54 * π - 18) ≤ 1 / 1024 * (54 * π - 18) :=
        mul_le_mul_of_nonneg_right hb2 (by linarith)
      have k5 : 0 ≤ 8 * π * (Y + 6 * b ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hneg : π / 2 * s ^ 7 * E * X < 0 := by
      rw [hkey]
      exact mul_neg_of_pos_of_neg (by positivity) hbr
    have hc : 0 < π / 2 * s ^ 7 * E := by positivity
    by_contra hX
    have := mul_nonneg hc.le (not_lt.mp hX)
    linarith

/-- Every `z ∈ (0, 1)` is `e^{-π s^2/4}` for some `s > 0`. -/
lemma exists_exp_param {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∃ s : ℝ, 0 < s ∧ rexp (-π * s ^ 2 / 4) = z := by
  have hlog : Real.log z < 0 := Real.log_neg hz0 hz1
  have hq : 0 < -4 * Real.log z / π := div_pos (by linarith) Real.pi_pos
  refine ⟨Real.sqrt (-4 * Real.log z / π), Real.sqrt_pos.mpr hq, ?_⟩
  rw [Real.sq_sqrt hq.le]
  have : -π * (-4 * Real.log z / π) / 4 = Real.log z := by
    field_simp
  rw [this, Real.exp_log hz0]

/-- **Positivity.** `P(z) > 0` for `0 < z < 1`. -/
theorem jacobiCubeSeries_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : 0 < jacobiCubeSeries z := by
  obtain ⟨s, hs, rfl⟩ := exists_exp_param hz0 hz1
  exact (jacobiCubeSeries_signs_exp hs).1

/-- **Monotonicity.** `z P'(z) = ∑_k (-1)^k k(k+1)(2k+1) z^{k(k+1)} < 0` for `0 < z < 1`. -/
theorem tsum_derivTerm_neg {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∑' k, (-1 : ℝ) ^ k * derivTerm z k < 0 := by
  obtain ⟨s, hs, rfl⟩ := exists_exp_param hz0 hz1
  exact (jacobiCubeSeries_signs_exp hs).2

end TruthMines.Results.JacobiCubePartialSums
