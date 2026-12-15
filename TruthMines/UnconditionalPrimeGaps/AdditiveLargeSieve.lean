import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Nat.GCD.Basic

/-!
# Unconditional Additive Large Sieve via Gallagher's Sobolev Inequality

Proves the unconditional additive large sieve inequality for arbitrary complex coefficients
`a : ℕ → ℂ` on `[M + 1, M + N]` evaluated at all Farey fractions `r / q` (`1 ≤ q ≤ Q`,
`0 ≤ r < q`, `Nat.Coprime r q`):

`∑_{q=1}^Q ∑_{(r, q) = 1} ‖∑_{n=M+1}^{M+N} a_n e(n r / q)‖^2 ≤ (Q^2 + 2π N) ∑_{n=M+1}^{M+N} ‖a_n‖^2`.

The proof follows Gallagher's elementary 1D Sobolev + Parseval method:
1. 1D Sobolev inequality `f x ≤ (1/δ) ∫_{x-δ/2}^{x+δ/2} f + ∫_{x-δ/2}^{x+δ/2} |f'|` via FTC.
2. Pairwise disjointness of `[r/q - δ/2, r/q + δ/2] ⊆ [-δ/2, 1 - δ/2]` at `δ = 1 / Q^2`.
3. Exact Parseval identity on `[0, 1]` for centered exponential polynomials and their derivatives.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set

namespace TruthMines.UnconditionalPrimeGaps

/-- Complex exponential `e(x) = exp(2π i x)`. -/
noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

lemma eChar_sub (x y : ℝ) : eChar (x - y) = eChar x * star (eChar y) := by
  unfold eChar
  have hconj : star (Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]
  rw [hconj, ← Complex.exp_add]
  congr 1
  push_cast; ring

lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  have h : (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eChar_periodic_int (k : ℤ) (x : ℝ) : eChar ((k : ℝ) * (x + 1)) = eChar ((k : ℝ) * x) := by
  have h : (k : ℝ) * (x + 1) = (k : ℝ) * x + (k : ℝ) := by ring
  rw [h, eChar_add, eChar_int, mul_one]

lemma hasDerivAt_eChar_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => eChar (c * t)) ((2 * Real.pi * Complex.I * (c : ℂ)) * eChar (c * x)) x := by
  unfold eChar
  have hlin : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (c : ℂ)) * (t : ℂ))
      (2 * Real.pi * Complex.I * (c : ℂ)) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * Real.pi * Complex.I * (c : ℂ))
  have hcomp := (Complex.hasDerivAt_exp _).comp x hlin
  convert hcomp using 1
  · ext t; congr 1; push_cast; ring
  · rw [mul_comm]; congr 2; push_cast; ring

/-- Exact orthogonality integral `∫_0^1 e(k t) dt = if k = 0 then 1 else 0` for `k : ℤ`. -/
lemma integral_eChar_int (k : ℤ) :
    (∫ t in (0 : ℝ)..1, eChar ((k : ℝ) * t)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp [eChar]
  · have hc : (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · apply mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        · exact Complex.I_ne_zero
      · exact Complex.ofReal_ne_zero.mpr (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun t => eChar ((k : ℝ) * t) / (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ))
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (eChar ((k : ℝ) * t)) t := by
      intro t _
      have hd := (hasDerivAt_eChar_mul (k : ℝ) t).div_const (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ))
      convert hd using 1
      rw [mul_div_cancel_left₀ _ hc]
    have hint : IntervalIntegrable (fun t : ℝ => eChar ((k : ℝ) * t)) volume 0 1 := by
      have hcont : Continuous (fun t : ℝ => eChar ((k : ℝ) * t)) := by
        unfold eChar; fun_prop
      exact hcont.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    have h1 : eChar ((k : ℝ) * 1) = 1 := by simpa using eChar_int k
    have h0 : eChar ((k : ℝ) * 0) = 1 := by simp [eChar]
    rw [h1, h0, sub_self]

/-- Exponential polynomial `S(t) = ∑_{n=M+1}^{M+N} a_n e(n t)`. -/
noncomputable def trigPoly (M N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N), a n * eChar ((n : ℝ) * t)

/-- Centered exponential polynomial `S_c(t) = ∑_{n=M+1}^{M+N} a_n e((n - M - N/2) t)`. -/
noncomputable def centeredTrigPoly (M N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N),
    a n * eChar (((n : ℝ) - (M : ℝ) - (N : ℝ) / 2) * t)

/-- Derivative of `centeredTrigPoly M N a`. -/
noncomputable def centeredTrigPolyDeriv (M N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N),
    (a n * (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ))) *
      eChar (((n : ℝ) - (M : ℝ) - (N : ℝ) / 2) * t)

lemma norm_centeredTrigPoly_eq (M N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖centeredTrigPoly M N a t‖ = ‖trigPoly M N a t‖ := by
  have h : centeredTrigPoly M N a t =
      eChar (-((M : ℝ) + (N : ℝ) / 2) * t) * trigPoly M N a t := by
    unfold centeredTrigPoly trigPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have he : ((n : ℝ) - (M : ℝ) - (N : ℝ) / 2) * t =
        -((M : ℝ) + (N : ℝ) / 2) * t + (n : ℝ) * t := by ring
    rw [he, eChar_add]
    ring
  rw [h, norm_mul, norm_eChar, one_mul]

lemma hasDerivAt_centeredTrigPoly (M N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (centeredTrigPoly M N a) (centeredTrigPolyDeriv M N a t) t := by
  unfold centeredTrigPoly centeredTrigPolyDeriv
  have hd : ∀ n ∈ Finset.Icc (M + 1) (M + N),
      HasDerivAt (fun x : ℝ => a n * eChar (((n : ℝ) - (M : ℝ) - (N : ℝ) / 2) * x))
        ((a n * (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ))) *
          eChar (((n : ℝ) - (M : ℝ) - (N : ℝ) / 2) * t)) t := by
    intro n _
    have h1 := (hasDerivAt_eChar_mul ((n : ℝ) - (M : ℝ) - (N : ℝ) / 2) t).const_mul (a n)
    simpa [mul_assoc] using h1
  simpa using HasDerivAt.fun_sum hd

lemma norm_sq_centeredTrigPoly_periodic (M N : ℕ) (a : ℕ → ℂ) :
    Function.Periodic (fun t : ℝ => ‖centeredTrigPoly M N a t‖ ^ 2) 1 := by
  intro t
  dsimp only
  rw [norm_centeredTrigPoly_eq, norm_centeredTrigPoly_eq]
  congr 2
  unfold trigPoly
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  simpa using eChar_periodic_int (n : ℤ) t

lemma norm_centeredTrigPolyDeriv_periodic (M N : ℕ) (a : ℕ → ℂ) :
    Function.Periodic (fun t : ℝ => ‖centeredTrigPolyDeriv M N a t‖) 1 := by
  intro t
  let b : ℕ → ℂ := fun n =>
    a n * (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ))
  change ‖centeredTrigPoly M N b (t + 1)‖ = ‖centeredTrigPoly M N b t‖
  rw [norm_centeredTrigPoly_eq, norm_centeredTrigPoly_eq]
  congr 1
  unfold trigPoly
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  simpa using eChar_periodic_int (n : ℤ) t

/-- Exact Parseval identity for `centeredTrigPoly` on `[0, 1]`. -/
theorem parseval_centeredTrigPoly (M N : ℕ) (a : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖centeredTrigPoly M N a t‖ ^ 2) =
      ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 := by
  have hre : (∫ t in (0 : ℝ)..1, ((‖centeredTrigPoly M N a t‖ ^ 2 : ℝ) : ℂ)) =
      ((∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ t : ℝ, ((‖centeredTrigPoly M N a t‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc (M + 1) (M + N), ∑ m ∈ Finset.Icc (M + 1) (M + N),
          (a n * star (a m)) * eChar ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
      intro t
      rw [norm_centeredTrigPoly_eq, Complex.ofReal_pow, ← Complex.mul_conj', trigPoly, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [starRingEnd_apply, star_mul']
      have hsub : ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) = (n : ℝ) * t - (m : ℝ) * t := by
        push_cast; ring
      rw [hsub, eChar_sub]
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [intervalIntegral.integral_finsetSum]
      · have hterm : ∀ m ∈ Finset.Icc (M + 1) (M + N),
            (∫ t in (0 : ℝ)..1, (a n * star (a m)) *
              eChar ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) =
            if m = n then ((‖a n‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro m _
          rw [intervalIntegral.integral_const_mul, integral_eChar_int]
          split_ifs with h1 h2
          · have hmn : m = n := by omega
            subst hmn
            rw [mul_one, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
          · exfalso; omega
          · exfalso; omega
          · rw [mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ n]
        simp [hn]
      · intro m _
        have hcont : Continuous (fun t : ℝ => (a n * star (a m)) *
            eChar ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) := by
          unfold eChar; fun_prop
        exact hcont.intervalIntegrable 0 1
    · intro n _
      have hcont : Continuous (fun t : ℝ => ∑ m ∈ Finset.Icc (M + 1) (M + N),
          (a n * star (a m)) * eChar ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) := by
        refine continuous_finsetSum _ fun m _ => ?_
        unfold eChar; fun_prop
      exact hcont.intervalIntegrable 0 1
  have hcast : (∫ t in (0 : ℝ)..1, ((‖centeredTrigPoly M N a t‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ t in (0 : ℝ)..1, ‖centeredTrigPoly M N a t‖ ^ 2 : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hcast] at hre
  exact Complex.ofReal_injective hre

/-- Parseval upper bound for the derivative of `centeredTrigPoly` on `[0, 1]`. -/
theorem parseval_centeredTrigPolyDeriv_le (M N : ℕ) (a : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖centeredTrigPolyDeriv M N a t‖ ^ 2) ≤
      (Real.pi * (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 := by
  let b : ℕ → ℂ := fun n =>
    a n * (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ))
  have hEq : (∫ t in (0 : ℝ)..1, ‖centeredTrigPolyDeriv M N a t‖ ^ 2) =
      ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 :=
    parseval_centeredTrigPoly M N b
  rw [hEq, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  have hnorm_b : ‖b n‖ = ‖a n‖ * (2 * Real.pi * |(n : ℝ) - (M : ℝ) - (N : ℝ) / 2|) := by
    dsimp [b]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    ring
  rw [hnorm_b]
  have habs : |(n : ℝ) - (M : ℝ) - (N : ℝ) / 2| ≤ (N : ℝ) / 2 := by
    have hn1 : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hn2 : (n : ℝ) ≤ (M : ℝ) + (N : ℝ) := by exact_mod_cast hn.2
    rw [abs_le]
    constructor <;> linarith
  have hfac : 2 * Real.pi * |(n : ℝ) - (M : ℝ) - (N : ℝ) / 2| ≤ Real.pi * (N : ℝ) := by
    nlinarith [Real.pi_pos]
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsq : (2 * Real.pi * |(n : ℝ) - (M : ℝ) - (N : ℝ) / 2|) ^ 2 ≤ (Real.pi * (N : ℝ)) ^ 2 :=
    sq_le_sq' (by nlinarith [Real.pi_pos, abs_nonneg ((n : ℝ) - (M : ℝ) - (N : ℝ) / 2)]) hfac
  nlinarith [sq_nonneg ‖a n‖]

/-- **Gallagher's 1D Sobolev Lemma**: for any `C^1` real-valued function `f` and `δ > 0`,
`f x ≤ (1 / δ) * ∫_{x - δ/2}^{x + δ/2} f(t) dt + ∫_{x - δ/2}^{x + δ/2} |f'(t)| dt`. -/
theorem gallagher_sobolev_le {f f' : ℝ → ℝ} {x δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ t ∈ Icc (x - δ / 2) (x + δ / 2), HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (x - δ / 2) (x + δ / 2))) :
    f x ≤ (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), f t) +
      ∫ t in (x - δ / 2)..(x + δ / 2), |f' t| := by
  have hle_ab : x - δ / 2 ≤ x + δ / 2 := by linarith
  have hf_cont : ContinuousOn f (Icc (x - δ / 2) (x + δ / 2)) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hpt : ∀ t ∈ Icc (x - δ / 2) (x + δ / 2),
      f x ≤ f t + ∫ u in (x - δ / 2)..(x + δ / 2), |f' u| := by
    intro t ht
    have hsub : uIcc t x ⊆ Icc (x - δ / 2) (x + δ / 2) := by
      intro u hu
      rw [mem_uIcc] at hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
    have hftc : (∫ u in t..x, f' u) = f x - f t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hf u (hsub hu))
        ((hf'_cont.mono hsub).intervalIntegrable)
    have h1 : f x - f t ≤ |∫ u in t..x, f' u| := by
      rw [← hftc]; exact le_abs_self _
    have h2 : |∫ u in t..x, f' u| ≤ ∫ u in (min t x)..(max t x), |f' u| := by
      rcases le_total t x with htx | hxt
      · rw [min_eq_left htx, max_eq_right htx]
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm htx (f := f')
      · rw [min_eq_right hxt, max_eq_left hxt, intervalIntegral.integral_symm, abs_neg]
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm hxt (f := f')
    have h3 : (∫ u in (min t x)..(max t x), |f' u|) ≤ ∫ u in (x - δ / 2)..(x + δ / 2), |f' u| := by
      have ha : x - δ / 2 ≤ min t x := le_min ht.1 (by linarith)
      have hb : max t x ≤ x + δ / 2 := max_le ht.2 (by linarith)
      have hmin_le : min t x ≤ max t x := min_le_max
      have hint_abs : ContinuousOn (fun u => |f' u|) (Icc (x - δ / 2) (x + δ / 2)) :=
        hf'_cont.abs
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        ((hint_abs.mono (Icc_subset_Icc_right (hmin_le.trans hb))).intervalIntegrable_of_Icc (μ := volume) ha)
        ((hint_abs.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc (μ := volume) hmin_le)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        ((hint_abs.mono (Icc_subset_Icc_right hb)).intervalIntegrable_of_Icc (μ := volume) (ha.trans hmin_le))
        ((hint_abs.mono (Icc_subset_Icc_left (ha.trans hmin_le))).intervalIntegrable_of_Icc (μ := volume) hb)
      have hnn1 : 0 ≤ ∫ u in (x - δ / 2)..(min t x), |f' u| :=
        intervalIntegral.integral_nonneg ha (fun u _ => abs_nonneg _)
      have hnn2 : 0 ≤ ∫ u in (max t x)..(x + δ / 2), |f' u| :=
        intervalIntegral.integral_nonneg hb (fun u _ => abs_nonneg _)
      linarith
    linarith
  have hint_f : IntervalIntegrable f volume (x - δ / 2) (x + δ / 2) :=
    hf_cont.intervalIntegrable_of_Icc hle_ab
  have hint_const : IntervalIntegrable
      (fun _ : ℝ => ∫ u in (x - δ / 2)..(x + δ / 2), |f' u|) volume (x - δ / 2) (x + δ / 2) :=
    intervalIntegrable_const
  have hint_mono := intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const
    (hint_f.add hint_const) hpt
  rw [intervalIntegral.integral_add hint_f hint_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const] at hint_mono
  simp only [smul_eq_mul] at hint_mono
  have hlen : x + δ / 2 - (x - δ / 2) = δ := by ring
  rw [hlen] at hint_mono
  have hdiv : f x ≤ ((∫ t in (x - δ / 2)..(x + δ / 2), f t) +
      δ * ∫ u in (x - δ / 2)..(x + δ / 2), |f' u|) / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have hsimp : ((∫ t in (x - δ / 2)..(x + δ / 2), f t) +
      δ * ∫ u in (x - δ / 2)..(x + δ / 2), |f' u|) / δ =
      (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), f t) +
      ∫ u in (x - δ / 2)..(x + δ / 2), |f' u| := by
    field_simp [hδ.ne']
  linarith

/-- Derivative of `t ↦ ‖g t‖^2` for a `C^1` complex-valued function `g : ℝ → ℂ`. -/
lemma hasDerivAt_norm_sq_complex {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x => ‖g x‖ ^ 2) (2 * (g' * star (g t)).re) t := by
  have h1 : HasDerivAt (fun x => (g x).re ^ 2 + (g x).im ^ 2)
      (2 * (g t).re * g'.re + 2 * (g t).im * g'.im) t := by
    have hre : HasDerivAt (fun x => (g x).re) g'.re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
    have him : HasDerivAt (fun x => (g x).im) g'.im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg
    have hre2 := hre.pow 2
    have him2 := him.pow 2
    convert hre2.add him2 using 1
    ring
  convert h1 using 1
  · ext x
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  · simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

/-- Sum of integrals of a nonnegative integrable function over pairwise disjoint subintervals
`Ioo (c i - δ/2) (c i + δ/2) ⊆ Ioo a b` is bounded by `∫_a^b g`. -/
lemma sum_intervalIntegral_le_of_disjoint {ι : Type*} (s : Finset ι)
    {g : ℝ → ℝ} {a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hg_nn : ∀ t, 0 ≤ g t) (hg_cont : Continuous g)
    (c : ι → ℝ)
    (hsub : ∀ i ∈ s, a ≤ c i - δ / 2 ∧ c i + δ / 2 ≤ b)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |c i - c j|) :
    (∑ i ∈ s, ∫ t in (c i - δ / 2)..(c i + δ / 2), g t) ≤ ∫ t in a..b, g t := by
  have hle : ∀ i ∈ s, c i - δ / 2 ≤ c i + δ / 2 := fun _ _ => by linarith
  have hset_eq : ∀ i ∈ s,
      (∫ t in (c i - δ / 2)..(c i + δ / 2), g t) =
        ∫ t in Ioo (c i - δ / 2) (c i + δ / 2), g t := by
    intro i hi
    rw [intervalIntegral.integral_of_le (hle i hi), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [Finset.sum_congr rfl hset_eq]
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hpw : PairwiseDisjoint (s : Set ι) (fun i => Ioo (c i - δ / 2) (c i + δ / 2)) := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    have hsep := hdisj i hi j hj hij
    rcases le_abs.mp hsep with h1 | h1 <;> linarith [hti.1, hti.2, htj.1, htj.2]
  have hint_union : IntegrableOn g (Ioo a b) volume :=
    (hg_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint_each : ∀ i ∈ s, IntegrableOn g (Ioo (c i - δ / 2) (c i + δ / 2)) volume := by
    intro i hi
    exact hint_union.mono_set (Ioo_subset_Ioo (hsub i hi).1 (hsub i hi).2)
  rw [← MeasureTheory.integral_biUnion_finset s (fun i _ => measurableSet_Ioo) hpw hint_each]
  refine MeasureTheory.setIntegral_mono_set hint_union (Filter.Eventually.of_forall hg_nn) ?_
  exact Filter.Eventually.of_forall fun t ht => by
    rcases mem_iUnion₂.mp ht with ⟨i, hi, hti⟩
    exact Ioo_subset_Ioo (hsub i hi).1 (hsub i hi).2 hti

/-- The finite set of Farey fractions `⟨q, r⟩` with `1 ≤ q ≤ Q`, `0 ≤ r < q`, `Nat.Coprime r q`. -/
def fareyFinset (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 Q).sigma fun q => (Finset.range q).filter (Nat.Coprime · q)

lemma farey_sep {Q : ℕ} {p₁ p₂ : Σ _ : ℕ, ℕ}
    (hp₁ : p₁ ∈ fareyFinset Q) (hp₂ : p₂ ∈ fareyFinset Q) (hne : p₁ ≠ p₂) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| := by
  rcases p₁ with ⟨q₁, r₁⟩
  rcases p₂ with ⟨q₂, r₂⟩
  simp only [fareyFinset, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
    Finset.mem_range] at hp₁ hp₂
  rcases hp₁ with ⟨⟨hq₁1, hq₁Q⟩, hr₁lt, hcop₁⟩
  rcases hp₂ with ⟨⟨hq₂1, hq₂Q⟩, hr₂lt, hcop₂⟩
  have hq₁pos : (0 : ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂pos : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have hnum_ne : (r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) ≠ 0 := by
    intro hzero
    have heq_nat : r₁ * q₂ = r₂ * q₁ := by omega
    have hq1_dvd : q₁ ∣ q₂ := by
      have hd : q₁ ∣ r₁ * q₂ := ⟨r₂, by rw [heq_nat]; ring⟩
      exact hcop₁.symm.dvd_of_dvd_mul_left hd
    have hq2_dvd : q₂ ∣ q₁ := by
      have hd : q₂ ∣ r₂ * q₁ := ⟨r₁, by rw [← heq_nat]; ring⟩
      exact hcop₂.symm.dvd_of_dvd_mul_left hd
    have hqeq : q₁ = q₂ := Nat.dvd_antisymm hq1_dvd hq2_dvd
    subst hqeq
    have hreq : r₁ = r₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₁) heq_nat
    subst hreq
    exact hne rfl
  have habs_int : (1 : ℝ) ≤ |((r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ)| := Int.one_le_abs hnum_ne
    exact_mod_cast h1
  have hdiff : |(r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ)| =
      |((r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    rw [div_sub_div _ _ hq₁pos.ne' hq₂pos.ne', abs_div, abs_of_pos (mul_pos hq₁pos hq₂pos)]
    push_cast; ring_nf
  dsimp only
  rw [hdiff]
  have hprod_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have h1 : (q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₁Q
    have h2 : (q₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₂Q
    nlinarith
  calc (1 : ℝ) / (Q : ℝ) ^ 2
      ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hq₁pos hq₂pos) hprod_le
    _ ≤ |((r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        div_le_div_of_nonneg_right habs_int (mul_pos hq₁pos hq₂pos).le

/-- **Unconditional Additive Large Sieve Inequality** (Gallagher's Sobolev-Parseval bound):
for any `Q ≥ 1`, `M, N : ℕ`, and `a : ℕ → ℂ`,
`∑_{q=1}^Q ∑_{(r, q) = 1} ‖trigPoly M N a (r / q)‖^2 ≤ (Q^2 + 2π N) ∑_{n=M+1}^{M+N} ‖a n‖^2`. -/
theorem additive_large_sieve (Q M N : ℕ) (hQ : 1 ≤ Q) (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (Nat.Coprime · q),
      ‖trigPoly M N a ((r : ℝ) / (q : ℝ))‖ ^ 2) ≤
    ((Q : ℝ) ^ 2 + 2 * Real.pi * (N : ℝ)) *
      ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 := by
  let δ : ℝ := 1 / (Q : ℝ) ^ 2
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let f : ℝ → ℝ := fun t => ‖centeredTrigPoly M N a t‖ ^ 2
  let f' : ℝ → ℝ := fun t =>
    2 * (centeredTrigPolyDeriv M N a t * star (centeredTrigPoly M N a t)).re
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t :=
    fun t => hasDerivAt_norm_sq_complex (hasDerivAt_centeredTrigPoly M N a t)
  have hcont_S : Continuous (centeredTrigPoly M N a) := by
    unfold centeredTrigPoly
    refine continuous_finsetSum _ fun n _ => ?_
    unfold eChar; fun_prop
  have hcont_S' : Continuous (centeredTrigPolyDeriv M N a) := by
    unfold centeredTrigPolyDeriv
    refine continuous_finsetSum _ fun n _ => ?_
    unfold eChar; fun_prop
  have hf_cont : Continuous f := (hcont_S.norm).pow 2
  have hf'_cont : Continuous f' := by
    dsimp [f']
    exact continuous_const.mul (Complex.continuous_re.comp (hcont_S'.mul (continuous_star.comp hcont_S)))
  have hsum_eq : (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (Nat.Coprime · q),
        ‖trigPoly M N a ((r : ℝ) / (q : ℝ))‖ ^ 2) =
      ∑ p ∈ fareyFinset Q, f ((p.2 : ℝ) / (p.1 : ℝ)) := by
    rw [fareyFinset, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    dsimp [f]
    rw [norm_centeredTrigPoly_eq]
  rw [hsum_eq]
  have hsob : (∑ p ∈ fareyFinset Q, f ((p.2 : ℝ) / (p.1 : ℝ))) ≤
      (1 / δ) * (∑ p ∈ fareyFinset Q,
        ∫ t in ((p.2 : ℝ) / (p.1 : ℝ) - δ / 2)..((p.2 : ℝ) / (p.1 : ℝ) + δ / 2), f t) +
      ∑ p ∈ fareyFinset Q,
        ∫ t in ((p.2 : ℝ) / (p.1 : ℝ) - δ / 2)..((p.2 : ℝ) / (p.1 : ℝ) + δ / 2), |f' t| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ =>
      gallagher_sobolev_le hδ (fun t _ => hf_deriv t) hf'_cont.continuousOn
  have hsub : ∀ p ∈ fareyFinset Q,
      -(δ / 2) ≤ (p.2 : ℝ) / (p.1 : ℝ) - δ / 2 ∧ (p.2 : ℝ) / (p.1 : ℝ) + δ / 2 ≤ 1 - δ / 2 := by
    rintro ⟨q, r⟩ hp
    simp only [fareyFinset, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_range] at hp
    rcases hp with ⟨⟨hq1, hqQ⟩, hrlt, _⟩
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    dsimp only
    constructor
    · have : (0 : ℝ) ≤ (r : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg r) hqpos.le
      linarith
    · have hrle : (r : ℝ) ≤ (q : ℝ) - 1 := by
        have : r + 1 ≤ q := hrlt
        have : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
        linarith
      have hdiv : (r : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
        rw [div_le_iff₀ hqpos]
        have : (1 - 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) - 1 := by field_simp [hqpos.ne']
        linarith
      have h1q : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
        have hqleQ2 : (q : ℝ) ≤ (Q : ℝ) ^ 2 := by
          have h1 : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
          have h2 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
          nlinarith
        exact one_div_le_one_div_of_le hqpos hqleQ2
      dsimp [δ]
      linarith
  have hdisj : ∀ p₁ ∈ fareyFinset Q, ∀ p₂ ∈ fareyFinset Q, p₁ ≠ p₂ →
      δ ≤ |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| :=
    fun _ hp₁ _ hp₂ hne => farey_sep hp₁ hp₂ hne
  have hab : -(δ / 2) ≤ 1 - δ / 2 := by linarith
  have hf_sum_le := sum_intervalIntegral_le_of_disjoint (fareyFinset Q) hδ hab
    (fun t => sq_nonneg _) hf_cont (fun p => (p.2 : ℝ) / (p.1 : ℝ)) hsub hdisj
  have hf'_sum_le := sum_intervalIntegral_le_of_disjoint (fareyFinset Q) hδ hab
    (fun t => abs_nonneg _) hf'_cont.abs (fun p => (p.2 : ℝ) / (p.1 : ℝ)) hsub hdisj
  have hf_per : (∫ t in (-(δ / 2))..(1 - δ / 2), f t) = ∫ t in (0 : ℝ)..1, f t := by
    have h := (norm_sq_centeredTrigPoly_periodic M N a).intervalIntegral_add_eq (-(δ / 2)) 0
    simpa [sub_eq_add_neg, add_comm] using h
  have hf'_le_prod : ∀ t : ℝ, |f' t| ≤
      2 * (‖centeredTrigPoly M N a t‖ * ‖centeredTrigPolyDeriv M N a t‖) := by
    intro t
    dsimp [f']
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hre_le : |(centeredTrigPolyDeriv M N a t * star (centeredTrigPoly M N a t)).re| ≤
        ‖centeredTrigPolyDeriv M N a t * star (centeredTrigPoly M N a t)‖ :=
      Complex.abs_re_le_norm _
    rw [norm_mul, norm_star, mul_comm ‖centeredTrigPolyDeriv M N a t‖] at hre_le
    rw [← Complex.star_def]
    linarith
  have hprod_per : Function.Periodic
      (fun t : ℝ => 2 * (‖centeredTrigPoly M N a t‖ * ‖centeredTrigPolyDeriv M N a t‖)) 1 := by
    intro t
    have h1 : ‖centeredTrigPoly M N a (t + 1)‖ = ‖centeredTrigPoly M N a t‖ := by
      have hsq := norm_sq_centeredTrigPoly_periodic M N a t
      nlinarith [norm_nonneg (centeredTrigPoly M N a (t + 1)), norm_nonneg (centeredTrigPoly M N a t)]
    have h2 := norm_centeredTrigPolyDeriv_periodic M N a t
    simp only [h1, h2]
  have hprod_int_le : (∫ t in (-(δ / 2))..(1 - δ / 2), |f' t|) ≤
      2 * ∫ t in (0 : ℝ)..1, ‖centeredTrigPoly M N a t‖ * ‖centeredTrigPolyDeriv M N a t‖ := by
    have hcont_prod : Continuous (fun t => 2 * (‖centeredTrigPoly M N a t‖ * ‖centeredTrigPolyDeriv M N a t‖)) :=
      continuous_const.mul (hcont_S.norm.mul hcont_S'.norm)
    have hm := intervalIntegral.integral_mono_on hab (hf'_cont.abs.intervalIntegrable (μ := volume) _ _)
      (hcont_prod.intervalIntegrable (μ := volume) _ _) (fun t _ => hf'_le_prod t)
    have hp := hprod_per.intervalIntegral_add_eq (-(δ / 2)) 0
    have hp' : (∫ t in (-(δ / 2))..(1 - δ / 2),
        2 * (‖centeredTrigPoly M N a t‖ * ‖centeredTrigPolyDeriv M N a t‖)) =
        2 * ∫ t in (0 : ℝ)..1, ‖centeredTrigPoly M N a t‖ * ‖centeredTrigPolyDeriv M N a t‖ := by
      rw [← intervalIntegral.integral_const_mul]
      simpa [sub_eq_add_neg, add_comm] using hp
    linarith
  have hcs : (∫ t in (0 : ℝ)..1, ‖centeredTrigPoly M N a t‖ * ‖centeredTrigPolyDeriv M N a t‖) ≤
      Real.pi * (N : ℝ) * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 := by
    by_cases hN0 : N = 0
    · subst hN0
      have hS0 : ∀ t, centeredTrigPoly M 0 a t = 0 := by
        intro t; unfold centeredTrigPoly
        have : Finset.Icc (M + 1) (M + 0) = ∅ := by ext x; simp
        rw [this]; simp
      simp [hS0]
    · have hlam : 0 < Real.pi * (N : ℝ) :=
        mul_pos Real.pi_pos (by exact_mod_cast Nat.pos_of_ne_zero hN0)
      have hamgm : ∀ t : ℝ,
          ‖centeredTrigPoly M N a t‖ * ‖centeredTrigPolyDeriv M N a t‖ ≤
            ((Real.pi * (N : ℝ)) / 2) * ‖centeredTrigPoly M N a t‖ ^ 2 +
            (1 / (2 * (Real.pi * (N : ℝ)))) * ‖centeredTrigPolyDeriv M N a t‖ ^ 2 := by
        intro t
        have hsq : 0 ≤ (Real.pi * (N : ℝ) * ‖centeredTrigPoly M N a t‖ -
            ‖centeredTrigPolyDeriv M N a t‖) ^ 2 := sq_nonneg _
        have h1 : 2 * (Real.pi * (N : ℝ)) *
            (‖centeredTrigPoly M N a t‖ * ‖centeredTrigPolyDeriv M N a t‖) ≤
            (Real.pi * (N : ℝ)) ^ 2 * ‖centeredTrigPoly M N a t‖ ^ 2 +
            ‖centeredTrigPolyDeriv M N a t‖ ^ 2 := by nlinarith
        have h2 : ‖centeredTrigPoly M N a t‖ * ‖centeredTrigPolyDeriv M N a t‖ ≤
            ((Real.pi * (N : ℝ)) ^ 2 * ‖centeredTrigPoly M N a t‖ ^ 2 +
              ‖centeredTrigPolyDeriv M N a t‖ ^ 2) / (2 * (Real.pi * (N : ℝ))) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have h3 : ((Real.pi * (N : ℝ)) ^ 2 * ‖centeredTrigPoly M N a t‖ ^ 2 +
              ‖centeredTrigPolyDeriv M N a t‖ ^ 2) / (2 * (Real.pi * (N : ℝ))) =
            ((Real.pi * (N : ℝ)) / 2) * ‖centeredTrigPoly M N a t‖ ^ 2 +
            (1 / (2 * (Real.pi * (N : ℝ)))) * ‖centeredTrigPolyDeriv M N a t‖ ^ 2 := by
          field_simp [hlam.ne']
        linarith
      have hint1 : IntervalIntegrable (fun t => ‖centeredTrigPoly M N a t‖ ^ 2) volume 0 1 :=
        (hcont_S.norm.pow 2).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun t => ‖centeredTrigPolyDeriv M N a t‖ ^ 2) volume 0 1 :=
        (hcont_S'.norm.pow 2).intervalIntegrable 0 1
      have hintL : IntervalIntegrable
          (fun t => ‖centeredTrigPoly M N a t‖ * ‖centeredTrigPolyDeriv M N a t‖) volume 0 1 :=
        (hcont_S.norm.mul hcont_S'.norm).intervalIntegrable 0 1
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hintL
        ((hint1.const_mul _).add (hint2.const_mul _)) (fun t _ => hamgm t)
      rw [intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      rw [parseval_centeredTrigPoly] at hmono
      have hp2 := parseval_centeredTrigPolyDeriv_le M N a
      have hfac_nn : 0 ≤ 1 / (2 * (Real.pi * (N : ℝ))) := by positivity
      have hstep := mul_le_mul_of_nonneg_left hp2 hfac_nn
      have hsimpl : ((Real.pi * (N : ℝ)) / 2) * (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2) +
          (1 / (2 * (Real.pi * (N : ℝ)))) *
            ((Real.pi * (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2) =
          Real.pi * (N : ℝ) * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 := by
        field_simp [hlam.ne']; ring
      linarith
  have h1delta : 1 / δ = (Q : ℝ) ^ 2 := by dsimp [δ]; field_simp [hQpos.ne']
  have hf_int_eq : (∫ t in (0 : ℝ)..1, f t) = ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 :=
    parseval_centeredTrigPoly M N a
  have h1 : (1 / δ) * (∑ p ∈ fareyFinset Q,
      ∫ t in ((p.2 : ℝ) / (p.1 : ℝ) - δ / 2)..((p.2 : ℝ) / (p.1 : ℝ) + δ / 2), f t) ≤
      (Q : ℝ) ^ 2 * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hf_sum_le (by positivity : 0 ≤ 1 / δ)
    rw [hf_per, hf_int_eq, h1delta] at hmul
    rw [h1delta]
    exact hmul
  linarith

end TruthMines.UnconditionalPrimeGaps
