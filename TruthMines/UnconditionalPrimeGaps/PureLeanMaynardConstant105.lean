import TruthMines.MaynardMultiBodySieve.MultiBodyCorrelations
import TruthMines.TwinPrimeActiveTubeBounds.SimplexPolynomials
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Pure-Lean Proof of `M_{105} > 4` and General Simplex Moment Calculus

Self-contained pure-kernel proof that the `105`-dimensional Maynard–Tao standard-simplex
variational constant satisfies `M_{105} > 4` (`(4 : ℝ) < standardMaynardConstant 104`), with zero
external certificates, together with the general `n`-dimensional simplex monomial and Newton
`P_2`-power-sum integration formulas used by the multidimensional Selberg lattice asymptotics:

1. **All-Dimension Simplex Monomial-Collar Beta Formula
   (`setIntegral_dilatedSimplex_monomial_mul_collar`)**:
   For all `n : ℕ`, `e : Fin n → ℕ`, `β : ℕ`, and `0 ≤ scale`,
   $$\int_{\mathrm{scale} \cdot R_n} \left(\prod_{j=0}^{n-1} t_j^{e_j}\right)
     \left(\mathrm{scale} - \sum_{j=0}^{n-1} t_j\right)^\beta dt
     = \frac{\left(\prod_{j=0}^{n-1} e_j!\right) \beta!}{\left(n + \beta + \sum_j e_j\right)!}
       \, \mathrm{scale}^{\,n + \beta + \sum_j e_j}.$$
2. **All-`m` Symmetric `P_2` Moment Recurrence (`setIntegral_dilatedSimplex_p2_pow_mul_collar`)
   and Kronecker-Packed Modular Evaluation (`packedP2`)**:
   Evaluates $\int_{\mathrm{scale} \cdot R_n} (\sum_j t_j^2)^m (\mathrm{scale} - \sum_j t_j)^\beta dt$
   in closed factorial form for all `m, n, β : ℕ`, and proves exact agreement with a carry-free
   Kronecker-packed single-integer modular power (`packedP2`) evaluated natively in GMP.
3. **Pure-`ℤ` `(1 - P_1)^a P_2^b` Basis Algebra, Exact Fiber Operator, and `M_{105} > 4`
   (`four_lt_standardMaynardConstant_104`)**:
   Certifies the 42-term degree-11 integer polynomial `k105Poly` on `R_{105}` via exact 52-digit
   and 70-digit integer arithmetic (`105 * E_J > 4 * 128 * (12!)^2 * E_I`, ratio
   `4.002069761878718… > 4`), and proves `IsCoordPolynomial` monomial-sum decomposability for the
   sieve bridge.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory
open TruthMines.TwinPrimeActiveTubeBounds
open TruthMines.MaynardMultiBodySieve

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: All-Dimension Simplex Monomial-Collar Beta Calculus -/

/-- Sum of coordinates `P_1(t) = ∑_{j=0}^{n-1} t_j`. -/
def coordSum {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, t j

/-- Sum of squared coordinates `P_2(t) = ∑_{j=0}^{n-1} t_j^2`. -/
def coordSqSum {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (t j) ^ 2

/-- Rising factorial quotient `∏_{i=1}^k (m + i) = (m + k)! / m!`. -/
def factQuot (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (m + k + 1) * factQuot m k

lemma factorial_mul_factQuot (m k : ℕ) :
    m.factorial * factQuot m k = (m + k).factorial := by
  induction k with
  | zero => simp [factQuot]
  | succ k ih =>
    calc m.factorial * factQuot m (k + 1)
        = (m + k + 1) * (m.factorial * factQuot m k) := by
          dsimp [factQuot]; ring
      _ = (m + k + 1) * (m + k).factorial := by rw [ih]
      _ = (m + (k + 1)).factorial := by
          rw [← add_assoc, ← Nat.factorial_succ]

lemma factQuot_cast_eq_div {m N : ℕ} (h : m ≤ N) :
    (factQuot m (N - m) : ℝ) = (N.factorial : ℝ) / (m.factorial : ℝ) := by
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [eq_div_iff hm]
  have hnat : m.factorial * factQuot m (N - m) = N.factorial := by
    rw [factorial_mul_factQuot, Nat.add_sub_of_le h]
  have hcast : ((m.factorial * factQuot m (N - m) : ℕ) : ℝ) = (N.factorial : ℝ) :=
    congrArg Nat.cast hnat
  simpa [Nat.cast_mul, mul_comm] using hcast

lemma factQuot_mul_factQuot_eq_choose_mul_two_fact {b r : ℕ} (hr : r ≤ b) :
    factQuot (b - r) r * factQuot r r = b.choose r * (2 * r).factorial := by
  have hpos : 0 < r.factorial * (b - r).factorial :=
    Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (b - r))
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : (b - r).factorial * factQuot (b - r) r = b.factorial := by
    rw [factorial_mul_factQuot, Nat.sub_add_cancel hr]
  have h2 : r.factorial * factQuot r r = (2 * r).factorial := by
    rw [factorial_mul_factQuot, two_mul]
  have hchoose : b.choose r * r.factorial * (b - r).factorial = b.factorial :=
    Nat.choose_mul_factorial_mul_factorial hr
  calc (factQuot (b - r) r * factQuot r r) * (r.factorial * (b - r).factorial)
      = ((b - r).factorial * factQuot (b - r) r) * (r.factorial * factQuot r r) := by ring
    _ = b.factorial * (2 * r).factorial := by rw [h1, h2]
    _ = (b.choose r * r.factorial * (b - r).factorial) * (2 * r).factorial := by rw [← hchoose]
    _ = (b.choose r * (2 * r).factorial) * (r.factorial * (b - r).factorial) := by ring

lemma coordSum_insertNth_zero {n : ℕ} (u : ℝ) (s : Fin n → ℝ) :
    coordSum ((0 : Fin (n + 1)).insertNth u s) = u + coordSum s := by
  unfold coordSum
  rw [Fin.sum_univ_succAbove _ (0 : Fin (n + 1))]
  have h0 : (0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) u s 0 = u :=
    Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin (n + 1)) u s
  have h1 : ∑ j : Fin n,
      (0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) u s ((0 : Fin (n + 1)).succAbove j) =
      ∑ j : Fin n, s j :=
    Finset.sum_congr rfl (fun j _ =>
      Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin (n + 1)) u s j)
  rw [h0, h1]

lemma coordSqSum_insertNth_zero {n : ℕ} (u : ℝ) (s : Fin n → ℝ) :
    coordSqSum ((0 : Fin (n + 1)).insertNth u s) = u ^ 2 + coordSqSum s := by
  unfold coordSqSum
  rw [Fin.sum_univ_succAbove _ (0 : Fin (n + 1))]
  have h0 : ((0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) u s 0) ^ 2 = u ^ 2 :=
    congrArg (· ^ 2) (Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin (n + 1)) u s)
  have h1 : ∑ j : Fin n,
      ((0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) u s ((0 : Fin (n + 1)).succAbove j)) ^ 2 =
      ∑ j : Fin n, (s j) ^ 2 :=
    Finset.sum_congr rfl (fun j _ =>
      congrArg (· ^ 2)
        (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin (n + 1)) u s j))
  rw [h0, h1]

/-- **All-Dimension Simplex Monomial-Collar Integral**:
For every dimension `n : ℕ`, exponent tuple `e : Fin n → ℕ`, collar degree `β : ℕ`, and
`0 ≤ scale`,
$$\int_{\mathrm{scale} \cdot R_n} \left(\prod_j t_j^{e_j}\right)
  \left(\mathrm{scale} - \sum_j t_j\right)^\beta dt
  = \frac{\left(\prod_j e_j!\right) \beta!}{\left(n + \beta + \sum_j e_j\right)!}
    \, \mathrm{scale}^{\,n + \beta + \sum_j e_j}.$$ -/
theorem setIntegral_dilatedSimplex_monomial_mul_collar (n : ℕ) (e : Fin n → ℕ) (β : ℕ)
    {scale : ℝ} (hscale : 0 ≤ scale) :
    (∫ t in dilatedSimplex n scale,
      (∏ j : Fin n, (t j) ^ (e j)) * (scale - ∑ j : Fin n, t j) ^ β) =
      ((((∏ j : Fin n, (e j).factorial) * β.factorial : ℕ) : ℝ) /
        (((n + β + ∑ j : Fin n, e j).factorial : ℕ) : ℝ)) *
        scale ^ (n + β + ∑ j : Fin n, e j) := by
  induction n generalizing β with
  | zero =>
    rw [setIntegral_dilatedSimplex_zero hscale]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, sub_zero, one_mul,
      zero_add, add_zero]
    have hfac : ((β.factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero β)
    rw [div_self hfac, one_mul]
  | succ n ih =>
    let G : (Fin (n + 1) → ℝ) → ℝ :=
      fun t => (∏ j : Fin (n + 1), (t j) ^ (e j)) * (scale - ∑ j : Fin (n + 1), t j) ^ β
    have hcont : Continuous G := by
      refine (continuous_finsetProd Finset.univ (fun j _ => (continuous_apply j).pow (e j))).mul ?_
      exact (continuous_const.sub (continuous_finsetSum Finset.univ
        (fun j _ => continuous_apply j))).pow β
    have hInt : IntegrableOn G (dilatedSimplex (n + 1) scale) volume :=
      hcont.continuousOn.integrableOn_compact (isCompact_dilatedSimplex (n + 1) hscale)
    change (∫ t in dilatedSimplex (n + 1) scale, G t) = _
    rw [setIntegral_dilatedSimplex_eq_iterated scale (0 : Fin (n + 1)) G hInt]
    let e' : Fin n → ℕ := fun j => e ((0 : Fin (n + 1)).succAbove j)
    have hslice : (∫ s in dilatedSimplex n scale,
        ∫ u in (0 : ℝ)..(scale - ∑ j : Fin n, s j), G ((0 : Fin (n + 1)).insertNth u s)) =
        ((((e 0).factorial * β.factorial : ℕ) : ℝ) /
          (((e 0 + β + 1).factorial : ℕ) : ℝ)) *
          ∫ s in dilatedSimplex n scale,
            (∏ j : Fin n, (s j) ^ (e' j)) *
              (scale - ∑ j : Fin n, s j) ^ (e 0 + β + 1) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_dilatedSimplex n scale)
        (fun s _ => ?_)
      have hinner : (∫ u in (0 : ℝ)..(scale - ∑ j : Fin n, s j),
          G ((0 : Fin (n + 1)).insertNth u s)) =
          (∏ j : Fin n, (s j) ^ (e' j)) *
            ∫ u in (0 : ℝ)..(scale - ∑ j : Fin n, s j),
              u ^ (e 0) * ((scale - ∑ j : Fin n, s j) - u) ^ β := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun u _ => ?_)
        dsimp only [G, e']
        have hp : ∏ j : Fin (n + 1), ((0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) u s j) ^ (e j) =
            u ^ (e 0) * ∏ j : Fin n, (s j) ^ (e ((0 : Fin (n + 1)).succAbove j)) := by
          rw [Fin.prod_univ_succAbove _ (0 : Fin (n + 1))]
          have h0 : ((0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) u s 0) ^ (e 0) = u ^ (e 0) :=
            congrArg (· ^ (e 0))
              (Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin (n + 1)) u s)
          have h1 : ∏ j : Fin n,
              ((0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) u s
                ((0 : Fin (n + 1)).succAbove j)) ^ (e ((0 : Fin (n + 1)).succAbove j)) =
              ∏ j : Fin n, (s j) ^ (e ((0 : Fin (n + 1)).succAbove j)) :=
            Finset.prod_congr rfl (fun j _ =>
              congrArg (· ^ (e ((0 : Fin (n + 1)).succAbove j)))
                (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin (n + 1)) u s j))
          rw [h0, h1]
        have hs : ∑ j : Fin (n + 1), (0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) u s j =
            u + ∑ j : Fin n, s j := coordSum_insertNth_zero u s
        rw [hp, hs]
        ring
      rw [hinner, intervalIntegral_pow_mul_sub_pow (e 0) β (scale - ∑ j : Fin n, s j)]
      ring
    rw [hslice, ih e' (e 0 + β + 1)]
    have hsum_e : ∑ j : Fin (n + 1), e j = e 0 + ∑ j : Fin n, e' j := by
      simpa [e'] using Fin.sum_univ_succAbove e (0 : Fin (n + 1))
    have hprod_e : ∏ j : Fin (n + 1), (e j).factorial =
        (e 0).factorial * ∏ j : Fin n, (e' j).factorial := by
      simpa [e'] using Fin.prod_univ_succAbove (fun j => (e j).factorial) (0 : Fin (n + 1))
    have hexp : n + (e 0 + β + 1) + ∑ j : Fin n, e' j =
        n + 1 + β + ∑ j : Fin (n + 1), e j := by
      rw [hsum_e]; omega
    rw [hexp, hprod_e]
    have hf1 : (((e 0 + β + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (((n + 1 + β + ∑ j : Fin (n + 1), e j).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hf1, hf2]

/-- Pure monomial integral on `scale • R_n` (`β = 0` specialization). -/
theorem setIntegral_dilatedSimplex_monomial (n : ℕ) (e : Fin n → ℕ)
    {scale : ℝ} (hscale : 0 ≤ scale) :
    (∫ t in dilatedSimplex n scale, ∏ j : Fin n, (t j) ^ (e j)) =
      (((∏ j : Fin n, (e j).factorial : ℕ) : ℝ) /
        (((n + ∑ j : Fin n, e j).factorial : ℕ) : ℝ)) *
        scale ^ (n + ∑ j : Fin n, e j) := by
  have h := setIntegral_dilatedSimplex_monomial_mul_collar n e 0 hscale
  simpa only [pow_zero, mul_one, Nat.factorial_zero, add_zero] using h

/-- Pure monomial integral on the standard simplex `R_n = dilatedSimplex n 1`. -/
theorem setIntegral_standardSimplex_monomial (n : ℕ) (e : Fin n → ℕ) :
    (∫ t in dilatedSimplex n 1, ∏ j : Fin n, (t j) ^ (e j)) =
      (((∏ j : Fin n, (e j).factorial : ℕ) : ℝ) /
        (((n + ∑ j : Fin n, e j).factorial : ℕ) : ℝ)) := by
  have h := setIntegral_dilatedSimplex_monomial n e (scale := 1) zero_le_one
  simpa only [one_pow, mul_one] using h

/-! ## Section 2: Symmetric `P_2` Moment Recurrence and Kronecker-Packed Modular Engine -/

/-- Exact natural-number numerator for `∫_{R_n} (∑_j t_j^2)^m (1 - ∑_j t_j)^β dt`. -/
def p2MomentNat : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | m + 1, n + 1 =>
      ∑ r ∈ Finset.range (m + 2),
        (m + 1).choose r * (2 * r).factorial * p2MomentNat (m + 1 - r) n

lemma p2MomentNat_succ_succ (m n : ℕ) :
    p2MomentNat (m + 1) (n + 1) =
      ∑ r ∈ Finset.range (m + 2),
        (m + 1).choose r * (2 * r).factorial * p2MomentNat (m + 1 - r) n := rfl

/-- **All-`m` `P_2` Power-Sum Moment Formula on `scale • R_n`**:
For all `m, n, β : ℕ` and `0 ≤ scale`,
$$\int_{\mathrm{scale} \cdot R_n} \left(\sum_{j=0}^{n-1} t_j^2\right)^m
  \left(\mathrm{scale} - \sum_{j=0}^{n-1} t_j\right)^\beta dt
  = \frac{\mathrm{p2MomentNat}(m, n) \cdot \beta!}{(n + \beta + 2m)!}
    \, \mathrm{scale}^{\,n + \beta + 2m}.$$ -/
theorem setIntegral_dilatedSimplex_p2_pow_mul_collar (m n β : ℕ)
    {scale : ℝ} (hscale : 0 ≤ scale) :
    (∫ t in dilatedSimplex n scale,
      (coordSqSum t) ^ m * (scale - coordSum t) ^ β) =
      (((p2MomentNat m n * β.factorial : ℕ) : ℝ) /
        (((n + β + 2 * m).factorial : ℕ) : ℝ)) *
        scale ^ (n + β + 2 * m) := by
  induction n generalizing m β with
  | zero =>
    rw [setIntegral_dilatedSimplex_zero hscale]
    cases m with
    | zero =>
      simp only [coordSqSum, coordSum, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, sub_zero,
        one_mul, p2MomentNat, zero_add, mul_zero, add_zero]
      have hfac : ((β.factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero β)
      rw [div_self hfac, one_mul]
    | succ m =>
      simp [coordSqSum, p2MomentNat, zero_pow (Nat.succ_ne_zero m)]
  | succ n ih =>
    cases m with
    | zero =>
      have h0 := setIntegral_dilatedSimplex_monomial_mul_collar (n + 1) (fun _ => 0) β hscale
      have hcongr : (∫ t in dilatedSimplex (n + 1) scale,
          (coordSqSum t) ^ 0 * (scale - coordSum t) ^ β) =
          ∫ t in dilatedSimplex (n + 1) scale,
            (∏ j : Fin (n + 1), (t j) ^ 0) * (scale - ∑ j : Fin (n + 1), t j) ^ β := by
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_dilatedSimplex (n + 1) scale)
          (fun t _ => ?_)
        simp [coordSum]
      rw [hcongr, h0]
      simp [p2MomentNat]
    | succ m =>
      let G : (Fin (n + 1) → ℝ) → ℝ :=
        fun t => (coordSqSum t) ^ (m + 1) * (scale - coordSum t) ^ β
      have hcont_sq : ∀ k : ℕ, Continuous (fun t : Fin k → ℝ => coordSqSum t) :=
        fun k => continuous_finsetSum Finset.univ (fun j _ => (continuous_apply j).pow 2)
      have hcont_sum : ∀ k : ℕ, Continuous (fun t : Fin k → ℝ => coordSum t) :=
        fun k => continuous_finsetSum Finset.univ (fun j _ => continuous_apply j)
      have hcontG : Continuous G :=
        ((hcont_sq (n + 1)).pow (m + 1)).mul ((continuous_const.sub (hcont_sum (n + 1))).pow β)
      have hK_succ := isCompact_dilatedSimplex (n + 1) hscale
      have hK_n := isCompact_dilatedSimplex n hscale
      change (∫ t in dilatedSimplex (n + 1) scale, G t) = _
      rw [setIntegral_dilatedSimplex_eq_iterated scale (0 : Fin (n + 1)) G
        (hcontG.continuousOn.integrableOn_compact hK_succ)]
      have hinner_eval : ∀ s : Fin n → ℝ,
          (∫ u in (0 : ℝ)..(scale - ∑ j : Fin n, s j), G ((0 : Fin (n + 1)).insertNth u s)) =
          ∑ r ∈ Finset.range (m + 2),
            ((((m + 1).choose r : ℝ) *
              ((((2 * r).factorial * β.factorial : ℕ) : ℝ) /
                (((2 * r + β + 1).factorial : ℕ) : ℝ))) *
              ((coordSqSum s) ^ (m + 1 - r) * (scale - coordSum s) ^ (2 * r + β + 1))) := by
        intro s
        have hsum_eq : scale - ∑ j : Fin n, s j = scale - coordSum s := rfl
        rw [hsum_eq]
        have hexpand : ∀ u : ℝ,
            G ((0 : Fin (n + 1)).insertNth u s) =
            ∑ r ∈ Finset.range (m + 2),
              (((m + 1).choose r : ℝ) * (coordSqSum s) ^ (m + 1 - r)) *
                (u ^ (2 * r) * ((scale - coordSum s) - u) ^ β) := by
          intro u
          dsimp only [G]
          rw [coordSqSum_insertNth_zero u s, coordSum_insertNth_zero u s]
          have hsub : scale - (u + coordSum s) = (scale - coordSum s) - u := by ring
          rw [hsub, add_pow (u ^ 2) (coordSqSum s) (m + 1), Finset.sum_mul]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [← pow_mul]
          ring
        simp_rw [hexpand]
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral_pow_mul_sub_pow (2 * r) β (scale - coordSum s)]
          ring
        · intro r _
          exact (continuous_const.mul
            ((continuous_pow (2 * r)).mul
              ((continuous_const.sub continuous_id').pow β))).intervalIntegrable 0
            (scale - coordSum s)
      simp_rw [hinner_eval]
      rw [integral_finsetSum (Finset.range (m + 2))]
      · have hterm : ∀ r ∈ Finset.range (m + 2),
            (∫ s in dilatedSimplex n scale,
              ((((m + 1).choose r : ℝ) *
                ((((2 * r).factorial * β.factorial : ℕ) : ℝ) /
                  (((2 * r + β + 1).factorial : ℕ) : ℝ))) *
                ((coordSqSum s) ^ (m + 1 - r) * (scale - coordSum s) ^ (2 * r + β + 1)))) =
            ((((m + 1).choose r * (2 * r).factorial * p2MomentNat (m + 1 - r) n *
                β.factorial : ℕ) : ℝ) /
              (((n + 1 + β + 2 * (m + 1)).factorial : ℕ) : ℝ)) *
              scale ^ (n + 1 + β + 2 * (m + 1)) := by
          intro r hr
          have hr_le : r ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [MeasureTheory.integral_const_mul, ih (m + 1 - r) (2 * r + β + 1)]
          have hexp : n + (2 * r + β + 1) + 2 * (m + 1 - r) = n + 1 + β + 2 * (m + 1) := by
            omega
          rw [hexp]
          have hf1 : (((2 * r + β + 1).factorial : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf2 : (((n + 1 + β + 2 * (m + 1)).factorial : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          push_cast
          field_simp [hf1, hf2]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div]
        congr 1
        congr 1
        rw [p2MomentNat_succ_succ, Finset.sum_mul]
        push_cast
        rfl
      · intro r _
        exact (continuous_const.mul
          (((hcont_sq n).pow (m + 1 - r)).mul
            ((continuous_const.sub (hcont_sum n)).pow
              (2 * r + β + 1)))).continuousOn.integrableOn_compact hK_n

/-! ### Carry-free Kronecker base-`Base` modular evaluation of `p2MomentNat` -/

/-- `m!`-scaled moment `p2MomentNat m n / m!` satisfying the pure Cauchy convolution recurrence. -/
def p2ScaledNat : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | m + 1, n + 1 =>
      ∑ r ∈ Finset.range (m + 2), factQuot r r * p2ScaledNat (m + 1 - r) n

lemma p2ScaledNat_step (m n : ℕ) :
    p2ScaledNat m (n + 1) =
      ∑ r ∈ Finset.range (m + 1), factQuot r r * p2ScaledNat (m - r) n := by
  cases m with
  | zero => simp [p2ScaledNat, factQuot]
  | succ m => rfl

lemma factorial_mul_p2ScaledNat (m n : ℕ) :
    m.factorial * p2ScaledNat m n = p2MomentNat m n := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [p2ScaledNat, p2MomentNat]
    | succ m => simp [p2ScaledNat, p2MomentNat]
  | succ n ih =>
    cases m with
    | zero => simp [p2ScaledNat, p2MomentNat]
    | succ m =>
      rw [p2ScaledNat_step, p2MomentNat_succ_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hr_le : r ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hchoose : (m + 1).choose r * r.factorial * (m + 1 - r).factorial = (m + 1).factorial :=
        Nat.choose_mul_factorial_mul_factorial hr_le
      have hfq : r.factorial * factQuot r r = (2 * r).factorial := by
        rw [factorial_mul_factQuot, two_mul]
      have hprev : (m + 1 - r).factorial * p2ScaledNat (m + 1 - r) n =
          p2MomentNat (m + 1 - r) n := ih (m + 1 - r)
      calc (m + 1).factorial * (factQuot r r * p2ScaledNat (m + 1 - r) n)
          = ((m + 1).choose r * r.factorial * (m + 1 - r).factorial) *
              (factQuot r r * p2ScaledNat (m + 1 - r) n) := by rw [hchoose]
        _ = (m + 1).choose r * (r.factorial * factQuot r r) *
              ((m + 1 - r).factorial * p2ScaledNat (m + 1 - r) n) := by ring
        _ = (m + 1).choose r * (2 * r).factorial * p2MomentNat (m + 1 - r) n := by
            rw [hfq, hprev]

private lemma factQuot_le_pow {M r : ℕ} (hr : r ≤ M) :
    ∀ {k : ℕ}, k ≤ r → factQuot r k ≤ (2 * M) ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [factQuot]
  | succ k ih =>
    intro hk
    rw [factQuot, pow_succ']
    exact Nat.mul_le_mul (by omega) (ih (by omega))

lemma p2ScaledNat_le_pow (M n : ℕ) :
    ∀ {m : ℕ}, m ≤ M → p2ScaledNat m n ≤ (2 * M * (n + 1)) ^ m := by
  induction n with
  | zero =>
    intro m hm
    cases m with
    | zero => simp [p2ScaledNat]
    | succ m => simp [p2ScaledNat]
  | succ n ih =>
    intro m hm
    rw [p2ScaledNat_step]
    calc ∑ r ∈ Finset.range (m + 1), factQuot r r * p2ScaledNat (m - r) n
        ≤ ∑ r ∈ Finset.range (m + 1), (2 * M) ^ r * (2 * M * (n + 1)) ^ (m - r) := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          exact Nat.mul_le_mul (factQuot_le_pow (le_trans hr_le hm) le_rfl)
            (ih (by omega))
      _ = (2 * M) ^ m * ∑ r ∈ Finset.range (m + 1), (n + 1) ^ (m - r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r hr => ?_)
          have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [mul_pow (2 * M) (n + 1) (m - r), ← mul_assoc, ← pow_add,
            Nat.add_sub_cancel' hr_le]
      _ ≤ (2 * M) ^ m * ((1 + (n + 1)) ^ m) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [add_pow 1 (n + 1) m]
          refine Finset.sum_le_sum (fun r hr => ?_)
          have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hc_pos : 1 ≤ m.choose r := Nat.choose_pos hr_le
          simp only [one_pow, one_mul]
          exact Nat.le_mul_of_pos_right _ hc_pos
      _ = (2 * M * (n + 1 + 1)) ^ m := by
          rw [← mul_pow, Nat.add_comm 1 (n + 1)]

/-- Pure structural summation `∑_{r=0}^{k-1} f r`. -/
def sumRangeNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumRangeNat f k + f k

lemma sumRangeNat_eq_sum (f : ℕ → ℕ) (k : ℕ) :
    sumRangeNat f k = ∑ r ∈ Finset.range k, f r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumRangeNat, ih, Finset.sum_range_succ]

/-- Kronecker-packed generating polynomial `∑_{r=0}^M factQuot r r * Base^r`. -/
def genPack (Base M : ℕ) : ℕ :=
  sumRangeNat (fun r => factQuot r r * Base ^ r) (M + 1)

/-- Reference Kronecker-packed moment polynomial `∑_{m=0}^M p2ScaledNat m n * Base^m`. -/
def polyPack (Base M n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (M + 1), p2ScaledNat m n * Base ^ m

private lemma sum_mul_pow_lt (Base : ℕ) (f : ℕ → ℕ) :
    ∀ (k : ℕ), (∀ j < k, f j < Base) →
      (∑ j ∈ Finset.range k, f j * Base ^ j) < Base ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hlt
    rw [Finset.sum_range_succ]
    have hprev : (∑ j ∈ Finset.range k, f j * Base ^ j) < Base ^ k :=
      ih (fun j hj => hlt j (by omega))
    have hfk : f k + 1 ≤ Base := hlt k (by omega)
    calc (∑ j ∈ Finset.range k, f j * Base ^ j) + f k * Base ^ k
        < Base ^ k + f k * Base ^ k := Nat.add_lt_add_right hprev _
      _ = (f k + 1) * Base ^ k := by ring
      _ ≤ Base * Base ^ k := Nat.mul_le_mul_right _ hfk
      _ = Base ^ (k + 1) := by rw [pow_succ']

private lemma extract_base_digit {Base M m : ℕ} (f : ℕ → ℕ)
    (hm : m ≤ M) (hlt : ∀ j ≤ M, f j < Base) :
    ((∑ j ∈ Finset.range (M + 1), f j * Base ^ j) / Base ^ m) % Base = f m := by
  have hBase_pos : 0 < Base := lt_of_le_of_lt (Nat.zero_le _) (hlt 0 (Nat.zero_le _))
  have hpow_pos : 0 < Base ^ m := Nat.pow_pos hBase_pos
  have hsplit : (∑ j ∈ Finset.range (M + 1), f j * Base ^ j) =
      (∑ j ∈ Finset.range m, f j * Base ^ j) +
        Base ^ m * (f m + Base * ∑ k ∈ Finset.range (M - m), f (m + 1 + k) * Base ^ k) := by
    have hM1 : M + 1 = (m + 1) + (M - m) := by omega
    rw [hM1, Finset.sum_range_add, Finset.sum_range_succ]
    have htail : (∑ x ∈ Finset.range (M - m), f (m + 1 + x) * Base ^ (m + 1 + x)) =
        Base ^ m * (Base * ∑ x ∈ Finset.range (M - m), f (m + 1 + x) * Base ^ x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hexp : m + 1 + x = m + (1 + x) := by omega
      rw [hexp, pow_add, pow_add, pow_one]
      ring
    rw [htail]
    ring
  rw [hsplit, Nat.add_mul_div_left _ _ hpow_pos]
  have hlow_lt : (∑ j ∈ Finset.range m, f j * Base ^ j) < Base ^ m :=
    sum_mul_pow_lt Base f m (fun j hj => hlt j (by omega))
  rw [Nat.div_eq_of_lt hlow_lt, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hlt m hm)]

private lemma polyPack_mul_genPack_mod (Base M n : ℕ) :
    (polyPack Base M n * genPack Base M) % (Base ^ (M + 1)) =
      polyPack Base M (n + 1) % (Base ^ (M + 1)) := by
  let S : Finset (ℕ × ℕ) := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
  let term : ℕ × ℕ → ℕ := fun p =>
    (p2ScaledNat p.1 n * Base ^ p.1) * (factQuot p.2 p.2 * Base ^ p.2)
  have hprod : polyPack Base M n * genPack Base M = ∑ p ∈ S, term p := by
    unfold polyPack genPack
    rw [sumRangeNat_eq_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hprod, ← Finset.sum_filter_add_sum_filter_not S (fun p => p.1 + p.2 ≤ M)]
  have hlow : (∑ p ∈ S.filter (fun p => p.1 + p.2 ≤ M), term p) =
      polyPack Base M (n + 1) := by
    unfold polyPack
    simp_rw [p2ScaledNat_step, Finset.sum_mul]
    let T : Finset (Σ m : ℕ, ℕ) := (Finset.range (M + 1)).sigma (fun m => Finset.range (m + 1))
    have hT : (∑ m ∈ Finset.range (M + 1),
        ∑ r ∈ Finset.range (m + 1), factQuot r r * p2ScaledNat (m - r) n * Base ^ m) =
        ∑ q ∈ T, factQuot q.2 q.2 * p2ScaledNat (q.1 - q.2) n * Base ^ q.1 := by
      dsimp [T]
      exact (Finset.sum_sigma (Finset.range (M + 1)) (fun m => Finset.range (m + 1))
        (fun q => factQuot q.2 q.2 * p2ScaledNat (q.1 - q.2) n * Base ^ q.1)).symm
    rw [hT]
    refine Finset.sum_bij (fun p _ => (⟨p.1 + p.2, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range] at hp
      simp only [T, Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro p₁ _ p₂ _ heq
      simp only [Sigma.mk.inj_iff] at heq
      rcases p₁ with ⟨i₁, r₁⟩
      rcases p₂ with ⟨i₂, r₂⟩
      dsimp at heq
      have hr : r₁ = r₂ := eq_of_heq heq.2
      have hi : i₁ = i₂ := by omega
      exact Prod.ext hi hr
    · intro q hq
      rcases q with ⟨m, r⟩
      simp only [T, Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨(m - r, r), ?_, ?_⟩
      · simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · ext
        · dsimp; omega
        · exact HEq.rfl
    · intro p _
      rcases p with ⟨i, r⟩
      dsimp [term]
      rw [Nat.add_sub_cancel]
      calc (p2ScaledNat i n * Base ^ i) * (factQuot r r * Base ^ r)
          = factQuot r r * p2ScaledNat i n * (Base ^ i * Base ^ r) := by ring
        _ = factQuot r r * p2ScaledNat i n * Base ^ (i + r) := by rw [← pow_add]
  have hhigh : ∃ K : ℕ,
      (∑ p ∈ S.filter (fun p => ¬ (p.1 + p.2 ≤ M)), term p) = Base ^ (M + 1) * K := by
    refine ⟨∑ p ∈ S.filter (fun p => ¬ (p.1 + p.2 ≤ M)),
      p2ScaledNat p.1 n * factQuot p.2 p.2 * Base ^ (p.1 + p.2 - (M + 1)), ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    simp only [Finset.mem_filter] at hp
    have hge : M + 1 ≤ p.1 + p.2 := by omega
    dsimp [term]
    have hpow : Base ^ p.1 * Base ^ p.2 =
        Base ^ (M + 1) * Base ^ (p.1 + p.2 - (M + 1)) := by
      rw [← pow_add, ← pow_add, Nat.add_sub_of_le hge]
    calc (p2ScaledNat p.1 n * Base ^ p.1) * (factQuot p.2 p.2 * Base ^ p.2)
        = (p2ScaledNat p.1 n * factQuot p.2 p.2) * (Base ^ p.1 * Base ^ p.2) := by ring
      _ = (p2ScaledNat p.1 n * factQuot p.2 p.2) *
            (Base ^ (M + 1) * Base ^ (p.1 + p.2 - (M + 1))) := by rw [hpow]
      _ = Base ^ (M + 1) *
            (p2ScaledNat p.1 n * factQuot p.2 p.2 * Base ^ (p.1 + p.2 - (M + 1))) := by ring
  rcases hhigh with ⟨K, hK⟩
  rw [hlow, hK, Nat.add_mul_mod_self_left]

/-- Binary modular exponentiation `(g ^ n) % Mod` of AST depth `≤ 2 * fuel` (`= 20 << 512`). -/
def powModFuel (g Mod : ℕ) : ℕ → ℕ → ℕ
  | 0, n => (g ^ n) % Mod
  | fuel + 1, n =>
      if n == 0 then 1 % Mod
      else
        let half := powModFuel g Mod fuel (n / 2)
        let sq := (half * half) % Mod
        if n % 2 == 1 then (sq * g) % Mod else sq

/-- Fast single-integer Kronecker-packed evaluation of `[p2ScaledNat m n]_{m=0}^M`. -/
def packedP2 (Base M n : ℕ) : ℕ :=
  powModFuel (genPack Base M) (Base ^ (M + 1)) 10 n

private lemma powModFuel_eq (g Mod : ℕ) :
    ∀ (fuel n : ℕ), powModFuel g Mod fuel n = (g ^ n) % Mod := by
  intro fuel
  induction fuel with
  | zero => intro n; rfl
  | succ fuel ih =>
    intro n
    unfold powModFuel
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hb0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      have hsq : (powModFuel g Mod fuel (n / 2) * powModFuel g Mod fuel (n / 2)) % Mod =
          (g ^ (2 * (n / 2))) % Mod := by
        rw [ih (n / 2), ← Nat.mul_mod, ← pow_add, ← two_mul]
      by_cases hodd : n % 2 = 1
      · have hbo : (n % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hbo, ↓reduceIte, hsq, Nat.mod_mul_mod, ← pow_succ]
        have hn_eq : 2 * (n / 2) + 1 = n := by omega
        rw [hn_eq]
      · have hbe : (n % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbe, Bool.false_eq_true, ↓reduceIte, hsq]
        have hn_eq : 2 * (n / 2) = n := by omega
        rw [hn_eq]

private lemma genPack_pow_mod_eq_polyPack_mod (Base M : ℕ) :
    ∀ n : ℕ, (genPack Base M ^ n) % (Base ^ (M + 1)) =
      polyPack Base M n % (Base ^ (M + 1)) := by
  intro n
  induction n with
  | zero =>
    have hp0 : polyPack Base M 0 = 1 := by
      unfold polyPack
      rw [Finset.sum_eq_single 0]
      · simp [p2ScaledNat]
      · intro b _ hb0
        cases b with
        | zero => exact absurd rfl hb0
        | succ b => simp [p2ScaledNat]
      · simp
    rw [hp0, pow_zero]
  | succ n ih =>
    rw [pow_succ, ← Nat.mod_mul_mod, ih, Nat.mod_mul_mod, polyPack_mul_genPack_mod]

theorem packedP2_extract_eq_p2ScaledNat (M n : ℕ) :
    let Base := (2 * M * (n + 1)) ^ M + 1
    ∀ {m : ℕ}, m ≤ M →
      ((packedP2 Base M n) / Base ^ m) % Base = p2ScaledNat m n := by
  intro Base m hm
  have hlt : ∀ j ≤ M, p2ScaledNat j n < Base := by
    intro j hj
    have h1 : p2ScaledNat j n ≤ (2 * M * (n + 1)) ^ j := p2ScaledNat_le_pow M n hj
    have h2 : (2 * M * (n + 1)) ^ j ≤ (2 * M * (n + 1)) ^ M := by
      by_cases h0 : 2 * M * (n + 1) = 0
      · have hM0 : M = 0 := by
          rcases mul_eq_zero.mp h0 with h2M | hn1
          · omega
          · omega
        subst hM0
        have hj0 : j = 0 := by omega
        subst hj0; simp
      · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) hj
    exact lt_of_le_of_lt (le_trans h1 h2) (Nat.lt_succ_self _)
  have hpack_lt : polyPack Base M n < Base ^ (M + 1) :=
    sum_mul_pow_lt Base (fun j => p2ScaledNat j n) (M + 1) (fun j hj => hlt j (by omega))
  have hpacked_eq : packedP2 Base M n = polyPack Base M n := by
    unfold packedP2
    rw [powModFuel_eq, genPack_pow_mod_eq_polyPack_mod, Nat.mod_eq_of_lt hpack_lt]
  rw [hpacked_eq]
  exact extract_base_digit (fun j => p2ScaledNat j n) hm hlt

/-! ## Section 3: Exact Integer `(1 - P_1)^a P_2^b` Polynomial Algebra and Fiber Integrator -/

/-- Sparse integer polynomial `∑_{(a, b, c)} c * (1 - P_1(t))^a * P_2(t)^b`. -/
abbrev P2Poly := List (ℕ × ℕ × ℤ)

/-- Evaluation of a single `(a, b, c)` basis term at `t : Fin n → ℝ`. -/
def evalP2Term {n : ℕ} (term : ℕ × ℕ × ℤ) (t : Fin n → ℝ) : ℝ :=
  (term.2.2 : ℝ) * (1 - coordSum t) ^ term.1 * (coordSqSum t) ^ term.2.1

/-- Evaluation of `P : P2Poly` on `Fin n → ℝ`. -/
def evalP2Poly {n : ℕ} : P2Poly → (Fin n → ℝ) → ℝ
  | [], _ => 0
  | term :: rest, t => evalP2Term term t + evalP2Poly rest t

/-- Weighted degree check `a + 2 * b ≤ D` for all terms `(a, b, c)` in `P`. -/
def validP2Deg (D : ℕ) : P2Poly → Bool
  | [] => true
  | (a, b, _) :: rest => decide (a + 2 * b ≤ D) && validP2Deg D rest

theorem isCoordSymmetric_evalP2Poly {n : ℕ} (P : P2Poly) :
    IsCoordSymmetric (evalP2Poly (n := n) P) := by
  intro σ x
  have h1 : coordSum (x ∘ σ) = coordSum x := Equiv.sum_comp σ x
  have h2 : coordSqSum (x ∘ σ) = coordSqSum x :=
    Equiv.sum_comp σ (fun j => (x j) ^ 2)
  induction P with
  | nil => rfl
  | cons term rest ih =>
    simp only [evalP2Poly, evalP2Term, h1, h2, ih]

theorem continuous_evalP2Poly {n : ℕ} (P : P2Poly) :
    Continuous (evalP2Poly (n := n) P) := by
  have h1 : Continuous (fun t : Fin n → ℝ => 1 - coordSum t) :=
    continuous_const.sub (continuous_finsetSum Finset.univ (fun j _ => continuous_apply j))
  have h2 : Continuous (fun t : Fin n → ℝ => coordSqSum t) :=
    continuous_finsetSum Finset.univ (fun j _ => (continuous_apply j).pow 2)
  induction P with
  | nil => exact continuous_const
  | cons term rest ih =>
    simp only [evalP2Poly, evalP2Term]
    exact ((continuous_const.mul (h1.pow term.1)).mul (h2.pow term.2.1)).add ih

/-- Extract `[p2MomentNat B n]_{B=0}^M` from `packed` into a flat list of length `M + 1`. -/
def extractMomentsAux (Base packed : ℕ) (B : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
      (factNat B * ((packed / (Base ^ B)) % Base)) ::
        extractMomentsAux Base packed (B + 1) k

/-- Total 0-default lookup into `List ℕ`. -/
def listGetNat : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetNat xs k

private lemma listGetNat_extractMomentsAux (Base packed i k j : ℕ) (hj : j < k) :
    listGetNat (extractMomentsAux Base packed i k) j =
      factNat (i + j) * ((packed / (Base ^ (i + j))) % Base) := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [extractMomentsAux, listGetNat]
    | succ j =>
      simp only [extractMomentsAux, listGetNat]
      rw [ih (i + 1) j (by omega)]
      have hij : i + 1 + j = i + (j + 1) := by omega
      rw [hij]

/-- Pairwise adjacent addition halving list length per pass (`Int.add` tree height `+1`). -/
def pairAddInt : List ℤ → List ℤ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + y) :: pairAddInt rest

lemma pairAddInt_sum : ∀ (xs : List ℤ), (pairAddInt xs).sum = xs.sum
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      simp only [pairAddInt, List.sum_cons, pairAddInt_sum rest, add_assoc]

/-- Balanced binary-tree integer list summation (`Int.add` depth `≤ fuel`, `= xs.sum` for all `fuel`). -/
def treeSumInt : ℕ → List ℤ → ℤ
  | 0, xs => xs.sum
  | _ + 1, [] => 0
  | _ + 1, [x] => x
  | fuel + 1, xs => treeSumInt fuel (pairAddInt xs)

lemma treeSumInt_eq_sum (fuel : ℕ) : ∀ (xs : List ℤ), treeSumInt fuel xs = xs.sum := by
  induction fuel with
  | zero => intro xs; rfl
  | succ fuel ih =>
    intro xs
    cases xs with
    | nil => rfl
    | cons x rest =>
      cases rest with
      | nil => simp [treeSumInt]
      | cons y tail =>
        change treeSumInt fuel (pairAddInt (x :: y :: tail)) = (x :: y :: tail).sum
        rw [ih, pairAddInt_sum]

/-- Precompute `[factQuot (n + k) (D2 - k)]_{k=0}^{D2}` once per energy evaluation. -/
def buildFactQuotAux (n D2 : ℕ) (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | rem + 1 => factQuot (n + k) (D2 - k) :: buildFactQuotAux n D2 (k + 1) rem

private lemma listGetNat_buildFactQuotAux (n D2 i rem j : ℕ) (hj : j < rem) :
    listGetNat (buildFactQuotAux n D2 i rem) j = factQuot (n + (i + j)) (D2 - (i + j)) := by
  induction rem generalizing i j with
  | zero => omega
  | succ rem ih =>
    cases j with
    | zero => simp [buildFactQuotAux, listGetNat]
    | succ j =>
      simp only [buildFactQuotAux, listGetNat]
      rw [ih (i + 1) j (by omega)]
      have hij : i + 1 + j = i + (j + 1) := by omega
      rw [hij]

/-- Precompute `[factNat k]_{k=0}^{D2}` once per energy evaluation. -/
def buildFactAux (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | rem + 1 => factNat k :: buildFactAux (k + 1) rem

private lemma listGetNat_buildFactAux (i rem j : ℕ) (hj : j < rem) :
    listGetNat (buildFactAux i rem) j = factNat (i + j) := by
  induction rem generalizing i j with
  | zero => omega
  | succ rem ih =>
    cases j with
    | zero => simp [buildFactAux, listGetNat]
    | succ j =>
      simp only [buildFactAux, listGetNat]
      rw [ih (i + 1) j (by omega)]
      have hij : i + 1 + j = i + (j + 1) := by omega
      rw [hij]

/-- Map `Q` to integer term contributions for fixed `(a₁, b₁)` (depth `≤ Q.length ≤ 112`). -/
def energyInnerTerms (moments facts fquots : List ℕ) (a₁ b₁ : ℕ) : P2Poly → List ℤ
  | [] => []
  | (a₂, b₂, c₂) :: rest =>
      let A := a₁ + a₂
      let B := b₁ + b₂
      let mult : ℕ :=
        listGetNat moments B * listGetNat facts A * listGetNat fquots (A + 2 * B)
      (c₂ * (mult : ℤ)) :: energyInnerTerms moments facts fquots a₁ b₁ rest

/-- Map `R` to outer row contributions (depth `≤ R.length ≤ 112`). -/
def energyOuterTerms (moments facts fquots : List ℕ) (Q : P2Poly) : P2Poly → List ℤ
  | [] => []
  | (a₁, b₁, c₁) :: rest =>
      (c₁ * treeSumInt 8 (energyInnerTerms moments facts fquots a₁ b₁ Q)) ::
        energyOuterTerms moments facts fquots Q rest

/-- Balanced-tree `(n + 2 D)!`-scaled `L^2` energy `((n + 2 D)!) * I_n(evalP2Poly P)`. -/
def evalEnergyInt (n D : ℕ) (P : P2Poly) : ℤ :=
  let Base := (2 * D * (n + 1)) ^ D + 1
  let packed := packedP2 Base D n
  let moments := extractMomentsAux Base packed 0 (D + 1)
  let facts := buildFactAux 0 (2 * D + 1)
  let fquots := buildFactQuotAux n (2 * D) 0 (2 * D + 1)
  treeSumInt 8 (energyOuterTerms moments facts fquots P P)

private lemma energyInnerTerms_sum_eq (n D : ℕ) (a₁ b₁ : ℕ) (c₁ : ℤ)
    (ha₁ : a₁ + 2 * b₁ ≤ D) :
    let Base := (2 * D * (n + 1)) ^ D + 1
    let packed := packedP2 Base D n
    let moments := extractMomentsAux Base packed 0 (D + 1)
    let facts := buildFactAux 0 (2 * D + 1)
    let fquots := buildFactQuotAux n (2 * D) 0 (2 * D + 1)
    ∀ (Q : P2Poly),
      validP2Deg D Q = true →
      ((c₁ * (energyInnerTerms moments facts fquots a₁ b₁ Q).sum : ℤ) : ℝ) =
        (((n + 2 * D).factorial : ℕ) : ℝ) *
          ∫ t in dilatedSimplex n 1, evalP2Term (a₁, b₁, c₁) t * evalP2Poly Q t := by
  intro Base packed moments facts fquots Q
  have hK := isCompact_dilatedSimplex n zero_le_one
  have hcont_t1 : Continuous (fun t : Fin n → ℝ => evalP2Term (a₁, b₁, c₁) t) :=
    ((continuous_const.mul
      ((continuous_const.sub
        (continuous_finsetSum Finset.univ (fun j _ => continuous_apply j))).pow a₁)).mul
      ((continuous_finsetSum Finset.univ (fun j _ => (continuous_apply j).pow 2)).pow b₁))
  induction Q with
  | nil =>
    intro _
    simp [energyInnerTerms, evalP2Poly]
  | cons head rest ih =>
    intro hQ
    rcases head with ⟨a₂, b₂, c₂⟩
    simp only [validP2Deg, Bool.and_eq_true, decide_eq_true_eq] at hQ
    rcases hQ with ⟨ha₂, hrest⟩
    have hih := ih hrest
    rw [energyInnerTerms, List.sum_cons, mul_add c₁, Int.cast_add, hih]
    have hcont_t2 : Continuous (fun t : Fin n → ℝ => evalP2Term (a₂, b₂, c₂) t) :=
      ((continuous_const.mul
        ((continuous_const.sub
          (continuous_finsetSum Finset.univ (fun j _ => continuous_apply j))).pow a₂)).mul
        ((continuous_finsetSum Finset.univ (fun j _ => (continuous_apply j).pow 2)).pow b₂))
    have hint1 : IntegrableOn
        (fun t : Fin n → ℝ => evalP2Term (a₁, b₁, c₁) t * evalP2Term (a₂, b₂, c₂) t)
        (dilatedSimplex n 1) volume :=
      (hcont_t1.mul hcont_t2).continuousOn.integrableOn_compact hK
    have hint2 : IntegrableOn
        (fun t : Fin n → ℝ => evalP2Term (a₁, b₁, c₁) t * evalP2Poly rest t)
        (dilatedSimplex n 1) volume :=
      (hcont_t1.mul (continuous_evalP2Poly rest)).continuousOn.integrableOn_compact hK
    have hfn : (fun t : Fin n → ℝ =>
        evalP2Term (a₁, b₁, c₁) t * evalP2Poly ((a₂, b₂, c₂) :: rest) t) =
        fun t : Fin n → ℝ =>
          evalP2Term (a₁, b₁, c₁) t * evalP2Term (a₂, b₂, c₂) t +
            evalP2Term (a₁, b₁, c₁) t * evalP2Poly rest t := by
      ext t; simp [evalP2Poly, mul_add]
    rw [hfn, MeasureTheory.integral_add hint1 hint2,
      mul_add (((n + 2 * D).factorial : ℕ) : ℝ)]
    congr 1
    have hB_le : b₁ + b₂ ≤ D := by omega
    have hA_lt : a₁ + a₂ < 2 * D + 1 := by omega
    have hAB_lt : (a₁ + a₂) + 2 * (b₁ + b₂) < 2 * D + 1 := by omega
    have hmom_nat : listGetNat moments (b₁ + b₂) = p2MomentNat (b₁ + b₂) n := by
      dsimp [moments]
      rw [listGetNat_extractMomentsAux Base packed 0 (D + 1) (b₁ + b₂) (by omega), zero_add,
        factNat_eq_factorial, packedP2_extract_eq_p2ScaledNat D n hB_le,
        factorial_mul_p2ScaledNat]
    have hfact_nat : listGetNat facts (a₁ + a₂) = (a₁ + a₂).factorial := by
      dsimp [facts]
      rw [listGetNat_buildFactAux 0 (2 * D + 1) (a₁ + a₂) hA_lt, zero_add, factNat_eq_factorial]
    have hfquot_nat : listGetNat fquots ((a₁ + a₂) + 2 * (b₁ + b₂)) =
        factQuot (n + ((a₁ + a₂) + 2 * (b₁ + b₂))) (2 * D - ((a₁ + a₂) + 2 * (b₁ + b₂))) := by
      dsimp [fquots]
      rw [listGetNat_buildFactQuotAux n (2 * D) 0 (2 * D + 1) ((a₁ + a₂) + 2 * (b₁ + b₂)) hAB_lt,
        zero_add]
    rw [hmom_nat, hfact_nat, hfquot_nat]
    have hprod_term : (fun t : Fin n → ℝ =>
        evalP2Term (a₁, b₁, c₁) t * evalP2Term (a₂, b₂, c₂) t) =
        fun t : Fin n → ℝ =>
          ((c₁ : ℝ) * (c₂ : ℝ)) *
            ((coordSqSum t) ^ (b₁ + b₂) * (1 - coordSum t) ^ (a₁ + a₂)) := by
      ext t
      dsimp [evalP2Term]
      rw [pow_add, pow_add]
      ring
    rw [hprod_term, MeasureTheory.integral_const_mul,
      setIntegral_dilatedSimplex_p2_pow_mul_collar (b₁ + b₂) n (a₁ + a₂) zero_le_one]
    simp only [one_pow, mul_one]
    have hle_top : n + ((a₁ + a₂) + 2 * (b₁ + b₂)) ≤ n + 2 * D := by omega
    have hsub : (n + 2 * D) - (n + ((a₁ + a₂) + 2 * (b₁ + b₂))) =
        2 * D - ((a₁ + a₂) + 2 * (b₁ + b₂)) := by omega
    have hfq := factQuot_cast_eq_div hle_top
    rw [hsub] at hfq
    have hn_assoc : n + (a₁ + a₂) + 2 * (b₁ + b₂) = n + ((a₁ + a₂) + 2 * (b₁ + b₂)) := by omega
    rw [hn_assoc]
    push_cast
    rw [hfq]
    have hdenom : (((n + ((a₁ + a₂) + 2 * (b₁ + b₂))).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hdenom]

theorem evalEnergyInt_eq_mul_standardSimplexEnergy (n D : ℕ) {P : P2Poly}
    (hP : validP2Deg D P = true) :
    (evalEnergyInt n D P : ℝ) =
      (((n + 2 * D).factorial : ℕ) : ℝ) *
        standardSimplexEnergy n (evalP2Poly P) := by
  let Base := (2 * D * (n + 1)) ^ D + 1
  let packed := packedP2 Base D n
  let moments := extractMomentsAux Base packed 0 (D + 1)
  let facts := buildFactAux 0 (2 * D + 1)
  let fquots := buildFactQuotAux n (2 * D) 0 (2 * D + 1)
  have hK := isCompact_dilatedSimplex n zero_le_one
  have hcontQ := continuous_evalP2Poly (n := n) P
  have houter : ∀ (R : P2Poly),
      validP2Deg D R = true →
      ((energyOuterTerms moments facts fquots P R).sum : ℝ) =
        (((n + 2 * D).factorial : ℕ) : ℝ) *
          ∫ t in dilatedSimplex n 1, evalP2Poly R t * evalP2Poly P t := by
    intro R
    induction R with
    | nil =>
      intro _
      simp [energyOuterTerms, evalP2Poly]
    | cons head rest ih =>
      intro hR
      rcases head with ⟨a₁, b₁, c₁⟩
      simp only [validP2Deg, Bool.and_eq_true, decide_eq_true_eq] at hR
      rcases hR with ⟨ha₁, hrest⟩
      rw [energyOuterTerms, List.sum_cons, treeSumInt_eq_sum, Int.cast_add, ih hrest,
        energyInnerTerms_sum_eq n D a₁ b₁ c₁ ha₁ P hP]
      have hcont_t1 : Continuous (fun t : Fin n → ℝ => evalP2Term (a₁, b₁, c₁) t) :=
        ((continuous_const.mul
          ((continuous_const.sub
            (continuous_finsetSum Finset.univ (fun j _ => continuous_apply j))).pow a₁)).mul
          ((continuous_finsetSum Finset.univ (fun j _ => (continuous_apply j).pow 2)).pow b₁))
      have hint1 : IntegrableOn
          (fun t : Fin n → ℝ => evalP2Term (a₁, b₁, c₁) t * evalP2Poly P t)
          (dilatedSimplex n 1) volume :=
        (hcont_t1.mul hcontQ).continuousOn.integrableOn_compact hK
      have hint2 : IntegrableOn
          (fun t : Fin n → ℝ => evalP2Poly rest t * evalP2Poly P t)
          (dilatedSimplex n 1) volume :=
        ((continuous_evalP2Poly rest).mul hcontQ).continuousOn.integrableOn_compact hK
      have hfn : (fun t : Fin n → ℝ =>
          evalP2Poly ((a₁, b₁, c₁) :: rest) t * evalP2Poly P t) =
          fun t : Fin n → ℝ =>
            evalP2Term (a₁, b₁, c₁) t * evalP2Poly P t +
              evalP2Poly rest t * evalP2Poly P t := by
        ext t; simp [evalP2Poly, add_mul]
      rw [hfn, MeasureTheory.integral_add hint1 hint2, mul_add]
  unfold evalEnergyInt standardSimplexEnergy simplexEnergy
  dsimp only
  rw [treeSumInt_eq_sum, houter P hP]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_dilatedSimplex n 1) (fun t _ => ?_)
  ring

/-! ### Exact `(D + 1)!`-scaled `0`-th marginal fiber operator on `P2Poly` -/

/-- Expand `((D + 1)!) * ∫_0^L c * (L - u)^a (u^2 + P_2(s))^b du` over `0 ≤ r < rem`. -/
def fiberTermLoop (D a b : ℕ) (c : ℤ) : ℕ → P2Poly → P2Poly
  | 0, acc => acc
  | r + 1, acc =>
      let mult : ℕ :=
        factQuot (b - r) r * factQuot r r * factNat a *
          factQuot (a + 2 * r + 1) (D - (a + 2 * r))
      fiberTermLoop D a b c r
        ((a + 2 * r + 1, b - r, c * (mult : ℤ)) :: acc)

/-- Accumulate `((D + 1)!) * marginalFiberIntegral 1 0 (evalP2Poly P)` as a `P2Poly` of
weighted degree `≤ D + 1`. -/
def fiberP2PolyAux (D : ℕ) : P2Poly → P2Poly → P2Poly
  | [], acc => acc
  | (a, b, c) :: rest, acc =>
      fiberP2PolyAux D rest (fiberTermLoop D a b c (b + 1) acc)

/-- Exact `(D + 1)!`-scaled `0`-th marginal fiber polynomial on `R_k` for `P` on `R_{k+1}`. -/
def fiberP2Poly (D : ℕ) (P : P2Poly) : P2Poly :=
  fiberP2PolyAux D P []

lemma validP2Deg_fiberTermLoop {D a b : ℕ} (c : ℤ) (rem : ℕ) {acc : P2Poly}
    (hab : a + 2 * b ≤ D) (hrem : rem ≤ b + 1)
    (hacc : validP2Deg (D + 1) acc = true) :
    validP2Deg (D + 1) (fiberTermLoop D a b c rem acc) = true := by
  induction rem generalizing acc with
  | zero => exact hacc
  | succ r ih =>
    have hr_le : r ≤ b := by omega
    have hdeg : (a + 2 * r + 1) + 2 * (b - r) ≤ D + 1 := by omega
    exact ih (by omega) (by simp [validP2Deg, hdeg, hacc])

theorem validP2Deg_fiberP2Poly {D : ℕ} {P : P2Poly} (hP : validP2Deg D P = true) :
    validP2Deg (D + 1) (fiberP2Poly D P) = true := by
  unfold fiberP2Poly
  have haux : ∀ (Q acc : P2Poly),
      validP2Deg D Q = true → validP2Deg (D + 1) acc = true →
      validP2Deg (D + 1) (fiberP2PolyAux D Q acc) = true := by
    intro Q
    induction Q with
    | nil =>
      intro acc _ hacc
      exact hacc
    | cons head rest ih =>
      intro acc hQ hacc
      rcases head with ⟨a, b, c⟩
      simp only [validP2Deg, Bool.and_eq_true, decide_eq_true_eq] at hQ
      exact ih (fiberTermLoop D a b c (b + 1) acc) hQ.2
        (validP2Deg_fiberTermLoop c (b + 1) hQ.1 le_rfl hacc)
  exact haux P [] hP rfl

lemma evalP2Poly_fiberTermLoop {k D a b : ℕ} (c : ℤ) (rem : ℕ) (acc : P2Poly)
    (hab : a + 2 * b ≤ D) (hrem : rem ≤ b + 1) (s : Fin k → ℝ) :
    evalP2Poly (fiberTermLoop D a b c rem acc) s =
      evalP2Poly acc s +
        (((D + 1).factorial : ℕ) : ℝ) *
          ∑ r ∈ Finset.range rem,
            (c : ℝ) * (b.choose r : ℝ) *
              ((((2 * r).factorial * a.factorial : ℕ) : ℝ) /
                (((a + 2 * r + 1).factorial : ℕ) : ℝ)) *
              (1 - coordSum s) ^ (a + 2 * r + 1) * (coordSqSum s) ^ (b - r) := by
  induction rem generalizing acc with
  | zero => simp [fiberTermLoop]
  | succ r ih =>
    have hr_le : r ≤ b := by omega
    simp only [fiberTermLoop, ih _ (by omega), evalP2Poly, Finset.sum_range_succ]
    rw [mul_add]
    have hcoeff :
        evalP2Term (a + 2 * r + 1, b - r,
          c * ((factQuot (b - r) r * factQuot r r * factNat a *
            factQuot (a + 2 * r + 1) (D - (a + 2 * r)) : ℕ) : ℤ)) s =
        (((D + 1).factorial : ℕ) : ℝ) *
          ((c : ℝ) * (b.choose r : ℝ) *
            ((((2 * r).factorial * a.factorial : ℕ) : ℝ) /
              (((a + 2 * r + 1).factorial : ℕ) : ℝ)) *
            (1 - coordSum s) ^ (a + 2 * r + 1) * (coordSqSum s) ^ (b - r)) := by
      dsimp only [evalP2Term]
      rw [factNat_eq_factorial, factQuot_mul_factQuot_eq_choose_mul_two_fact hr_le]
      have hle_D1 : a + 2 * r + 1 ≤ D + 1 := by omega
      have hsub : (D + 1) - (a + 2 * r + 1) = D - (a + 2 * r) := by omega
      have hfq := factQuot_cast_eq_div hle_D1
      rw [hsub] at hfq
      push_cast
      rw [hfq]
      have hdenom : (((a + 2 * r + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hdenom]
    rw [hcoeff]
    ring

theorem evalP2Poly_fiberP2Poly {k D : ℕ} {P : P2Poly} (hP : validP2Deg D P = true)
    (s : Fin k → ℝ) :
    evalP2Poly (fiberP2Poly D P) s =
      (((D + 1).factorial : ℕ) : ℝ) *
        marginalFiberIntegral 1 (0 : Fin (k + 1)) (evalP2Poly P) s := by
  have hterm_int : ∀ (a b : ℕ) (c : ℤ),
      (∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j),
        evalP2Term (a, b, c) ((0 : Fin (k + 1)).insertNth u s)) =
      ∑ r ∈ Finset.range (b + 1),
        (c : ℝ) * (b.choose r : ℝ) *
          ((((2 * r).factorial * a.factorial : ℕ) : ℝ) /
            (((a + 2 * r + 1).factorial : ℕ) : ℝ)) *
          (1 - coordSum s) ^ (a + 2 * r + 1) * (coordSqSum s) ^ (b - r) := by
    intro a b c
    have hlim : 1 - ∑ j : Fin k, s j = 1 - coordSum s := rfl
    rw [hlim]
    have hexp : ∀ u : ℝ,
        evalP2Term (a, b, c) ((0 : Fin (k + 1)).insertNth u s) =
        ∑ r ∈ Finset.range (b + 1),
          ((c : ℝ) * (b.choose r : ℝ) * (coordSqSum s) ^ (b - r)) *
            (u ^ (2 * r) * ((1 - coordSum s) - u) ^ a) := by
      intro u
      dsimp only [evalP2Term]
      rw [coordSqSum_insertNth_zero u s, coordSum_insertNth_zero u s]
      have hsub : 1 - (u + coordSum s) = (1 - coordSum s) - u := by ring
      rw [hsub, add_pow (u ^ 2) (coordSqSum s) b, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← pow_mul]
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral_pow_mul_sub_pow (2 * r) a (1 - coordSum s)]
      have hexp_a : 2 * r + a + 1 = a + 2 * r + 1 := by omega
      rw [hexp_a]
      ring
    · intro r _
      exact (continuous_const.mul
        ((continuous_pow (2 * r)).mul
          ((continuous_const.sub continuous_id').pow a))).intervalIntegrable 0
        (1 - coordSum s)
  have haux : ∀ (Q acc : P2Poly),
      validP2Deg D Q = true →
      evalP2Poly (fiberP2PolyAux D Q acc) s =
        evalP2Poly acc s +
          (((D + 1).factorial : ℕ) : ℝ) *
            marginalFiberIntegral 1 (0 : Fin (k + 1)) (evalP2Poly Q) s := by
    intro Q
    induction Q with
    | nil =>
      intro acc _
      simp [fiberP2PolyAux, marginalFiberIntegral, evalP2Poly]
    | cons head rest ih =>
      intro acc hQ
      rcases head with ⟨a, b, c⟩
      simp only [validP2Deg, Bool.and_eq_true, decide_eq_true_eq] at hQ
      simp only [fiberP2PolyAux, ih _ hQ.2,
        evalP2Poly_fiberTermLoop c (b + 1) acc hQ.1 le_rfl s, ← hterm_int a b c]
      unfold marginalFiberIntegral
      have hcont_head : Continuous (fun u : ℝ =>
          evalP2Term (a, b, c) ((0 : Fin (k + 1)).insertNth u s)) := by
        have hins : Continuous (fun u : ℝ => (0 : Fin (k + 1)).insertNth (α := fun _ => ℝ) u s) :=
          continuous_insertNth_left (0 : Fin (k + 1)) s
        exact (((continuous_const.mul
          ((continuous_const.sub
            (continuous_finsetSum Finset.univ (fun j _ => continuous_apply j))).pow a)).mul
          ((continuous_finsetSum Finset.univ (fun j _ => (continuous_apply j).pow 2)).pow b))).comp
          hins
      have hcont_rest : Continuous (fun u : ℝ =>
          evalP2Poly rest ((0 : Fin (k + 1)).insertNth u s)) :=
        (continuous_evalP2Poly rest).comp (continuous_insertNth_left (0 : Fin (k + 1)) s)
      have hfn : (fun u : ℝ => evalP2Poly ((a, b, c) :: rest) ((0 : Fin (k + 1)).insertNth u s)) =
          fun u : ℝ => evalP2Term (a, b, c) ((0 : Fin (k + 1)).insertNth u s) +
            evalP2Poly rest ((0 : Fin (k + 1)).insertNth u s) := rfl
      rw [hfn, intervalIntegral.integral_add
        (hcont_head.intervalIntegrable 0 _) (hcont_rest.intervalIntegrable 0 _)]
      ring
  unfold fiberP2Poly
  rw [haux P [] hP]
  simp [evalP2Poly]

/-- Exact integer scaling of `standardMarginalEnergy 0 (evalP2Poly P)`. -/
theorem evalEnergyInt_fiberP2Poly_eq_mul_marginalEnergy (k D : ℕ) {P : P2Poly}
    (hP : validP2Deg D P = true) :
    (evalEnergyInt k (D + 1) (fiberP2Poly D P) : ℝ) =
      (((k + 2 * (D + 1)).factorial : ℕ) : ℝ) *
        ((((D + 1).factorial : ℕ) : ℝ) ^ 2) *
        standardMarginalEnergy (0 : Fin (k + 1)) (evalP2Poly P) := by
  rw [evalEnergyInt_eq_mul_standardSimplexEnergy k (D + 1) (validP2Deg_fiberP2Poly hP)]
  unfold standardSimplexEnergy simplexEnergy standardMarginalEnergy truncatedMarginalEnergy
  simp only [sub_zero, add_zero]
  have hcongr : (∫ s in dilatedSimplex k 1, (evalP2Poly (fiberP2Poly D P) s) ^ 2) =
      ((((D + 1).factorial : ℕ) : ℝ) ^ 2) *
        ∫ s in dilatedSimplex k 1,
          (marginalFiberIntegral 1 (0 : Fin (k + 1)) (evalP2Poly P) s) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_dilatedSimplex k 1) (fun s _ => ?_)
    rw [evalP2Poly_fiberP2Poly hP s]
    ring
  rw [hcongr]
  ring

/-- **General Pure-`ℤ` Lower-Bound Transfer for `standardMaynardConstant k`**:
Given `P : P2Poly` of weighted degree `≤ D` with `0 < E_I := evalEnergyInt (k + 1) D P` and
`E_J := evalEnergyInt k (D + 1) (fiberP2Poly D P)`, if
`targetNum * (k + 2 * D + 2) * ((D + 1)!)^2 * E_I < targetDen * (k + 1) * E_J` (`0 < targetDen`),
then `(targetNum : ℝ) / (targetDen : ℝ) < standardMaynardConstant k`. -/
theorem standardMaynardConstant_gt_of_p2Poly (k D : ℕ) (P : P2Poly)
    (targetNum targetDen : ℤ) (hDen : 0 < targetDen)
    (hDeg : validP2Deg D P = true)
    (hEI_pos : 0 < evalEnergyInt (k + 1) D P)
    (hIneq :
      targetNum * ((k + 2 * D + 2 : ℕ) : ℤ) * ((factNat (D + 1) : ℤ) ^ 2) *
          evalEnergyInt (k + 1) D P <
        targetDen * ((k + 1 : ℕ) : ℤ) *
          evalEnergyInt k (D + 1) (fiberP2Poly D P)) :
    (targetNum : ℝ) / (targetDen : ℝ) <
      (((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) (evalP2Poly P)) /
        standardSimplexEnergy (k + 1) (evalP2Poly P) ∧
    (targetNum : ℝ) / (targetDen : ℝ) < standardMaynardConstant k := by
  let F : (Fin (k + 1) → ℝ) → ℝ := evalP2Poly P
  have hEI := evalEnergyInt_eq_mul_standardSimplexEnergy (k + 1) D hDeg
  have hEJ := evalEnergyInt_fiberP2Poly_eq_mul_marginalEnergy k D hDeg
  have hF1_pos : (0 : ℝ) < (((k + 1 + 2 * D).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hEI_R_pos : (0 : ℝ) < (evalEnergyInt (k + 1) D P : ℝ) := by
    exact_mod_cast hEI_pos
  have hI_pos : 0 < standardSimplexEnergy (k + 1) F := by
    have : 0 < (((k + 1 + 2 * D).factorial : ℕ) : ℝ) * standardSimplexEnergy (k + 1) F := by
      rw [← hEI]; exact hEI_R_pos
    exact pos_of_mul_pos_right this hF1_pos.le
  have hK := isCompact_dilatedSimplex (k + 1) zero_le_one
  have hcont := continuous_evalP2Poly (n := k + 1) P
  have hAdm : IsAdmissibleSimplexTest (k + 1) 1 F :=
    ⟨(hcont.pow 2).continuousOn.integrableOn_compact hK,
      hcont.continuousOn.integrableOn_compact hK, hI_pos⟩
  have hRayleigh :
      (((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) F) /
        standardSimplexEnergy (k + 1) F ≤ standardMaynardConstant k :=
    standardMaynardConstant_ge_of_coordSymmetric (isCoordSymmetric_evalP2Poly P) hAdm
  have hStrict :
      (targetNum : ℝ) / (targetDen : ℝ) <
        (((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) F) /
          standardSimplexEnergy (k + 1) F := by
    have hDenR : (0 : ℝ) < (targetDen : ℝ) := by exact_mod_cast hDen
    rw [div_lt_div_iff₀ hDenR hI_pos]
    have hIneqR :
        (targetNum : ℝ) * ((k + 2 * D + 2 : ℕ) : ℝ) * (((D + 1).factorial : ℕ) : ℝ) ^ 2 *
            (evalEnergyInt (k + 1) D P : ℝ) <
          (targetDen : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (evalEnergyInt k (D + 1) (fiberP2Poly D P) : ℝ) := by
      have hcast :
          ((targetNum * ((k + 2 * D + 2 : ℕ) : ℤ) * ((factNat (D + 1) : ℤ) ^ 2) *
              evalEnergyInt (k + 1) D P : ℤ) : ℝ) <
            ((targetDen * ((k + 1 : ℕ) : ℤ) *
              evalEnergyInt k (D + 1) (fiberP2Poly D P) : ℤ) : ℝ) := by
        exact_mod_cast hIneq
      simpa only [factNat_eq_factorial, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hcast
    rw [hEI, hEJ] at hIneqR
    have hfac_rel : (((k + 2 * (D + 1)).factorial : ℕ) : ℝ) =
        ((k + 2 * D + 2 : ℕ) : ℝ) * (((k + 1 + 2 * D).factorial : ℕ) : ℝ) := by
      have hn1 : k + 2 * (D + 1) = (k + 1 + 2 * D) + 1 := by omega
      have hn2 : (k + 1 + 2 * D) + 1 = k + 2 * D + 2 := by omega
      rw [hn1, Nat.factorial_succ, hn2]
      push_cast; rfl
    rw [hfac_rel] at hIneqR
    have hscale_pos :
        0 < ((k + 2 * D + 2 : ℕ) : ℝ) * (((k + 1 + 2 * D).factorial : ℕ) : ℝ) *
              ((((D + 1).factorial : ℕ) : ℝ) ^ 2) := by
      positivity
    have hmul :
        ((targetNum : ℝ) * standardSimplexEnergy (k + 1) F) *
          (((k + 2 * D + 2 : ℕ) : ℝ) * (((k + 1 + 2 * D).factorial : ℕ) : ℝ) *
            ((((D + 1).factorial : ℕ) : ℝ) ^ 2)) <
        ((((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) F) * (targetDen : ℝ)) *
          (((k + 2 * D + 2 : ℕ) : ℝ) * (((k + 1 + 2 * D).factorial : ℕ) : ℝ) *
            ((((D + 1).factorial : ℕ) : ℝ) ^ 2)) := by
      have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [hk1] at hIneqR
      dsimp only [F]
      linarith
    exact lt_of_mul_lt_mul_right hmul hscale_pos.le
  exact ⟨hStrict, lt_of_lt_of_le hStrict hRayleigh⟩

/-! ## Section 4: Finite Monomial-Sum Decomposability (`IsCoordPolynomial`) -/

/-- A function `G : (Fin n → ℝ) → ℝ` is a coordinate polynomial if it is realized by an
`MvPolynomial (Fin n) ℝ` (hence a finite real linear combination of `∏_j t_j^{e_j}`). -/
def IsCoordPolynomial (n : ℕ) (G : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ, ∀ t : Fin n → ℝ, G t = MvPolynomial.eval t p

theorem IsCoordPolynomial.exists_monomial_sum {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : IsCoordPolynomial n G) :
    ∃ (S : Finset (Fin n → ℕ)) (coeff : (Fin n → ℕ) → ℝ),
      ∀ t : Fin n → ℝ, G t = ∑ e ∈ S, coeff e * ∏ j : Fin n, (t j) ^ (e j) := by
  rcases hG with ⟨p, hp⟩
  refine ⟨p.support.map Finsupp.equivFunOnFinite.toEmbedding,
    fun e => p.coeff (Finsupp.equivFunOnFinite.symm e), fun t => ?_⟩
  rw [hp t, MvPolynomial.eval_eq', Finset.sum_map]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp only [Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]
  rfl

theorem isCoordPolynomial_evalP2Poly {n : ℕ} (P : P2Poly) :
    IsCoordPolynomial n (evalP2Poly (n := n) P) := by
  let p1 : MvPolynomial (Fin n) ℝ := ∑ j : Fin n, MvPolynomial.X j
  let p2 : MvPolynomial (Fin n) ℝ := ∑ j : Fin n, (MvPolynomial.X j) ^ 2
  induction P with
  | nil =>
    exact ⟨0, fun _ => by simp [evalP2Poly]⟩
  | cons term rest ih =>
    rcases ih with ⟨prest, hrest⟩
    refine ⟨MvPolynomial.C (term.2.2 : ℝ) * (1 - p1) ^ term.1 * p2 ^ term.2.1 + prest,
      fun t => ?_⟩
    simp only [evalP2Poly, evalP2Term, hrest t, map_add, map_mul, map_pow, map_sub, map_one,
      MvPolynomial.eval_C, p1, p2, map_sum, MvPolynomial.eval_X]
    rfl

/-! ## Section 5: Pure-Kernel Proof of `M_{105} > 4` (`four_lt_standardMaynardConstant_104`) -/

/-- The 42-term weighted-degree-11 integer polynomial witness on `R_{105}` achieving
`105 * J_0(F) / I_{105}(F) = 4.002069761878718… > 4`. -/
def k105Poly : P2Poly := [
  (0, 0, -14878), (0, 1, 3575849), (0, 2, -350617410),
  (0, 3, 17745822910), (0, 4, -468732866626), (0, 5, 5199130177016),
  (1, 0, -7836470), (1, 1, 1818646594), (1, 2, -169786022275),
  (1, 3, 8053748584903), (1, 4, -196787216405197), (1, 5, 2014328343489865),
  (2, 0, -83191591), (2, 1, 25309585036), (2, 2, -2663018325222),
  (2, 3, 119477185803628), (2, 4, -1983261635199289), (3, 0, -557595864),
  (3, 1, -326260449981), (3, 2, 69019723294152), (3, 3, -4351379042783350),
  (3, 4, 92334598300769336), (4, 0, 247698404624), (4, 1, -46886644023246),
  (4, 2, 3026287114122507), (4, 3, -68794316436551141), (5, 0, -656208687025),
  (5, 1, 222168752239303), (5, 2, -20921852077633595), (5, 3, 700733964822993593),
  (6, 0, -32506765796612), (6, 1, 4486007903416699), (6, 2, -194723655742282477),
  (7, 0, 87092022021179), (7, 1, -11072727273529270), (7, 2, 1000000000000000000),
  (8, 0, 669911962280180), (8, 1, -143245936498349837), (9, 0, 2979243862350671),
  (9, 1, 437790096720388423), (10, 0, -37113907844602915), (11, 0, 68382758943182266)
]

/-- Explicit smooth coordinate-symmetric polynomial test function `F_{105}` on `R_{105}`. -/
def k105Trial (t : Fin 105 → ℝ) : ℝ :=
  evalP2Poly k105Poly t

private lemma validP2Deg_k105Poly : validP2Deg 11 k105Poly = true := by decide

private lemma evalEnergyInt_k105Poly_pos : 0 < evalEnergyInt 105 11 k105Poly := by decide

private lemma k105Poly_energy_gt_four :
    (4 : ℤ) * ((104 + 2 * 11 + 2 : ℕ) : ℤ) * ((factNat 12 : ℤ) ^ 2) *
        evalEnergyInt 105 11 k105Poly <
      (1 : ℤ) * ((104 + 1 : ℕ) : ℤ) *
        evalEnergyInt 104 12 (fiberP2Poly 11 k105Poly) := by decide

/-- Explicit coordinate-symmetric polynomial witness inequality
`4 < 105 * J_0(F_{105}) / I_{105}(F_{105})` and `0 < I_{105}(F_{105})` on `R_{105}`. -/
theorem four_lt_k105Trial_rayleigh :
    0 < standardSimplexEnergy 105 k105Trial ∧
      (4 : ℝ) <
        ((105 : ℝ) * standardMarginalEnergy (0 : Fin 105) k105Trial) /
          standardSimplexEnergy 105 k105Trial := by
  have hmain := standardMaynardConstant_gt_of_p2Poly 104 11 k105Poly 4 1 (by decide)
    validP2Deg_k105Poly evalEnergyInt_k105Poly_pos k105Poly_energy_gt_four
  have hEI := evalEnergyInt_eq_mul_standardSimplexEnergy 105 11 validP2Deg_k105Poly
  have hF1_pos : (0 : ℝ) < (((105 + 2 * 11).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hEI_R_pos : (0 : ℝ) < (evalEnergyInt 105 11 k105Poly : ℝ) := by
    exact_mod_cast evalEnergyInt_k105Poly_pos
  have hI_pos : 0 < standardSimplexEnergy 105 k105Trial := by
    change 0 < standardSimplexEnergy 105 (evalP2Poly k105Poly)
    have : 0 < (((105 + 2 * 11).factorial : ℕ) : ℝ) *
        standardSimplexEnergy 105 (evalP2Poly k105Poly) := by
      rw [← hEI]; exact hEI_R_pos
    exact pos_of_mul_pos_right this hF1_pos.le
  refine ⟨hI_pos, ?_⟩
  have h1 := hmain.1
  norm_num at h1
  exact h1

/-- **Pure-Lean Maynard–Tao Constant Bound `M_{105} > 4`**:
Checked unconditionally inside the Lean 4 kernel with zero external certificates. -/
theorem four_lt_standardMaynardConstant_104 :
    (4 : ℝ) < standardMaynardConstant 104 := by
  have h := (standardMaynardConstant_gt_of_p2Poly 104 11 k105Poly 4 1 (by decide)
    validP2Deg_k105Poly evalEnergyInt_k105Poly_pos k105Poly_energy_gt_four).2
  norm_num at h
  exact h

end TruthMines.UnconditionalPrimeGaps
