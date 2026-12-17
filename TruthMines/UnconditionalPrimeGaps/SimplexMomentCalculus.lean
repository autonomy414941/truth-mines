import TruthMines.MaynardMultiBodySieve.MultiBodyCorrelations
import TruthMines.TwinPrimeActiveTubeBounds.SimplexPolynomials
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# General Simplex Monomial-Collar Beta Calculus and Coordinate Polynomials

General `n`-dimensional simplex monomial-collar Beta integration formulas and coordinate-polynomial
(`IsCoordPolynomial`) monomial-sum decomposability used by the multidimensional Selberg lattice
asymptotics (`SimplexLatticeAsymptotics.lean`) and Chebyshev profile algebra
(`ChebyshevTubeAlgebra.lean`):

1. **All-Dimension Simplex Monomial-Collar Beta Formula
   (`setIntegral_dilatedSimplex_monomial_mul_collar`)**:
   For all `n : ℕ`, `e : Fin n → ℕ`, `β : ℕ`, and `0 ≤ scale`,
   $$\int_{\mathrm{scale} \cdot R_n} \left(\prod_{j=0}^{n-1} t_j^{e_j}\right)
     \left(\mathrm{scale} - \sum_{j=0}^{n-1} t_j\right)^\beta dt
     = \frac{\left(\prod_{j=0}^{n-1} e_j!\right) \beta!}{\left(n + \beta + \sum_j e_j\right)!}
       \, \mathrm{scale}^{\,n + \beta + \sum_j e_j}.$$
2. **Coordinate-Polynomial Monomial Decomposability (`IsCoordPolynomial`)**:
   Realizes any `MvPolynomial (Fin n) ℝ` evaluation as a finite linear combination of coordinate
   monomials `∏_j t_j^{e_j}`.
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

/-! ## Section 2: Finite Monomial-Sum Decomposability (`IsCoordPolynomial`) -/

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

end TruthMines.UnconditionalPrimeGaps
