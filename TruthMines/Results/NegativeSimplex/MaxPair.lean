module

public import TruthMines.Results.NegativeSimplex.Remainder
public import TruthMines.Results.NegativeSimplex.Copula

/-!
# The simplex bound from independent maxima
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Quantization
variable {ι : Type*} [Fintype ι] [Nonempty ι]
local notation "q" => (Fintype.card ι : ℝ)
local notation "μ" => maxLaw ι

private theorem deviation_mean {a t : ℝ} (h : Scale a q) (hq : 3 ≤ q)
    (ht : 0 ≤ t) (hu : t ≤ 1/107) :
    (∫ z, exp (deviation a t z) ∂(μ).prod μ) ≤
      exp (rate t * (a^2-price ι^2) + 8624*t^2) := by
  let f x := exp (size a x/6)
  have he := size_moment h hq
  have hi : Integrable f μ := he.1
  have hp : (∫ x, f x ∂μ)^2 ≤ 196 := by
    have hn : 0 ≤ (∫ x, f x ∂μ) := integral_nonneg (fun _ => (exp_pos _).le)
    nlinarith [show (∫ x, f x ∂μ) ≤ 14 from he.2]
  have hx : Integrable (fun x : ℝ => x) μ := maxLaw_lp.integrable (by norm_num)
  have hj := ((integrable_const (a^2)).sub' (hx.mul_prod hx)).const_mul (rate t)
  have hk := (hi.mul_prod hi).const_mul (44*t^2)
  have hw (z : ℝ × ℝ) : exp (deviation a t z) ≤
      1 + rate t*(a^2-z.1*z.2) + 44*t^2*(f z.1*f z.2) := by
    refine (deviation_exp h.pos.le ht hu z).trans (add_le_add_left (add_le_add_right ?_ _) _)
    unfold deviation
    linarith [energy_scalar (show t^2 < 1 by nlinarith) z.1 z.2]
  have hh := integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
    (((integrable_const 1).fun_add hj).fun_add hk) (ae_of_all _ hw)
  rw [integral_add ((integrable_const _).fun_add hj) hk, integral_add (integrable_const _) hj,
    integral_const_mul, integral_const_mul, integral_sub (integrable_const _) (hx.mul_prod hx),
    integral_prod_mul f f, integral_prod_mul (fun x : ℝ => x) (fun x => x), maxLaw_mean,
    integral_const, integral_const, probReal_univ, one_smul, one_smul] at hh
  refine hh.trans (le_trans ?_ (add_one_le_exp _))
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg t)]

theorem max_pair_bound {t : ℝ} (hq : 3 ≤ q) (ht : 0 ≤ t) (hu : t ≤ 1/107) :
    q * agreement (-t) (simplex (ι := ι)) ≤ exp (-rate t * price ι^2 + 8625*t^2) := by
  obtain ⟨a,h⟩ := scale_exists hq
  have h₁ : t^2 < 1 := by nlinarith
  refine (copula_bound ht h₁).trans ?_
  have he (z : ℝ × ℝ) : kernel t z.1 z.2 =
      (normalizer ℝ t)⁻¹ * exp (-rate t * a^2) * exp (deviation a t z) := by
    rw [kernel, mul_assoc, ← exp_add, deviation]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul]
  have hn := normalizer_pos (E := ℝ) h₁
  refine (mul_le_mul_of_nonneg_left (deviation_mean h hq ht hu) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (scalar_normalizer h₁)
    (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith [fee_le ht (by linarith), sq_nonneg t]

variable [Nontrivial ι]

theorem large_upper {t : ℝ} (hq : 3 ≤ q) (ht : 0 ≤ t) (hu : t ≤ 1/107)
    (hb : radiusSq ι / q ≤ t) :
    q * agreement (-t) (simplex (ι := ι)) ≤ exp (-rate t * radiusSq ι + 8627*t^2) := by
  refine (max_pair_bound hq ht hu).trans (exp_le_exp.mpr ?_)
  rw [← radius_relation.2] at hb
  have hr := rate_bounds ht hu
  linarith [mul_le_mul_of_nonneg_left hb (ht.trans hr.1),
    mul_le_mul_of_nonneg_right hr.2 ht, sq_nonneg t]
