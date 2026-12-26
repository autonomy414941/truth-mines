module

public import TruthMines.Results.NegativeSimplex.MaxPair
public import TruthMines.Results.NegativeSimplex.ScoreBound

/-!
# Growth bounds for the quantization radius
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

theorem price_mgf : exp (price ι^2/2) ≤ q := by
  let f (x : ℝ) := price ι*x
  have he : Integrable f μ :=
    ((show Integrable (fun x : ℝ => x) μ from maxLaw_lp.integrable (by norm_num))).const_mul _
  have hx : Integrable (fun x => exp (f x)) normal := by
    by_contra hn
    exact (exp_ne_zero _ ((normal_laplace (price ι)).symm.trans (integral_undef hn)))
  have hi : Integrable (fun x => exp (f x)) μ := by
    rw [maxLaw, law, weight, integrable_withDensity_iff
      (others_cell.measurable.div_const _).ennreal_ofReal (ae_of_all _ fun _ =>
        ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg (others_cell.nonneg _) others_cell.mass_nonneg),
      ← mul_div_assoc, mul_comm _ (others ι _)]
    rw [← standard_real] at hx
    exact (others_cell.weighted hx).div_const _
  have hh := exp_average he hi
  rw [maxLaw, others_cell.law_mean (fun x => exp (f x)), standard_real, others_mass] at hh
  have hw : (∫ x, others ι x * exp (f x) ∂normal) ≤ exp (price ι^2/2) := by
    rw [← normal_laplace]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (others_cell.nonneg _)
      (exp_pos _).le) hx (ae_of_all _ fun x =>
        mul_le_of_le_one_left (exp_pos _).le (others_cell.le x))
  have hg : (∫ x, f x ∂law (others ι)) = price ι ^ 2 := by
    unfold f
    rw [integral_const_mul, show law (others ι) = maxLaw ι by rfl, maxLaw_mean, sq]
  rw [hg, le_div_iff₀ (by positivity), mul_one_div, div_le_iff₀ (by positivity)] at hh
  apply le_of_mul_le_mul_right _ (exp_pos (price ι^2/2))
  rw [← exp_add, show price ι^2/2+price ι^2/2 = price ι^2 by ring, mul_comm q]
  exact hh.trans (mul_le_mul_of_nonneg_right hw (by positivity))

variable [Nontrivial ι]

theorem growth (hq : 3 ≤ q) :
    radiusSq ι^2 ≤ 7*q ∧ radiusSq ι^4 ≤ 1296*q := by
  classical
  have hr := radius_relation (ι := ι)
  have he : 2 * radiusSq ι / 3 ≤ price ι ^ 2 := by
    have hh := (div_le_div_of_nonneg_left hr.1 (by norm_num) hq)
    linarith
  constructor
  · have hh := pow_le_pow_left₀ (by linarith [hr.1])
      (he.trans price_square_le) 2
    linarith [max_fourth_bound (ι := ι)]
  · have hh : radiusSq ι/6 ≤ exp (price ι ^ 2/8) := by
      have hw : radiusSq ι/6 ≤ (1+price ι^2/16)^2 := by
        linarith [sq_nonneg (1-price ι^2/16)]
      refine hw.trans ?_
      rw [show price ι^2/8 = price ι^2/16 + price ι^2/16 by ring, exp_add, ← sq]
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (price ι^2/16)]) _
    have hl := pow_le_pow_left₀ (by linarith [hr.1]) hh 4
    rw [← exp_nat_mul, show (4:ℕ)*(price ι^2/8) = price ι^2/2 by norm_num; ring] at hl
    linarith [price_mgf (ι := ι)]
