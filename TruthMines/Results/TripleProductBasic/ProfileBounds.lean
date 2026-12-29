/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Orbital

/-!
# Absolute bounds for profile integrals
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Norms of the residue powers and the coefficient multipliers

Write every estimate as a power of the same positive square root.
The small coefficients may be complex and may vanish.
-/

section

open IsUltrametricDist

public lemma root_positive : 0 < rootQ v := zero_lt_one.trans (rootQ_pos v)

namespace Raw

variable (r : Raw)

public lemma modulator_bound (A : Weights) : ‖r.modulator A‖ ≤ 1 := by
  rw [modulator,norm_mul,norm_parity,one_mul,norm_prod]
  have h (i : B) : ‖A.standard i ^ r.1.k i * A.rankin i ^ r.1.l i‖ ≤ 1 := by
    rw [norm_mul,norm_pow,norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) (A.bounded i))).trans (pow_le_one₀ (norm_nonneg _) (A.small i))
  rw [Fin.prod_univ_three]
  exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (h 2)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (h 1))).trans (h 0)

end Raw

end

/-!
## Uniform L¹ cost of a single Fourier level

Either normalized disk has mass one even at large negative order.
This estimate precedes all oscillatory cancellation.
-/

section

open IsUltrametricDist

public lemma disk_integrable (n : ℤ) : Integrable (disk v n) (unitAdditiveHaar v) := by
  rw [disk,integrable_indicator_iff (lattice_measurable v n),lattice_eq_ball]
  exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) continuousOn_const

private lemma disk_norm (n : ℤ) :
    (∫ t, ‖disk v n t‖ ∂unitAdditiveHaar v) = ‖q v ^ n‖ := by
  have he : (fun t => ‖disk v n t‖) =
      (lattice v n : Set (LocalField v)).indicator (fun _ => (1 : ℝ)) := by
    funext t
    simp [disk,Set.indicator,apply_ite norm]
  rw [he,integral_indicator (lattice_measurable v n),setIntegral_const,smul_eq_mul,mul_one,
    Measure.real,cutoff_mass,ENNReal.toReal_ofReal (by positivity),q,norm_zpow,
    Complex.norm_natCast]

private lemma mass_one (n : ℤ) :
    (∫ t, ‖q v ^ (-n) * disk v n t‖ ∂unitAdditiveHaar v) = 1 := by
  simp_rw [norm_mul]
  rw [integral_const_mul,disk_norm,← norm_mul,← zpow_add₀ (q_ne_zero v),
    neg_add_cancel,zpow_zero,norm_one]

private lemma band_norm (n : ℤ) :
    (∫ t, ‖band v n t‖ ∂unitAdditiveHaar v) ≤ 2 := by
  have hi (k : ℤ) := ((disk_integrable v k).const_mul (q v ^ (-k))).norm
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    ((hi n).add (hi (n+1))) (Filter.Eventually.of_forall (fun _ => norm_sub_le _ _))).trans
  simp only [Pi.add_apply]
  rw [integral_add (hi n) (hi (n+1)),mass_one,mass_one]
  norm_num

namespace Raw

variable (r : Raw) (w : Angles v) (y : Triple v)

public lemma shape_norm :
    (∫ d, ‖r.shapeFunction v w y d‖ ∂unitAdditiveHaar v) ≤ 2 := by
  by_cases he : r.early
  · simp only [shapeFunction,ite_eq_left he,joint]
    rw [integral_add_right_eq_self (fun t => ‖band v r.level t‖)]
    exact band_norm v _
  · simp only [shapeFunction,ite_eq_right he,disk_norm,zpow_zero,norm_one]
    norm_num

public lemma shape_integrable :
    Integrable (r.shapeFunction v w y) (unitAdditiveHaar v) := by
  unfold shapeFunction
  by_cases he : r.early
  · have h (n : ℤ) := (disk_integrable v n).const_mul (q v ^ (-n))
    simp only [ite_eq_left he]
    exact ((h r.level).sub (h (r.level+1))).comp_add_right
      (∑ i, fiber v r.point w i * y i)
  · simp only [ite_eq_right he]
    exact disk_integrable v 0

end Raw

end

/-!
## Norm majorants on the three lower rows

The L¹ majorant retains the exact volumes of the additive boxes.
-/

section

open IsUltrametricDist

namespace Raw

variable (r : Raw) (A : Weights)

@[expose] public def rowBound : Triple v → ℝ :=
  (box v r.J).indicator fun _ => ‖r.amplitude v A‖ * 2

@[expose] public def expense : ℝ :=
  (∏ i, ‖q v ^ r.J i‖) * (‖r.amplitude v A‖ * 2)

public lemma profile_integrable (w : Angles v) (y : Triple v) :
    Integrable (r.profile v A w y) (unitAdditiveHaar v) := by
  unfold profile
  by_cases hy : y ∈ box v r.J
  · simp only [ite_eq_left hy]
    exact (r.shape_integrable v w y).const_mul _
  · simp [hy]

public lemma profile_l1 (w : Angles v) (y : Triple v) :
    (∫ d, ‖r.profile v A w y d‖ ∂unitAdditiveHaar v) ≤ r.rowBound v A y := by
  by_cases hy : y ∈ box v r.J
  · simp only [profile,ite_eq_left hy,norm_mul,integral_const_mul,rowBound,
      Set.indicator_of_mem hy]
    exact mul_le_mul_of_nonneg_left (r.shape_norm v w y) (norm_nonneg _)
  · simp [profile,hy,rowBound]

public lemma row_bound_int : Integrable (r.rowBound v A) (tensorHaar v) := by
  rw [rowBound,integrable_indicator_iff (box_measurable v r.J)]
  unfold tensorHaar
  have hc : IsCompact (box v r.J) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  exact continuousOn_const.integrableOn_compact hc

public lemma row_bound_eq :
    (∫ y, r.rowBound v A y ∂tensorHaar v) = r.expense v A := by
  rw [rowBound,integral_indicator (box_measurable v _),setIntegral_const,smul_eq_mul,
    Measure.real,tensorHaar,box,Measure.pi_pi,ENNReal.toReal_prod,expense]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [cutoff_mass,ENNReal.toReal_ofReal (by positivity),zpow_natCast,q,norm_pow,
    Complex.norm_natCast]

end Raw

variable (A : Weights) (x : Base)

public lemma bound_last_norm (w : Angles v) (y : Triple v) :
    (∫ d, ‖basic v A x w y d‖ ∂unitAdditiveHaar v) ≤
      ∑ a ∈ pool x, a.val.rowBound v A y := by
  have hj (a : Atom) (_ha : a ∈ pool x) := (a.val.profile_integrable v A w y).norm
  have hi := integrable_finsetSum _ hj
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    hi (Filter.Eventually.of_forall (fun _ => norm_sum_le _ _))).trans
  rw [integral_finsetSum _ hj]
  exact Finset.sum_le_sum fun a _ => a.val.profile_l1 v A w y

end

end TruthMines.Results.TripleProductBasic
