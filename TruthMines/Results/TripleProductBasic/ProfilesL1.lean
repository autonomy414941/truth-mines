/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.DiskNorm

/-!
# Norm majorants on the three lower rows

The L¹ majorant retains the exact volumes of the additive boxes.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open IsUltrametricDist
open scoped Classical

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

end TruthMines.Results.TripleProductBasic
