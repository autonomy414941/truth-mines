module

public import TruthMines.Results.NegativeSimplex.MaximumLaw

/-!
# Comparing simplex agreement to two independent maxima
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Quantization Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "G" => stdGaussian V
local notation "q" => (Fintype.card ι : ℝ)
local notation "e" => EuclideanSpace.basisFun ι ℝ

private def vectors (x : ι → ℝ × ℝ) : V × V :=
  (WithLp.toLp 2 (fun i => (x i).1), WithLp.toLp 2 (fun i => (x i).2))

omit [DecidableEq ι] [Nonempty ι] in
private theorem vectors_law :
    MeasurePreserving vectors (iid ι (normal.prod normal)) ((G).prod G) :=
  (scores_law.prod scores_law).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => normal) (fun _ => normal))

private theorem scalar_le {t : ℝ} (ht : 0 ≤ t) (hu : t^2 < 1) (i : ι) :
    cross (-t) (simplex i) (simplex i) ≤ cross (-t) (others ι) (others ι) := by
  let f (z : V × V) := simplex i z.1 * simplex i (second (-t) z)
  have hr : (-t)^2 ≤ 1 := by rw [neg_sq]; exact hu.le
  have hs := second_preserving (E := V) hr
  have hi : Integrable f ((G).prod G) :=
    (((simplex_cell i).lp (p := 2)).comp_measurePreserving measurePreserving_fst).integrable_mul
      (((simplex_cell i).lp (p := 2)).comp_measurePreserving hs)
  have hm : Measurable f := ((simplex_cell i).measurable.comp measurable_fst).mul
    ((simplex_cell i).measurable.comp hs.measurable)
  let R (x y : ℝ × ℝ) := cut x.1 y.1 * cut (second (-t) x) (second (-t) y)
  have hR (x) : R x x = 1 := by simp [R, cut]
  have hw (x : ι → ℝ × ℝ) : f (vectors x) = 1 * ∏ j, R (x i) (x j) := by
    unfold f
    rw [simplex_prod, simplex_prod, one_mul, ← prod_mul_distrib]
    rfl
  have hh := record_integral (μ := normal.prod normal) i R hR (fun _ => 1)
    (vectors_law.integrable_comp_of_integrable hi) (hm.comp vectors_law.measurable) hw
  change (∫ z, f z ∂(G).prod G) ≤ _
  rw [← expect_map vectors_law hm, cross, standard_real]
  refine hh.2.le.trans (integral_mono hh.1 ?_ (fun z => ?_))
  · have hl : MemLp (others ι) 2 normal := standard_real ▸ others_cell.lp
    exact (hl.comp_measurePreserving measurePreserving_fst).integrable_mul
      (hl.comp_measurePreserving (second_normal hr))
  change 1 * joint t z.1 (second (-t) z) ^ _ ≤ Phi _ ^ _ * Phi _ ^ _
  rw [one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (joint_nonneg ..) (joint_le ht hu.le _ _) _

omit [DecidableEq ι] in
theorem copula_bound {t : ℝ} (ht : 0 ≤ t) (hu : t^2 < 1) :
    q * agreement (-t) (simplex (ι := ι)) ≤
      ∫ z, kernel t z.1 z.2 ∂(maxLaw ι).prod (maxLaw ι) := by
  classical
  have he := (others_cell (ι := ι)).law_pair hu
  rw [maxLaw, he.2, others_mass, agreement]
  have hh := sum_le_sum (s := univ) (fun i => fun _ => scalar_le (ι := ι) ht hu i)
  rw [sum_const, card_univ, nsmul_eq_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ q)).trans
    (le_of_eq (by simp only [inv_pow, div_eq_mul_inv, one_mul, inv_inv]; ring))
