module

public import TruthMines.Results.NegativeSimplex.Slice

/-!
# Opposite thresholds in a negatively correlated Gaussian pair
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Quantization

theorem standard_real : stdGaussian ℝ = normal := by
  apply laplace_ext laplace_int
  intro u
  rw [std_laplace, norm_eq_abs, sq_abs, ← normal_laplace]
  simp only [Real.inner_apply, mul_comm u]

def cut (x u : ℝ) : ℝ := if u ≤ x then 1 else 0

theorem cut_cell (x : ℝ) : Cell (cut x) := by
  refine ⟨Measurable.ite measurableSet_Iic measurable_const measurable_const,
    fun u => ?_, fun u => ?_⟩ <;> unfold cut <;> split <;> norm_num

theorem cut_int (x : ℝ) : Integrable (cut x) normal := standard_real ▸ (cut_cell x).int

theorem cut_mean (x : ℝ) : (∫ u, cut x u ∂normal) = Phi x := by
  rw [normal_integral, ← integral_neg_eq_self, Phi, tail, ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  simp only [bell_even]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp [cut, Set.indicator, neg_le]

theorem Phi_tail (x : ℝ) : (∫ u in Ioi x, bell u) = 1-Phi x := by
  have he : (∫ u in Iic x, bell u) = Phi x := by
    rw [← cut_mean, normal_integral, ← integral_indicator measurableSet_Iic]
    simp [cut, Set.indicator]
  have hi := integral_add_compl (measurableSet_Iic (a := x)) bell_int
  rw [compl_Iic, bell_mass, he] at hi
  linarith

theorem Phi_zero : Phi 0 = 1/2 := by
  have h : (∫ u in Ioi 0, bell u) = Phi 0 := by simp [Phi, tail]
  linarith [Phi_tail 0]

theorem cut_comp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : Measurable g) (x : ℝ) :
    Integrable (fun y => cut x (g y)) μ :=
  Integrable.of_bound ((cut_cell x).measurable.comp hg).aestronglyMeasurable 1
    (ae_of_all _ fun y => by
      rw [norm_eq_abs, abs_of_nonneg ((cut_cell x).nonneg _)]
      exact (cut_cell x).le _)

theorem second_normal {r : ℝ} (hr : r^2 ≤ 1) :
    MeasurePreserving (second r) (normal.prod normal) normal := by
  rw [← standard_real]
  exact second_preserving hr

def joint (t x y : ℝ) :=
  ∫ z : ℝ × ℝ, cut x z.1 * cut y (second (-t) z) ∂normal.prod normal

theorem joint_nonneg (t x y : ℝ) : 0 ≤ joint t x y :=
  integral_nonneg (fun _ => mul_nonneg ((cut_cell _).nonneg _) ((cut_cell _).nonneg _))

theorem joint_le {t : ℝ} (ht : 0 ≤ t) (hu : t^2 ≤ 1) (x y : ℝ) :
    joint t x y ≤ Phi x * Phi y := by
  let R (z : ℝ × ℝ) := cut y (second (-t) z)
  let H u := ∫ v, R (u,v) ∂normal
  have hi (u) : Integrable (fun v => R (u,v)) normal :=
    cut_comp (g := fun v => second (-t) (u,v)) (by unfold second; fun_prop) _
  have hm : Monotone H := by
    intro u v huv
    refine integral_mono (hi u) (hi v) (fun w => ?_)
    have anti : Antitone (cut y) := by
      intro a b hab
      unfold cut
      split_ifs <;> linarith
    apply anti
    simp only [second, smul_eq_mul]
    nlinarith
  have hs := second_normal (r := -t) (by rwa [neg_sq])
  have hr : Integrable R (normal.prod normal) := cut_comp hs.measurable _
  have hj : Integrable (fun z : ℝ × ℝ => cut x z.1 * R z) (normal.prod normal) := by
    refine Integrable.mono' hr ?_ (ae_of_all _ fun z => ?_)
    · exact (((cut_cell x).measurable.comp measurable_fst).mul
        ((cut_cell y).measurable.comp hs.measurable)).aestronglyMeasurable
    simp only [R, cut, norm_eq_abs]
    split_ifs <;> norm_num
  have he : (∫ u, H u ∂normal) = Phi y := by
    exact (integral_prod _ hr).symm.trans ((expect_map hs (cut_cell y).measurable).trans (cut_mean y))
  have hiH : Integrable H normal := hr.integral_prod_left
  have hiJ : Integrable (fun u => cut x u * H u) normal := by
    have hh := hj.integral_prod_left
    simp only [integral_const_mul] at hh
    exact hh
  have h (u) : cut x u * H u ≤ H x * (cut x u - Phi x) + Phi x * H u := by
    have hl := Phi_le x
    have hp := Phi_pos x
    unfold cut
    split
    next hx => nlinarith [hm hx]
    next hx => nlinarith [hm (le_of_not_ge hx)]
  have hw := ((cut_int x).sub' (integrable_const (Phi x))).const_mul (H x)
  have hl := integral_mono hiJ (hw.fun_add (hiH.const_mul (Phi x))) h
  rw [integral_add hw (hiH.const_mul _), integral_const_mul, integral_const_mul,
    integral_sub (cut_int x) (integrable_const _), cut_mean, integral_const, probReal_univ,
    one_smul, sub_self, mul_zero, zero_add, he] at hl
  change (∫ z, cut x z.1 * R z ∂normal.prod normal) ≤ _
  rw [integral_prod _ hj]
  simp only [integral_const_mul]
  exact hl
