module

public import TruthMines.Results.NegativeSimplex.Overshoot
public import TruthMines.Results.NegativeSimplex.Reflection

/-!
# Replacing one Gaussian score by a fresh challenger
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

omit [Nonempty ι] in
theorem coord_law (i : ι) : (G).map (fun x : V => x i) = normal := by
  let L : StrongDual ℝ V := InnerProductSpace.toDual ℝ V (e i)
  have he : (fun x : V => x i) = L := funext fun x => (coord_dot i x).symm
  rw [he, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  simp [L, normal]

omit [Nonempty ι] in
theorem coord_integral (i : ι) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ x : V, g (x i) ∂G) = ∫ z, g z ∂normal := by
  rw [← coord_law i, integral_map (by fun_prop) hg.aestronglyMeasurable]

private def replace (i : ι) (p : V × V) := p.2 + (p.1 i - p.2 i) • e i

omit [Nonempty ι] [DecidableEq ι] in
private theorem replace_measurable (i : ι) : Measurable (replace i) := by
  unfold replace; fun_prop

omit [Nonempty ι] in
private theorem replace_preserves (i : ι) :
    MeasurePreserving (replace i) ((G).prod G) G := by
  refine ⟨replace_measurable i, Eq.symm (laplace_ext laplace_int ?_)⟩
  intro u
  let v := u i • e i
  have he (p : V × V) : exp ⟪replace i p,u⟫ =
      exp ⟪p.1,v⟫ * exp ⟪p.2,u-v⟫ := by
    rw [← Real.exp_add, replace, inner_add_left, real_inner_smul_left, coord_dot,
      inner_sub_right, show v = u i • e i from rfl, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (e i) p.1, real_inner_comm (e i) p.2, coord_dot, coord_dot]
    ring_nf
  rw [integral_map (replace_measurable i).aemeasurable (by fun_prop)]
  simp_rw [he]
  rw [integral_prod_mul (fun x => exp ⟪x,v⟫) (fun y => exp ⟪y,u-v⟫),
    std_laplace, std_laplace, std_laplace, ← exp_add, norm_sub_sq_real,
    real_inner_comm v u, show v = u i • e i from rfl, real_inner_smul_left, coord_dot, norm_smul,
    Real.norm_eq_abs, (e).norm_eq_one, mul_one, sq_abs]
  ring_nf

omit [Nonempty ι] in
private theorem replace_value (i : ι) (p : V × V) (j : ι) :
    replace i p j = if j = i then p.1 i else p.2 j := by
  by_cases hj : j = i
  · subst j
    rw [← coord_dot, replace, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      (e).norm_eq_one, coord_dot, ite_eq_left rfl]
    ring
  rw [← coord_dot, replace, inner_add_right, real_inner_smul_right,
    (e).orthonormal.inner_eq_zero hj, coord_dot, ite_eq_right hj]
  ring

private theorem challenge_le (i : ι) (p : V × V) :
    (if top p.2 < p.1 i then (1:ℝ) else 0) ≤ simplex i (replace i p) := by
  split
  next h =>
    rw [simplex, ite_eq_left (by
      refine (top_iff i _).mpr fun j => ?_
      rw [replace_value, replace_value, ite_eq_left rfl]
      split
      · exact le_rfl
      · exact (le_top _ _).trans h.le)]
  exact (simplex_cell i).nonneg _

theorem fourth_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (h : MemLp f 4 μ) : Integrable (fun x => f x ^ 4) μ := by
  have := four_four_two
  have hs : MemLp (fun x => f x * f x) 2 μ := h.fun_mul h
  simp_rw [show ∀ a : ℝ, a^4 = a*a*(a*a) from fun a => by ring]
  exact hs.integrable_mul hs

omit [Nonempty ι] in
theorem coord_fourth (i : ι) : Integrable (fun x : V => (x i)^4) G := by
  simpa only [coord_dot] using fourth_int (projection_lp (e i) (p := 4) (by norm_num))

theorem challenge (i : ι) :
    (∫ y : V, ∫ x : V, excess (x i) (top y) ∂G ∂G) ≤ 8 * (1/q) := by
  let f (p : V × V) := simplex i (replace i p)
  have hf : Integrable f ((G).prod G) :=
    ((replace_preserves i).integrable_comp (simplex_cell i).measurable.aestronglyMeasurable).mpr
      (simplex_cell i).int
  have hm : (∫ p, f p ∂(G).prod G) = 1/q := by
    unfold f
    rw [← integral_map (replace_measurable i).aemeasurable
      (simplex_cell i).measurable.aestronglyMeasurable, (replace_preserves i).map_eq]
    exact simplex_mass i
  rw [← hm, integral_prod_symm _ hf, ← integral_const_mul]
  have hi := hf.integral_prod_right
  refine integral_mono_of_nonneg (ae_of_all _ fun _ =>
    integral_nonneg (fun _ => excess_nonneg _ _)) (hi.const_mul 8) ?_
  filter_upwards [hf.prod_left_ae] with y hy
  rw [coord_integral i (fun z => excess z (top y)) (by unfold excess posSq; fun_prop)]
  refine (normal_overshoot _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← coord_integral i _ (by exact Measurable.ite (measurableSet_lt
    measurable_const measurable_id) measurable_const measurable_const)]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hy (ae_of_all _ fun x => challenge_le i (x,y))
  simp only [Pi.zero_apply]
  split <;> norm_num
