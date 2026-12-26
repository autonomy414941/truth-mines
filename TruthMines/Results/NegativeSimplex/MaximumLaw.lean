module

public import TruthMines.Results.NegativeSimplex.Records
public import TruthMines.Results.NegativeSimplex.Opposite
public import TruthMines.Results.NegativeSimplex.Symmetry
public import TruthMines.Results.NegativeSimplex.Condition

/-!
# The winning score and the density of the maximum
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

def others (ι : Type*) [Fintype ι] (u : ℝ) := Phi u ^ (Fintype.card ι - 1)

omit [Nonempty ι] [DecidableEq ι] in
theorem others_cell : Cell (others ι) :=
  ⟨by unfold others; fun_prop, fun _ => pow_nonneg (Phi_pos _).le _,
    fun _ => pow_le_one₀ (Phi_pos _).le (Phi_le _)⟩

omit [DecidableEq ι] [Nonempty ι] in
theorem scores_law :
    MeasurePreserving (WithLp.toLp 2) (iid ι normal) G :=
  ⟨by fun_prop, map_pi_eq_stdGaussian⟩

omit [DecidableEq ι] in
theorem simplex_prod (i : ι) (x : V) :
    simplex i x = ∏ j, cut (x i) (x j) := by
  unfold simplex
  split
  next h =>
    symm
    exact prod_eq_one fun j _ => ite_eq_left (le_top x j |>.trans_eq h)
  next h =>
    obtain ⟨j,hj⟩ := top_eq x
    symm
    apply prod_eq_zero (mem_univ j)
    exact ite_eq_right fun hh => h (le_antisymm (hj.le.trans hh) (le_top _ _))

theorem others_integral (g : ℝ → ℝ) (hg : Measurable g)
    (hi : Integrable (fun x : V => g (top x)) G) :
    (∫ y, others ι y * g y ∂stdGaussian ℝ) = (∫ x : V, g (top x) ∂G) / q := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  let f (x : V) := simplex i x * g (x i)
  have hf : Integrable f G := by
    refine ((simplex_cell i).weighted hi).congr (ae_of_all _ fun x => ?_)
    simp only [f,simplex]
    split <;> simp [*]
  have mf : Measurable f :=
    (simplex_cell i).measurable.mul (hg.comp (by fun_prop))
  have hh := record_integral (μ := normal) i cut (fun x => ite_eq_left le_rfl) g
    (H := fun x => f (WithLp.toLp 2 x))
    (scores_law.integrable_comp_of_integrable hf) (mf.comp scores_law.measurable)
    (fun x => by unfold f; rw [simplex_prod, mul_comm])
  rw [← simplex_top g hg hi i, ← expect_map scores_law mf, hh.2, standard_real]
  simp_rw [others, cut_mean, mul_comm]

omit [DecidableEq ι] in
theorem others_mass : mass (others ι) = 1/q := by
  classical
  simpa [mass] using others_integral (ι := ι) (fun _ => 1) measurable_const (integrable_const _)

def maxLaw (ι : Type*) [Fintype ι] := law (others ι)

omit [DecidableEq ι] in
instance maxLaw_prob : IsProbabilityMeasure (maxLaw ι) :=
  others_cell.law_prob (by rw [others_mass]; positivity)

omit [DecidableEq ι] [Nonempty ι] in
theorem maxLaw_lp : MemLp id 2 (maxLaw ι) := others_cell.law_lp

omit [DecidableEq ι] in
theorem maxLaw_mean : (∫ y, y ∂maxLaw ι) = price ι := by
  classical
  rw [maxLaw, others_cell.law_mean, others_mass,
    others_integral (ι := ι) (fun x => x) measurable_id coords_int]
  change price ι / q / (1/q) = _
  field_simp

omit [DecidableEq ι] in
theorem maxLaw_density (g : ℝ → ℝ) :
    (∫ y, g y ∂maxLaw ι) = ∫ y, q * bell y * others ι y * g y := by
  rw [maxLaw, others_cell.law_mean, others_mass, standard_real, normal_integral, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [div_eq_mul_inv, one_mul, inv_inv]
  ring
