module

public import TruthMines.Results.Quantization.Objective

/-!
# First variation of the smoothed quantization objective
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def moved (c h : ι → E) (t : ℝ) (i : ι) := c i + t • h i

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem moved_zero (c h : ι → E) : moved c h 0 = c := by ext; simp [moved]

def speed (r : ℝ) (c h : ι → E) (t : ℝ) (x : E) (i : ι) :=
  ⟪h i,x⟫ - r*⟪c i,h i⟫ - t*(r*‖h i‖^2)

def slopeTerm (r : ℝ) (c h : ι → E) (t : ℝ) (i : ι) (x : E) :=
  speed r c h t x i * win (score r (moved c h t) x) i

def speedLimit (r : ℝ) (c h : ι → E) (M : ℝ) (i : ι) (x : E) :=
  ‖h i‖ * ‖x‖ + |r*⟪c i,h i⟫| + M * |r*‖h i‖^2|

omit [Fintype ι] [DecidableEq ι] in
theorem speed_bound (r : ℝ) (c h : ι → E) {t M : ℝ} (ht : |t| ≤ M) (x : E) (i : ι) :
    ‖speed r c h t x i‖ ≤ speedLimit r c h M i x := by
  rw [Real.norm_eq_abs]
  unfold speed speedLimit
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (abs_real_inner_le_norm ..) le_rfl)) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

theorem slopeTerm_bound (r : ℝ) (c h : ι → E) {t M : ℝ} (ht : |t| ≤ M) (x : E) (i : ι) :
    ‖slopeTerm r c h t i x‖ ≤ speedLimit r c h M i x := by
  rw [slopeTerm, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((win_weight i).norm_le _)).trans
    (speed_bound r c h ht x i)

omit [Fintype ι] [DecidableEq ι] in
theorem moved_deriv (r : ℝ) (c h : ι → E) (x : E) (t : ℝ) (i : ι) :
    HasDerivAt (fun z => score r (moved c h z) x i) (speed r c h t x i) t := by
  unfold score moved speed
  simp only [inner_add_left, real_inner_smul_left, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_right]
  have h1 := ((hasDerivAt_id' t).mul_const ⟪h i,x⟫).const_add ⟪c i,x⟫
  have h2 := ((((hasDerivAt_id' t).mul_const ⟪c i,h i⟫).const_mul 2).const_add
    (‖c i‖^2)).fun_add (((hasDerivAt_id' t).fun_pow 2).mul_const (‖h i‖^2))
  refine (h1.fun_sub ((h2.const_mul r).div_const 2)).congr_deriv ?_
  norm_num
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

omit [Fintype ι] [DecidableEq ι] in
theorem limit_lp (r : ℝ) (c h : ι → E) (M : ℝ) (i : ι) : MemLp (speedLimit r c h M i) 2 γ :=
  (((IsGaussian.memLp_two_id (μ := γ)).norm.const_mul ‖h i‖).add
    (memLp_const |r*⟪c i,h i⟫|)).add (memLp_const _)

theorem slopeTerm_int (r : ℝ) (c h : ι → E) (t : ℝ) (i : ι) :
    Integrable (slopeTerm r c h t i) γ :=
  ((limit_lp r c h |t| i).integrable (by norm_num)).mono'
    (by unfold slopeTerm speed; apply Continuous.aestronglyMeasurable; fun_prop)
    (ae_of_all _ fun x => slopeTerm_bound r c h le_rfl x i)

def changeValue (r : ℝ) (c h : ι → E) (t : ℝ) :=
  ∑ i, ∫ x, slopeTerm r c h t i x ∂γ

variable [Nonempty ι]

theorem objective_deriv (r : ℝ) (c h : ι → E) (t : ℝ) :
    HasDerivAt (fun s => objective r (moved c h s)) (changeValue r c h t) t := by
  let G := fun s x => ∑ i, slopeTerm r c h s i x
  have hi (s : ℝ) : Integrable (G s) γ := integrable_finsetSum _ (fun i _ => slopeTerm_int ..)
  have he (s : ℝ) (x : E) :
      HasDerivAt (fun z => smooth (score r (moved c h z) x)) (G s x) s :=
    smooth_deriv (v := fun u => speed r c h u x) (fun _ => by unfold speed; fun_prop)
      (moved_deriv r c h x) s
  have hu : Ioo (-(|t|+1)) (|t|+1) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
  have hm := integrable_finsetSum Finset.univ fun i _ =>
    (limit_lp r c h (|t|+1) i).integrable (by norm_num)
  unfold changeValue
  rw [← integral_finsetSum _ (fun i _ => slopeTerm_int r c h t i)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => smooth (score r (moved c h u) x)) (F' := G) hu
    (Eventually.of_forall fun _ => (smooth_int ..).aestronglyMeasurable)
    (smooth_int ..) (hi t).aestronglyMeasurable ?_ hm
    (ae_of_all _ fun x s _ => he s x)).2
  exact ae_of_all _ fun x s hs => (norm_sum_le _ _).trans (sum_le_sum
    fun i _ => slopeTerm_bound r c h (abs_le.mpr ⟨hs.1.le, hs.2.le⟩) x i)

def Best (r : ℝ) (c : ι → E) := ∀ b : ι → E, objective r b ≤ objective r c

theorem Best.first {r : ℝ} {c : ι → E} (hc : Best r c) (h : ι → E) :
    changeValue r c h 0 = 0 := by
  have hm : IsLocalMax (fun t => objective r (moved c h t)) 0 :=
    Eventually.of_forall fun t => by simpa using hc (moved c h t)
  exact hm.hasDerivAt_eq_zero (objective_deriv ..)

end TruthMines.Results.Quantization
