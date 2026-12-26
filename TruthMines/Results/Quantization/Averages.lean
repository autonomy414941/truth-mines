module

public import TruthMines.Results.Quantization.Integration
public import TruthMines.Results.Quantization.Comparison

/-!
# Gaussian averages and the first variation in reflected gap coordinates
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

def prob (r : ℝ) (c : ι → E) (i : ι) :=
  ∫ x, win (score r c x) i ∂γ

def edge (r : ℝ) (c : ι → E) (i j : ι) := face r c i j 0 0

def degree (r : ℝ) (c : ι → E) (i : ι) := ∑ k ∈ others i, edge r c i k

def diag (r : ℝ) (c : ι → E) (i : ι) := r * prob r c i - degree r c i

def excess (r : ℝ) (c : ι → E) (i j : ι) :=
  ∫ x, (score r c x i - score r c x j) * win (score r c x) i ∂γ

def weighted (r : ℝ) (c : ι → E) (i j : ι) (s : ℝ) :=
  ∫ x, (score r c x i - score r c x j) * joint (score r c x) i j 0 s ∂γ

def rate (c : ι → E) (i j : ι) := 1 - 2/width c i j

def change (r : ℝ) (c : ι → E) (i j : ι) (s : ℝ) :=
  rate c i j * (s * face r c i j 0 s) - weighted r c i j s

omit [BorelSpace E] in
theorem edge_symm (r : ℝ) (c : ι → E) (i j : ι) :
    edge r c i j = edge r c j i := face_symm ..

theorem edge_pos (r : ℝ) (c : ι → E) (i j : ι) : 0 < edge r c i j := face_pos ..

theorem prob_pos (r : ℝ) (c : ι → E) (i : ι) : 0 < prob r c i :=
  ((win_weight i).comp (continuous_score r c)).mean_pos

omit [Fintype ι] [DecidableEq ι] in
theorem score_int (r : ℝ) (c : ι → E) (i : ι) :
    Integrable (fun x => score r c x i) γ :=
  (IsGaussian.integrable_dual _ (innerSL ℝ (c i))).sub (integrable_const _)

omit [Fintype ι] [DecidableEq ι] in
theorem score_diff_int (r : ℝ) (c : ι → E) (i j : ι) :
    Integrable (fun x => score r c x i - score r c x j) γ :=
  (score_int r c i).sub (score_int r c j)

theorem excess_int (r : ℝ) (c : ι → E) (i j : ι) :
    Integrable (fun x => (score r c x i - score r c x j) * win (score r c x) i) γ :=
  (score_diff_int r c i j).mul_bdd
    ((win_weight i).comp (continuous_score r c)).cont.aestronglyMeasurable
    (ae_of_all _ ((win_weight i).comp (continuous_score r c)).norm_le)

theorem weighted_int (r : ℝ) (c : ι → E) (i j : ι) (s : ℝ) :
    Integrable (fun x => (score r c x i - score r c x j) * joint (score r c x) i j 0 s) γ :=
  (score_diff_int r c i j).mul_bdd
    (joint_weight i j (continuous_score r c) (continuous_const (y := 0))
      (continuous_const (y := s))).cont.aestronglyMeasurable
    (ae_of_all _ (joint_weight i j (continuous_score r c) (continuous_const (y := 0))
      (continuous_const (y := s))).norm_le)

theorem weighted_mass (r : ℝ) (c : ι → E) {i j : ι} (h : i ≠ j) :
    IntegrableOn (weighted r c i j) (Ioi 0) ∧ tail (weighted r c i j) 0 = excess r c i j := by
  apply positive_swap (F := fun x => joint (score r c x) i j 0)
    (k := fun x => score r c x i - score r c x j) (M := fun x => win (score r c x) i)
    (by apply Continuous.measurable; fun_prop) (fun _ _ _ => (factor_weight ..).mean_pos.le)
    (fun _ => (joint_mass h _).1) (fun _ => (joint_mass h _).2) (excess_int ..)

theorem face_moment (r : ℝ) (c : ι → E) {i j : ι} (h : i ≠ j) :
    IntegrableOn (fun s => s * face r c i j 0 s) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), s * face r c i j 0 s) = edge r c i j + degree r c i + excess r c i j := by
  let A (k : ι) (x : E) := tie (score r c x) i k
  let B (x : E) := (score r c x i - score r c x j) * win (score r c x) i
  have ha (k : ι) : Integrable (A k) γ :=
    ((tie_weight i k).comp (continuous_score r c)).integ
  have hb : Integrable B γ := excess_int ..
  have hi := integrable_finsetSum (others i) (fun k _ => ha k)
  have he := plain_swap (F := fun x s => s * joint (score r c x) i j 0 s)
    (by apply Continuous.measurable; fun_prop)
    (fun _ _ hs => (mul_pos hs (factor_weight ..).mean_pos).le)
    (fun _ => (joint_moment h _).1) (fun x => (joint_moment h (score r c x)).2)
    (((ha j).fun_add hi).fun_add hb)
  simp only [integral_const_mul] at he
  refine ⟨he.1, he.2.trans ?_⟩
  change (∫ x, A j x + (∑ k ∈ others i, A k x) + B x ∂γ) = _
  rw [integral_add ((ha j).fun_add hi) hb, integral_add (ha j) hi,
    integral_finsetSum (others i) (fun k _ => ha k)]
  rfl

theorem change_int (r : ℝ) (c : ι → E) {i j : ι} (h : i ≠ j) :
    IntegrableOn (change r c i j) (Ioi 0) :=
  ((face_moment r c h).1.const_mul _).sub (weighted_mass r c h).1

theorem change_mass (r : ℝ) (c : ι → E) {i j : ι} (h : i ≠ j)
    (he : excess r c i j = r * prob r c i * ‖c i-c j‖^2 / 2) :
    tail (change r c i j) 0 = rate c i j * (edge r c i j - diag r c i) := by
  unfold tail change
  rw [integral_sub ((face_moment r c h).1.const_mul _) (weighted_mass r c h).1,
    integral_const_mul, (face_moment r c h).2, show (∫ s in Ioi (0:ℝ), weighted r c i j s) =
      _ from (weighted_mass r c h).2, he]
  unfold rate diag width
  have hp : 0 < 2+‖c i-c j‖^2 := by positivity
  field_simp
  ring

theorem average_deriv (r : ℝ) (c : ι → E) (i j : ι) {v w : ℝ → ℝ} {a b : ℝ}
    (hv : ∀ z, HasDerivAt v a z) (hw : ∀ z, HasDerivAt w b z) (z : ℝ) :
    HasDerivAt (fun t => face r c i j (v t) (w t))
      (∫ x, flux (score r c x) i j (v z) (w z) a b ∂γ) z :=
  bounded_deriv (f := fun t x => joint (score r c x) i j (v t) (w t))
    (g := fun t x => flux (score r c x) i j (v t) (w t) a b)
    (fun _ => (joint_weight _ _ (continuous_score _ _) continuous_const continuous_const).integ)
    (fun _ => (continuous_flux i j a b (continuous_score r c) continuous_const
      continuous_const).measurable)
    (fun _ _ => flux_bound ..) (fun _ _ => joint_deriv _ i j hv hw _)

theorem face_axis (r : ℝ) (c : ι → E) {i j : ι} (h : i ≠ j) : Axis (face r c i j 0) := by
  refine ⟨fun s => (average_deriv r c i j (fun z => hasDerivAt_const z 0)
    hasDerivAt_id' s).differentiableAt, face_pos r c i j 0, ?_, ?_⟩
  · exact (plain_swap (F := fun x => joint (score r c x) i j 0)
      (by apply Continuous.measurable; fun_prop)
      (fun _ _ _ => (factor_weight ..).mean_pos.le)
      (fun _ => (joint_mass h _).1) (fun _ => (joint_mass h _).2)
      (((win_weight i).comp (continuous_score r c)).integ (μ := γ))).1
  have hd (y : ι → ℝ) : Tendsto (joint y i j 0) atTop (𝓝 0) := by
    have H := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ)) (μ := normal)
      (F := fun s u => factor y i j 0 s u) (f := fun _ => 0) (fun _ => 1)
      (Eventually.of_forall fun _ => (factor_weight ..).cont.aestronglyMeasurable)
      (Eventually.of_forall fun _ => ae_of_all _ (factor_weight ..).norm_le)
      (integrable_const _) (ae_of_all _ fun u => by
        simpa only [factor, add_zero, ← sub_sub, zero_mul] using
          (bell_down (u+y i-y j)).mul_const (wall (rest i j) y (u+y i)))
    simpa only [integral_zero] using! H
  have he := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ)) (μ := γ)
    (F := fun s x => joint (score r c x) i j 0 s) (f := fun _ => 0) (fun _ => 1)
    (Eventually.of_forall fun _ => (joint_weight _ _ (continuous_score _ _) continuous_const
      continuous_const).cont.aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ (joint_weight _ _ (continuous_score _ _)
      continuous_const continuous_const).norm_le)
    (integrable_const _) (ae_of_all _ fun _ => hd _)
  simpa only [integral_zero] using! he

theorem change_cont (r : ℝ) (c : ι → E) {i j : ι} (h : i ≠ j) :
    Continuous (change r c i j) := by
  have hw : Continuous (weighted r c i j) := by
    apply continuous_of_dominated (F := fun s x =>
      (score r c x i - score r c x j) * joint (score r c x) i j 0 s)
      _ _ (score_diff_int r c i j).norm _
    · exact fun _ => (weighted_int r c i j _).aestronglyMeasurable
    · intro s
      apply ae_of_all
      intro x
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((joint_weight i j (continuous_score r c)
        (continuous_const (y := 0)) (continuous_const (y := s))).norm_le x)
    · exact ae_of_all _ fun _ => by fun_prop
  exact (continuous_const.mul (continuous_id.mul (face_axis r c h).diff.continuous)).sub hw

end TruthMines.Results.Quantization
