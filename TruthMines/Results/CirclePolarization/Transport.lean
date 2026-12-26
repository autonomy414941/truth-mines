module

public import TruthMines.Results.CirclePolarization.Gaps
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Disintegrating angular measure by the value of the cotangent sum
-/

@[expose] public section

open Filter MeasureTheory Set Real Finset

noncomputable section

namespace TruthMines.CirclePolarization

variable {n : ℕ} [NeZero n] {a w : Fin n → ℝ} {f : ℝ → ℝ}

/-- The contribution of a single inverse branch, including its Jacobian. -/
def branch (w a : Fin n → ℝ) (f : ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  f (root w a i t) / slope w a (root w a i t)

theorem Cyclic.substitute (ha : Cyclic a) (hw : ∀ i, 0 < w i) (f : ℝ → ℝ) (i : Fin n) :
    (Integrable (branch w a f i) ↔
      IntervalIntegrable f volume (node a i.castSucc) (node a i.succ)) ∧
    (∫ t, branch w a f i t) = ∫ y in node a i.castSucc..node a i.succ, f y := by
  have hd : ∀ y ∈ gap a i, HasDerivWithinAt (phase w a) (slope w a y) (gap a i) y :=
    fun y hy => (phase_deriv w (ha.regular hy)).hasDerivWithinAt
  have him : phase w a '' gap a i = Set.univ := eq_univ_of_forall (ha.surj hw i)
  have he : EqOn (fun y => |slope w a y| • branch w a f i (phase w a y)) f (gap a i) := by
    intro y hy
    have hs := slope_pos hw (ha.regular hy)
    simp only [branch, ha.root_phase hw hy, abs_of_pos hs, smul_eq_mul, mul_div_cancel₀ _ hs.ne']
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd
    (ha.gap_strict hw i).injOn (branch w a f i)
  have hj := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd
    (ha.gap_strict hw i).injOn (branch w a f i)
  unfold gap at him he
  rw [him, integrableOn_univ] at hi
  rw [him, setIntegral_univ, setIntegral_congr_fun measurableSet_Ioo he] at hj
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (ha.gap_lt i).le,
    intervalIntegral.integral_of_le (ha.gap_lt i).le, integral_Ioc_eq_integral_Ioo, hi]
  exact ⟨⟨fun h => h.congr_fun he measurableSet_Ioo, fun h => h.congr_fun he.symm measurableSet_Ioo⟩,
    hj⟩

private theorem Cyclic.on_gap (ha : Cyclic a) (hf : IntervalIntegrable f volume (a 0) (a 0 + π))
    (i : Fin n) : IntervalIntegrable f volume (node a i.castSucc) (node a i.succ) := by
  apply hf.mono_set
  rw [uIcc_of_le (ha.gap_lt i).le, uIcc_of_le (le_add_of_nonneg_right pi_pos.le)]
  have hu := ha.node_strict.monotone (Fin.le_last i.succ)
  rw [node_last] at hu
  rw [node_cast]
  exact Icc_subset_Icc (ha.lower i) hu

omit [NeZero n] in
private lemma join_intervals {g : Fin (n + 1) → ℝ}
    (hi : ∀ i : Fin n, IntervalIntegrable f volume (g i.castSucc) (g i.succ)) :
    ∀ j, IntervalIntegrable f volume (g 0) (g j) := by
  intro j
  induction j using Fin.induction with
  | zero => exact IntervalIntegrable.refl
  | succ i ih => exact ih.trans (hi i)

/-- Integrability can be checked one branch at a time on the real line. -/
theorem Cyclic.integrable_iff (ha : Cyclic a) (hw : ∀ i, 0 < w i) :
    IntervalIntegrable f volume (a 0) (a 0 + π) ↔ ∀ i, Integrable (branch w a f i) := by
  constructor
  · exact fun hf i => (ha.substitute hw f i).1.mpr (ha.on_gap hf i)
  · intro h
    have hi := join_intervals (g := node a) (fun i => (ha.substitute hw f i).1.mp (h i))
    simpa using hi (Fin.last n)

/-- Integrate a test function by summing its contributions at a common level. -/
theorem Cyclic.transport (ha : Cyclic a) (hw : ∀ i, 0 < w i)
    (hf : IntervalIntegrable f volume (a 0) (a 0 + π)) :
    Integrable (fun t => ∑ i, branch w a f i t) ∧
    (∫ y in a 0..a 0 + π, f y) = ∫ t, ∑ i, branch w a f i t := by
  have hi := (ha.integrable_iff hw).mp hf
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  let F (i : Fin (n + 1)) := ∫ y in node a 0..node a i, f y
  have hF (i : Fin n) : (∫ t, branch w a f i t) = F i.succ - F i.castSucc := by
    rw [(ha.substitute hw f i).2, eq_sub_iff_add_eq, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (join_intervals (ha.on_gap hf) _) (ha.on_gap hf i)
  simp_rw [hF, sum_sub_distrib]
  have H := (Fin.sum_univ_succ F).symm.trans (Fin.sum_univ_castSucc F)
  have h0 : F 0 = 0 := by simp [F]
  rw [h0, zero_add] at H
  rw [H, add_sub_cancel_left]
  simp [F]

end TruthMines.CirclePolarization
