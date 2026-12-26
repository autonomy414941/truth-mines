module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Alias


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def spinMajor (n : ℕ) (k : X) (h : Lattice) (i : Axis) : ℝ :=
  if h = 0 then 0 else (‖fine n k h‖^2)⁻¹ * aliasRatio n k h * ‖wave n k h i‖^2

lemma spin_major :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone, ∀ h ∈ aliases n, ∀ i j : Axis,
      ‖(amp n k h - flatAmp n k h) i j‖ ≤ C * (spinMajor n k h i + spinMajor n k h j) := by
  obtain ⟨C,hC,H⟩ := ray_estimates
  refine ⟨1+‖jetMul‖^2*C, by positivity, fun n hn k hk h hm i j => ?_⟩
  by_cases hh : h = 0
  · simp [hh, amp, flatAmp, spinMajor]
  have hb := (H _ _ _ (high_ray hn hk hm hh)).2.2.1
  have hr : 0 ≤ aliasRatio n k h := by unfold aliasRatio; positivity
  rw [amp_sub hh, Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (‖fine n k h‖^2)⁻¹)]
  simp only [spinMajor, ite_eq_right hh]
  refine (mul_le_mul_of_nonneg_left (sandwich_bound _ _ _ _) (by positivity)).trans ?_
  unfold ampInv
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
      (by positivity)) (by positivity)) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) (by positivity))
  exact le_of_eq (by ring)

def cutMean (n : ℕ) := gridMean n (cutoff n)

lemma cutMean_nn (n : ℕ) : 0 ≤ cutMean n := by
  rw [cutMean, gridMean, smul_eq_mul]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => cutoff_nn _ _)

lemma spin_total :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone, ∀ i : Axis,
      ((n:ℝ)^3)⁻¹ * ∑ h ∈ aliases n, spinMajor n k h i ≤ C * ‖k‖ * cutMean n := by
  obtain ⟨C,hC,H⟩ := energy_bound
  refine ⟨8*C, by positivity,fun n hn k hk i => ?_⟩
  rw [slice_sum i, cutMean, gridMean, smul_eq_mul, mul_left_comm _ ((n:ℝ)^3)⁻¹]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have h := mul_le_mul_of_nonneg_left (H i n hn _ (norm_range hk) (k i))
    (mul_nonneg (show (0:ℝ) ≤ 8*‖k‖ by positivity) (cutoff_nn n j))
  rw [show 8*C*‖k‖*cutoff n j = 8*‖k‖*cutoff n j*C by ring]
  refine le_trans ?_ h
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [spinMajor, wave, wire_in_slice]
  split
  · have := cutoff_nn n j
    positivity
  · exact mul_le_mul_of_nonneg_right (cutoff_fine hn hk hj ‹_›) (sq_nonneg _)

lemma spin_error :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone,
      ‖high n k - highFlat n k‖ ≤ C * ‖k‖ * cutMean n := by
  obtain ⟨C,hC,H⟩ := spin_major
  obtain ⟨D,hD,J⟩ := spin_total
  refine ⟨2*C*D,by positivity,fun n hn k hk => ?_⟩
  have := cutMean_nn n
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [high, highFlat, ← smul_sub, ← Finset.sum_sub_distrib, Pi.smul_apply,
    Pi.smul_apply, Finset.sum_apply, Finset.sum_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)^3)⁻¹)]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun h hh => H n hn k hk h hh i j)) (by positivity)) ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_left_comm, mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add (J n hn k hk i) (J n hn k hk j))
    hC.le).trans (le_of_eq (by ring))

end

end TruthMines.Results.WilsonThinSlope
