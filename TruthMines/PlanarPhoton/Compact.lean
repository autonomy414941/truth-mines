import TruthMines.PlanarPhoton.Operator
import TruthMines.PlanarPhoton.Trace

/-!
# Compactness by approximation in the image space

For a symmetric kernel the sum of squared norms on basis vectors equals
the squared kernel norm. Its tails bound the squared operator-norm error
of projecting the output onto finitely many basis vectors.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real
open scoped InnerProductSpace

variable {ι : Type} (b : HilbertBasis ι ℝ H) (T : H →L[ℝ] H)

private def part (s : Finset ι) : H →L[ℝ] H :=
  ∑ i ∈ s, ((innerSL ℝ (b i)).comp T).smulRight (b i)

private theorem part_compact (s : Finset ι) : IsCompactOperator (part b T s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [part, Finset.sum_empty]
    exact isCompactOperator_zero
  | @insert i s hi ih =>
    have hc : IsCompactOperator (((innerSL ℝ (b i)).comp T).smulRight (b i)) :=
      (isCompactOperator_of_locallyCompactSpace_dom ((innerSL ℝ (b i)).comp T)).clm_comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))
    rw [part, Finset.sum_insert hi]
    exact hc.add ih

private theorem part_coeff [DecidableEq ι] (s : Finset ι) (i : ι) (x : H) :
    ⟪b i, (T-part b T s) x⟫_ℝ = if i ∈ s then 0 else ⟪b i,T x⟫_ℝ := by
  simp only [part, sub_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_sub_right, inner_sum,
    real_inner_smul_right]
  have e (j : ι) : ⟪b i, b j⟫_ℝ = if j = i then 1 else 0 := by
    split_ifs with h
    · simp [h, b.orthonormal.norm_eq_one]
    · exact b.orthonormal.inner_eq_zero (Ne.symm h)
  simp_rw [e]
  by_cases h : i ∈ s <;> simp [h]

private theorem estimate (hs : T.IsSymmetric) {C : ℝ} (hc : HasSum (fun i => ‖T (b i)‖^2) C)
    (s : Finset ι) (x : H) :
    ‖(T-part b T s) x‖^2 ≤ (C - ∑ i ∈ s, ‖T (b i)‖^2) * ‖x‖^2 := by
  classical
  let y := (T-part b T s) x
  have hh : HasSum (fun i => if i ∈ s then ‖T (b i)‖^2 else 0) (∑ i ∈ s, ‖T (b i)‖^2) := by
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι) (s := s)
      (f := fun i => if i ∈ s then ‖T (b i)‖^2 else 0) (fun i hi => ite_eq_right hi)
    simpa using this
  rw [← real_inner_self_eq_norm_sq]
  apply hasSum_le _ (b.hasSum_inner_mul_inner y y) ((hc.sub hh).mul_right _)
  intro i
  rw [real_inner_comm (b i) y]
  unfold y
  rw [part_coeff]
  by_cases h : i ∈ s
  · simp [h]
  · simp only [h, ↓reduceIte, sub_zero, ← sq, ← mul_pow]
    have he : ⟪b i, T x⟫_ℝ = ⟪T (b i), x⟫_ℝ := (hs _ _).symm
    rw [he]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ ‖T (b i)‖ * ‖x‖)]
                           exact norm_inner_le_norm (𝕜 := ℝ) _ _)

private theorem compact_of_sum (hs : T.IsSymmetric) {C : ℝ}
    (hc : HasSum (fun i => ‖T (b i)‖^2) C) : IsCompactOperator T := by
  refine isCompactOperator_of_tendsto (l := atTop) (F := part b T) ?_
    (Eventually.of_forall (part_compact b T))
  rw [Metric.tendsto_nhds]
  intro ε he
  have small := hc.eventually (lt_mem_nhds (show C - (ε/2)^2 < C by nlinarith))
  filter_upwards [small] with s h
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ ε/2) ?_)
    (by linarith)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (estimate b T hs hc s x).trans (mul_le_mul_of_nonneg_right
    (by change C - (ε/2)^2 < ∑ i ∈ s, ‖T (b i)‖^2 at h; linarith) (sq_nonneg _))

theorem Curve.compact_log {z : ℝ → ℂ} (h : Curve z) : IsCompactOperator h.L := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ H
  have ha := Sq.basis_expansion b (k := logChord z) (l := logChord z) h.log_mem h.log_mem
  simp only [real_inner_self_eq_norm_sq] at ha
  exact compact_of_sum b h.L h.L_symm ha

end TruthMines.PlanarPhoton
