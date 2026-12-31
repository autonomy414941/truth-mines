module

public import TruthMines.Results.FourierCritical.Choice

/-!
# Every frequency sees only a bounded number of layers at full strength
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.SlicingSharpness
open TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport

namespace Examples

open TruthMines.Core.Analysis.FourierTransport.Sharp Finset

variable {d N : ℕ} [NeZero d] {p q E t : ℝ} {U : ℕ → Pair d}

omit [NeZero d] in
lemma mixed_char (M : ℕ → Measure (Space d)) [∀ i, IsProbabilityMeasure (M i)]
    (N : ℕ) (hq : 0 < q) (ht : 0 ≤ t) (ξ : Space d) :
    charFun (diracMixture (layers M q N) t) ξ =
      t • ((∑ i ∈ range N, mass q i • charFun (M i) ξ) + residue q N • (1:ℂ)) +
      (ENNReal.ofReal (1-t)).toReal • (1:ℂ) := by
  have := layers_prob M hq N
  simp only [charFun_eq_integral_innerProbChar]
  rw [diracMixture_integral ((BoundedContinuousFunction.innerProbChar ξ).integrable (layers M q N)) ht,
    layers_integral M (N := N) hq (fun i _ => (BoundedContinuousFunction.innerProbChar ξ).integrable (M i))]
  simp only [BoundedContinuousFunction.innerProbChar_apply,inner_zero_left,Complex.ofReal_zero,zero_mul,Complex.exp_zero]

omit [NeZero d] in
lemma mixed_error (M P : ℕ → Measure (Space d)) [∀ i, IsProbabilityMeasure (M i)]
    [∀ i, IsProbabilityMeasure (P i)]
    (N : ℕ) (hq : 0 < q) (ht : 0 ≤ t) (ξ : Space d) :
    error (diracMixture (layers M q N) t) (diracMixture (layers P q N) t) ξ ≤ t *
      ∑ i ∈ range N, mass q i *
        ‖charFun (M i) ξ - charFun (P i) ξ‖ := by
  rw [error,mixed_char M N hq ht,mixed_char P N hq ht,add_sub_add_right_eq_sub,
    ← smul_sub,add_sub_add_right_eq_sub,← sum_sub_distrib,norm_smul,Real.norm_of_nonneg ht]
  apply mul_le_mul_of_nonneg_left _ ht
  refine (norm_sum_le ..).trans_eq (sum_congr rfl fun i _ => ?_)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (mass_pos_of_pos hq i).le]

lemma blend_char (M : ℕ → Law d) (N : ℕ) (hq : 0 < q) (ht : 0 ≤ t) (ξ : Space d) :
    charFun (blend M q t N) ξ =
      t • ((∑ i ∈ range N, mass q i • charFun (move i (M i)).μ ξ) + residue q N • (1:ℂ)) +
      (ENNReal.ofReal (1-t)).toReal • (1:ℂ) :=
  mixed_char (fun i => (move i (M i)).μ) N hq ht ξ

lemma blend_error (M P : ℕ → Law d) (N : ℕ) (hq : 0 < q) (ht : 0 ≤ t) (ξ : Space d) :
    error (blend M q t N) (blend P q t N) ξ ≤ t *
      ∑ i ∈ range N, mass q i *
        ‖charFun (move i (M i)).μ ξ - charFun (move i (P i)).μ ξ‖ :=
  mixed_error (fun i => (move i (M i)).μ) (fun i => (move i (P i)).μ) N hq ht ξ

omit [NeZero d] in
lemma Pattern.scaled_frequency {r : ℕ → ℝ} (h : Pattern U p r N) {i : ℕ} (hi : i < N)
    {a b s L : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hs : b ≤ s) (hk : s+b ≤ ⌈p⌉₊+1)
    (hL : 0 < L) (he : a * (r i ^ loss d * (L * r i)^s) = E) (ξ : Space d) :
    a * ‖(U i).diff (L • ξ)‖ ≤ 4 * E * ‖ξ‖^s * pulse ((L * r i * ‖ξ‖)^b) := by
  have hx := h.fourier i hi (L • ξ)
  rw [norm_smul,Real.norm_of_nonneg hL.le,← mul_assoc (r i),mul_comm _ L] at hx
  have hr := h.pos i
  have hp := mul_pos hL hr
  have hv := pulse_power (mul_nonneg hp.le (norm_nonneg ξ)) hb hs hk
  refine (mul_le_mul_of_nonneg_left (hx.trans
    (mul_le_mul_of_nonneg_left hv (by positivity))) ha).trans_eq ?_
  rw [Real.mul_rpow hp.le (norm_nonneg ξ),← he]
  ring

lemma Pattern.at_frequency {r : ℕ → ℝ} (h : Pattern U p r N) {i : ℕ} (hi : i < N)
    {a : ℝ} (ha : 0 ≤ a) (hb : a * (r i ^ loss d * (radius i * r i)^p) = E) (ξ : Space d) :
    a * ‖charFun (move i (U i).l).μ ξ - charFun (move i (U i).r).μ ξ‖ ≤
      4 * E * ‖ξ‖^p * pulse (radius i * r i * ‖ξ‖) := by
  rw [moved_error]
  simpa only [Real.rpow_one] using h.scaled_frequency hi ha zero_lt_one h.hp
    (add_le_add_left (Nat.le_ceil p) 1) (radius_pos' _) hb ξ

omit [NeZero d] in
lemma sum_frequencies (v A : ℕ → ℝ) (hv : ∀ i, 0 < v i)
    (hg : ∀ i, 2 * v i ≤ v (i+1)) (hE : 0 ≤ E) (ξ : Space d)
    (hA : ∀ i < N, A i ≤ 4 * E * ‖ξ‖^p * pulse (v i * ‖ξ‖)) :
    ∑ i ∈ range N, A i ≤ 24 * E * ‖ξ‖^p := by
  let u (i : ℕ) := v i * ‖ξ‖
  have hu (i : ℕ) : 0 ≤ u i := mul_nonneg (hv i).le (norm_nonneg _)
  have he (i : ℕ) : 2 * u i ≤ u (i+1) := by
    unfold u
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hg i) (norm_nonneg _)
  have hh := sum_le_sum (s := range N) fun i hi => hA i (mem_range.mp hi)
  rw [← Finset.mul_sum] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left (pulse_sum u hu he N) (by positivity))).trans_eq
    (by ring)

namespace Packed

variable (h : Packed U p q E N)
include h

lemma one_frequency {i : ℕ} (hi : i < N) (ξ : Space d) :
    mass q i * ‖charFun (move i (U i).l).μ ξ - charFun (move i (U i).r).μ ξ‖ ≤
      4 * (share q * E) * ‖ξ‖^p * pulse (physical p (loss d) q E i * ‖ξ‖) :=
  h.pattern.at_frequency hi (mass_pos_of_pos h.q_pos i).le (h.toGrid.fourier i) ξ

lemma uniform (ht : 0 ≤ t) :
    Uniform (blend (fun i => (U i).l) q t N) (blend (fun i => (U i).r) q t N) p (24*t*E) := by
  have he := h.pos
  have hs := share_pos_of_pos h.q_pos
  refine ⟨by positivity,fun ξ => ?_⟩
  refine (blend_error _ _ N h.q_pos ht ξ).trans ?_
  have hf := sum_frequencies _ _ h.physical_pos h.grow (mul_pos hs he).le ξ
    (fun i hi => h.one_frequency hi ξ)
  refine (mul_le_mul_of_nonneg_left hf ht).trans ?_
  have hb : share q ≤ 1 := sub_le_self _ (by positivity)
  exact (le_of_eq (by ring : _ = (24*t*E * ‖ξ‖^p) * share q)).trans
    (mul_le_of_le_one_right (by positivity) hb)

end Packed

end Examples

end TruthMines.FourierCritical
