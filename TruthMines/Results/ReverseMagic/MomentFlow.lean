module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-time control of probe and input defect operators

Conjugation preserves every zero commutator. The operator norm bound uses
only the number of terms failing to commute with a given test. All norms
of vectors are evaluated on a single vector held fixed along the flow.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ReverseMagic.Moment

open NormedSpace Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {ι : Type} [Fintype ι]

abbrev EndR (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

def flow (A B : EndR E) (t : ℝ) : EndR E :=
  exp (t • A) * B * exp (t • (-A))

theorem exp_cancel (A : EndR E) (t : ℝ) :
    exp (t • (-A)) * exp (t • A) = 1 := by
  let _ : NormedAlgebra ℚ (EndR E) := .restrictScalars ℚ ℝ (EndR E)
  rw [smul_neg, ← exp_add_of_commute (Commute.refl (t • A)).neg_left, neg_add_cancel, exp_zero]

omit [CompleteSpace E] in
@[simp] theorem flow_zero (A B : EndR E) : flow A B 0 = B := by
  simp [flow]

theorem flow_mul (A B C : EndR E) (t : ℝ) :
    flow A (B * C) t = flow A B t * flow A C t := by
  unfold flow
  simp only [mul_assoc]
  rw [← mul_assoc (exp (t • (-A))) (exp (t • A)), exp_cancel, one_mul]

theorem flow_deriv (A B : EndR E) (t : ℝ) :
    HasDerivAt (flow A B) (flow A (A * B - B * A) t) t := by
  have h := ((hasDerivAt_exp_smul_const A t).mul_const B).mul
    (hasDerivAt_exp_smul_const' (-A) t)
  unfold flow
  simp only [mul_assoc, Pi.mul_def, neg_mul, mul_neg, sub_eq_add_neg,
    add_mul, mul_add] at h ⊢
  exact h

theorem flow_continuous (A B : EndR E) : Continuous (flow A B) :=
  continuous_iff_continuousAt.mpr fun t => (flow_deriv A B t).continuousAt

def bracketSum (A : ι → EndR E) (B : EndR E) (S : Finset ι) (t : ℝ) : EndR E :=
  ∑ i ∈ S, (flow (∑ j, A j) (A i) t * flow (∑ j, A j) B t -
    flow (∑ j, A j) B t * flow (∑ j, A j) (A i) t)

theorem local_deriv (A : ι → EndR E) (B : EndR E) (S : Finset ι)
    (hc : ∀ i ∉ S, Commute (A i) B) (t : ℝ) :
    HasDerivAt (flow (∑ j, A j) B) (bracketSum A B S t) t := by
  let H := ∑ j, A j
  have e : bracketSum A B S t = flow H (H * B - B * H) t := by
    change (∑ i ∈ S, (flow H (A i) t * flow H B t - flow H B t * flow H (A i) t)) = _
    simp only [← flow_mul]
    have e₁ : H * B - B * H = ∑ i ∈ S, (A i * B - B * A i) := by
      unfold H
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      symm
      exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi =>
        sub_eq_zero.mpr (hc i hi).eq
    rw [e₁]
    simp only [flow, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul]
  rw [e]
  exact flow_deriv H B t

omit [CompleteSpace E] in
theorem local_norm (A : ι → EndR E) (B : EndR E) (S : Finset ι) (t : ℝ)
    (hA : ∀ i, ‖flow (∑ j, A j) (A i) t‖ ≤ 2)
    (hB : ‖flow (∑ j, A j) B t‖ ≤ 2) :
    ‖bracketSum A B S t‖ ≤ 8 * (S.card : ℝ) := by
  let H := ∑ j, A j
  unfold bracketSum
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ S, (8 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have e₁ : ‖flow H (A i) t * flow H B t‖ ≤ 2 * 2 :=
        (norm_mul_le _ _).trans (mul_le_mul (hA i) hB (norm_nonneg _) (by norm_num))
      have e₂ : ‖flow H B t * flow H (A i) t‖ ≤ 2 * 2 :=
        (norm_mul_le _ _).trans (mul_le_mul hB (hA i) (norm_nonneg _) (by norm_num))
      exact (norm_sub_le _ _).trans ((add_le_add e₁ e₂).trans (by norm_num))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem before_hit (A : ι → EndR E) (B : EndR E) (S : Finset ι)
    (hc : ∀ i ∉ S, Commute (A i) B) (hb : ‖B‖ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (hsmall : (S.card : ℝ) * t ≤ 1/100)
    (hA : ∀ z ∈ Icc 0 t, ∀ i, ‖flow (∑ j, A j) (A i) z‖ ≤ 2)
    (hB : ∀ z ∈ Icc 0 t, ‖flow (∑ j, A j) B z‖ ≤ 2) :
    ‖flow (∑ j, A j) B t‖ < 2 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun z (_ : z ∈ Icc (0:ℝ) t) => (local_deriv A B S hc z).hasDerivWithinAt)
    (fun z hz => local_norm A B S z (hA z (Ico_subset_Icc_self hz))
      (hB z (Ico_subset_Icc_self hz))) t (right_mem_Icc.mpr ht)
  rw [flow_zero, sub_zero] at h
  linarith only [h, hb, hsmall, norm_le_norm_sub_add (flow (∑ j, A j) B t) B]

theorem bound_family (A : ι → EndR E) (N : ι → Finset ι)
    (hc : ∀ i, ∀ j ∉ N i, Commute (A j) (A i)) (ha : ∀ i, ‖A i‖ ≤ 1)
    (T : ℝ) (hsmall : ∀ i, ((N i).card : ℝ) * T ≤ 1/100) :
    ∀ t ∈ Icc 0 T, ∀ i, ‖flow (∑ j, A j) (A i) t‖ ≤ 2 := by
  let H := ∑ j, A j
  let S := Icc 0 T ∩ ⋃ i, {t : ℝ | 2 ≤ ‖flow H (A i) t‖}
  have hs : IsCompact S := isCompact_Icc.inter_right
    (isClosed_iUnion_of_finite fun i =>
      isClosed_le continuous_const (flow_continuous H (A i)).norm)
  intro t ht i
  by_contra! h
  have hne : S.Nonempty := ⟨t, ht, mem_iUnion.mpr ⟨i,h.le⟩⟩
  obtain ⟨w,hw,hmin⟩ := hs.exists_isMinOn hne continuousOn_id
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw.2
  have hbound : ∀ z ∈ Icc 0 w, ∀ l, ‖flow H (A l) z‖ ≤ 2 := by
    intro z hz l
    by_contra! hbig
    have hzero : ‖flow H (A l) 0‖ < 2 := by rw [flow_zero]; linarith [ha l]
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc hz.1
      (flow_continuous H (A l)).norm.continuousOn
      (show (2:ℝ) ∈ Icc _ _ from ⟨hzero.le, hbig.le⟩)
    have hvS : v ∈ S :=
      ⟨⟨hv.1,hv.2.trans (hz.2.trans hw.1.2)⟩,mem_iUnion.mpr ⟨l,he.ge⟩⟩
    have hwv : w ≤ v := hmin hvS
    have e := le_antisymm hv.2 (hz.2.trans hwv)
    exact (ne_of_gt hbig) (e ▸ he)
  have hwsmall := (mul_le_mul_of_nonneg_left hw.1.2
    (Nat.cast_nonneg (α := ℝ) (N j).card)).trans (hsmall j)
  exact (not_lt_of_ge (show (2:ℝ) ≤ ‖flow H (A j) w‖ from hj))
    (before_hit A (A j) (N j) (hc j) (ha j) w hw.1.1 hwsmall hbound
      (fun z hz => hbound z hz j))

theorem bound_test (A : ι → EndR E) (B : EndR E) (S : Finset ι)
    (hc : ∀ i ∉ S, Commute (A i) B) (hb : ‖B‖ ≤ 1)
    (T : ℝ) (hsmall : (S.card : ℝ) * T ≤ 1/100)
    (hA : ∀ z ∈ Icc 0 T, ∀ i, ‖flow (∑ j, A j) (A i) z‖ ≤ 2) :
    ∀ t ∈ Icc 0 T, ‖flow (∑ j, A j) B t‖ ≤ 2 := by
  let H := ∑ j, A j
  let R := Icc 0 T ∩ {t : ℝ | 2 ≤ ‖flow H B t‖}
  have hr : IsCompact R := isCompact_Icc.inter_right
    (isClosed_le continuous_const (flow_continuous H B).norm)
  intro t ht
  by_contra! h
  obtain ⟨w,hw,hmin⟩ := hr.exists_isMinOn ⟨t,ht,h.le⟩ continuousOn_id
  have hbound : ∀ z ∈ Icc 0 w, ‖flow H B z‖ ≤ 2 := by
    intro z hz
    by_contra! hbig
    have hzero : ‖flow H B 0‖ < 2 := by rw [flow_zero]; linarith
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc hz.1
      (flow_continuous H B).norm.continuousOn
      (show (2:ℝ) ∈ Icc _ _ from ⟨hzero.le, hbig.le⟩)
    have hvR : v ∈ R := ⟨⟨hv.1,hv.2.trans (hz.2.trans hw.1.2)⟩, he.ge⟩
    have hwv : w ≤ v := hmin hvR
    have e := le_antisymm hv.2 (hz.2.trans hwv)
    exact (ne_of_gt hbig) (e ▸ he)
  have hwsmall := (mul_le_mul_of_nonneg_left hw.1.2
    (Nat.cast_nonneg (α := ℝ) S.card)).trans hsmall
  exact (not_lt_of_ge (show (2:ℝ) ≤ ‖flow H B w‖ from hw.2))
    (before_hit A B S hc hb w hw.1.1 hwsmall
      (fun z hz => hA z ⟨hz.1,hz.2.trans hw.1.2⟩) hbound)

end TruthMines.Results.ReverseMagic.Moment
