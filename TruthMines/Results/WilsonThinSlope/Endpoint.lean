module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Envelope


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma gap_left (t : ℝ) (a b : Block) :
    ‖blend t a b - a‖ = (1 - mix t) * ‖b-a‖ := by
  have h : blend t a b - a = (1 - mix t) • (b-a) := by
    rw [blend, smul_sub, sub_smul _ _ a, one_smul]
    abel
  rw [h,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (mix_le _))]

lemma gap_right (t : ℝ) (a b : Block) :
    ‖blend t a b - b‖ = mix t * ‖a-b‖ := by
  have h : blend t a b - b = mix t • (a-b) := by
    rw [blend, smul_sub, sub_smul, one_smul]
    abel
  rw [h,norm_smul,Real.norm_of_nonneg (mix_pos t).le]

lemma pair_error (g h : Axis → Jet) (a b c : Block) :
    ‖((g,a) : Parameters) - (h,b)‖ ≤ ‖g-h‖ + ‖a-c‖ + ‖c-b‖ := by
  rw [Prod.mk_sub_mk, Prod.norm_def]
  apply max_le
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
  · rw [add_assoc, ← sub_add_sub_cancel a c b]
    exact le_add_of_nonneg_of_le (norm_nonneg _) (norm_add_le _ _)

lemma endpoint_dist :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 2 ≤ n → ∀ k ∈ zone, k ≠ 0 →
      ‖state n k - leftEnd k‖ ≤ C * (‖k‖ + (1 - mix (width n * ‖k‖))) ∧
      ‖state n k - rightEnd n k‖ ≤ C * (‖k‖ + mix (width n * ‖k‖)) := by
  obtain ⟨B,hB,H⟩ := envelope
  obtain ⟨C,hC,F⟩ := central_bounds
  obtain ⟨D,hD,G⟩ := low_control
  obtain ⟨E,hE,J⟩ := high_control
  let K := C+D+E+2*B
  have hc : C+D ≤ K := by unfold K; linarith
  have hc' : C+E ≤ K := by unfold K; linarith
  have hb : B+B ≤ K := by unfold K; linarith
  refine ⟨K,by linarith,fun n hn k hk h0 => ?_⟩
  obtain ⟨hl,hh,_⟩ := H n hn k hk h0
  have hg := (F n hn k hk h0).2.2.2.2.2
  let t := width n * ‖k‖
  have ht := (mix_pos t).le
  have hs := sub_nonneg.mpr (mix_le t)
  constructor
  · refine (pair_error _ _ _ _ (low n k)).trans ?_
    rw [cov,gap_left]
    have hp := (norm_sub_le _ _).trans (add_le_add hh hl)
    refine (add_le_add (add_le_add hg (mul_le_mul_of_nonneg_left (hp.trans hb) hs))
      (G n hn k hk h0)).trans ?_
    rw [mul_add K]
    linarith [mul_le_mul_of_nonneg_right hc (norm_nonneg k)]
  · refine (pair_error _ _ _ _ (high n k)).trans ?_
    rw [cov,gap_right]
    have hp := (norm_sub_le _ _).trans (add_le_add hl hh)
    refine (add_le_add (add_le_add hg (mul_le_mul_of_nonneg_left (hp.trans hb) ht))
      (J n hn k hk)).trans ?_
    rw [mul_add K]
    linarith [mul_le_mul_of_nonneg_right hc' (norm_nonneg k)]

def coefficient (x : Parameters) := correction x.1 x.2

lemma coefficient_left {k : X} (h0 : k ≠ 0) :
    coefficient (leftEnd k) = -lead (direction k) :=
  flat_infrared (direction_unit h0)

lemma coefficient_right {n : ℕ} (hn : 2 ≤ n) {k : X} (h0 : k ≠ 0) :
    coefficient (rightEnd n k) = extra (direction k) := by
  have hp : 0 < gPart n := lt_of_lt_of_le (by norm_num) (gPart_lower hn)
  change correction _ (gPart n • eye) = _
  rw [← Complex.coe_smul, correction_scale (by exact_mod_cast hp.ne')]
  exact flat_intermediate (direction_unit h0)

lemma end_estimates :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 2 ≤ n → ∀ k ∈ zone, k ≠ 0 →
      |‖k‖^4 * constraint n k + lead (direction k)| ≤ C * (‖k‖ + (1-mix (width n*‖k‖))) ∧
      |‖k‖^4 * constraint n k - extra (direction k)| ≤ C * (‖k‖ + mix (width n*‖k‖)) := by
  obtain ⟨δ,B,hδ,H⟩ := uniform_good
  obtain ⟨C,hC,_,hL⟩ := correction_bounds hδ B
  obtain ⟨D,hD,F⟩ := endpoint_dist
  refine ⟨C*D, by positivity,fun n hn k hk h0 => ?_⟩
  obtain ⟨hs,hl,hr⟩ := H n hn k hk h0
  obtain ⟨ha,hb⟩ := F n hn k hk h0
  rw [cov_identity hn hk h0, ← sub_neg_eq_add, ← coefficient_left h0,
    ← coefficient_right hn h0, mul_assoc C, mul_assoc C]
  exact ⟨(hL _ hs _ hl).trans (mul_le_mul_of_nonneg_left ha hC.le),
    (hL _ hs _ hr).trans (mul_le_mul_of_nonneg_left hb hC.le)⟩

end

end TruthMines.Results.WilsonThinSlope
