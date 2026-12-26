module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.WireBounds


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma sample_mul {n : ℕ} (hn : 2 ≤ n) (x : ℝ) (j : ℤ) :
    phase (n * sample n x j) = phase x := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [sample, mul_div_cancel₀ _ hn', phase_add, phase_two_pi, mul_one]

lemma dft_by_parts {n : ℕ} (hn : 2 ≤ n) (x : ℝ) (j : ℤ) (v : ℕ → Jet) :
    let p := sample n x j
    (n:ℂ) • (1-phase p) • dft n p v =
      (v 0 - phase x • v n) +
      ∑ a ∈ Finset.range n, phase (((a:ℝ)+1)*p) • (v (a+1)-v a) := by
  intro p
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have ht := Finset.sum_range_sub' (fun a : ℕ => phase (a*p) • v a) n
  simp only [Nat.cast_zero, zero_mul, phase_zero, one_smul, Nat.cast_add, Nat.cast_one,
    sample_mul hn, p] at ht
  rw [dft, smul_comm, smul_inv_smul₀ hn', Finset.smul_sum, ← ht,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sub_smul, one_smul, smul_smul, smul_sub]
  rw [show phase p * phase (a*p) = phase (((a:ℝ)+1)*p) by
    rw [← phase_add]; congr 1; ring]
  abel

lemma phase_diff_seed {C : ℝ} {v w : Jet} {x r : ℝ}
    (hd : ‖v-w‖ ≤ C*r) (hw : ‖w‖ ≤ C) (hx : |x| ≤ r) :
    ‖v - phase x • w‖ ≤ 2*C*r := by
  have h : v - phase x • w = (v-w) + (1-phase x) • w := by
    rw [sub_smul, one_smul]
    abel
  rw [h]
  apply (norm_add_le _ _).trans
  rw [norm_smul, show 2*C*r = C*r+r*C by ring]
  exact add_le_add hd (mul_le_mul ((phase_move x).trans hx) hw
    (norm_nonneg _) ((abs_nonneg x).trans hx))

lemma concentration :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Axis, ∀ n : ℕ, 2 ≤ n → ∀ r ∈ Icc 0 (2*π),
      ∀ x : ℝ, |x| ≤ r → ∀ j : ℤ,
      ‖1 - phase (sample n x j)‖ * ‖series i n r x j‖ ≤ C*r/n := by
  obtain ⟨C,hC,hB,hL⟩ := seed_bound
  refine ⟨3*C,by positivity,fun i n hn r hr x hx j => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  let v := strokes i n r
  have hr0 := hr.1
  rw [le_div_iff₀ hn', mul_comm, series, ← norm_smul,
    ← Complex.norm_of_nonneg hn'.le, ← norm_smul, Complex.ofReal_natCast, dft_by_parts hn]
  apply (norm_add_le _ _).trans
  have hd : ‖v 0 - v n‖ ≤ C*r := by
    have h := hL i _ (arg_mem hn hr (Nat.zero_le n)) _ (arg_mem hn hr le_rfl)
    simpa [v, strokes, mul_div_cancel₀ _ hn'.ne', abs_of_nonneg hr0] using h
  have hb := phase_diff_seed hd (hB i _ (arg_mem hn hr le_rfl)) hx
  rw [show 3*C*r = 2*C*r + n * (C*(r/n)) by field_simp; ring]
  refine add_le_add hb ((norm_sum_le _ _).trans ?_)
  rw [show (n:ℝ) * (C*(r/n)) = ∑ _ ∈ Finset.range n, C*(r/n) by simp]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [norm_smul, phase_norm, one_mul]
  have ha' := Finset.mem_range.mp ha
  refine (hL i _ (arg_mem hn hr ha') _ (arg_mem hn hr ha'.le)).trans ?_
  rw [Nat.cast_succ, add_mul, one_mul, add_sub_cancel_left,
    abs_of_nonneg (by positivity : 0 ≤ r/n)]
end

end TruthMines.Results.WilsonThinSlope
