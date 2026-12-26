module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Summation


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma band_abs {n : ℕ} {j : ℤ} (hj : j ∈ band n) :
    |(j:ℝ)| ≤ n/2 := by
  rw [abs_le]
  have h := Finset.mem_Icc.mp hj
  constructor
  · have h' : -(n:ℝ) ≤ 2*j := by exact_mod_cast (by omega : -(n:ℤ) ≤ 2*j)
    linarith
  · have h' : 2*(j:ℝ) ≤ n := by exact_mod_cast (by omega : 2*j ≤ (n:ℤ))
    linarith

lemma baseline {n : ℕ} (hn : 2 ≤ n) (j : ℤ) (hj : j ∈ band n) :
    dft n (sample n 0 j) (fun _ => atom 1) = if j = 0 then atom 1 else 0 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc : (n:ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  split_ifs with h
  · subst j
    simp [sample, dft, phase_zero, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc]
  have h₁ : sample n 0 j ≠ 0 := by
    rw [sample, zero_add]
    exact div_ne_zero (mul_ne_zero (by positivity) (by exact_mod_cast h)) hn'.ne'
  have h₂ : |sample n 0 j| < 2*π := by
    rw [sample, zero_add, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2*π),
      abs_of_pos hn', div_lt_iff₀ hn']
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt (band_abs hj) (by linarith)) (by positivity)
  have h₃ := dft_by_parts hn 0 j (fun _ => atom 1)
  simp only [phase_zero, one_smul, sub_self, smul_zero, Finset.sum_const_zero, add_zero,
    smul_smul] at h₃
  exact (smul_eq_zero.mp h₃).resolve_left (mul_ne_zero hc (sub_ne_zero.mpr (phase_ne h₁ h₂).symm))

def displaced (i : Axis) (n : ℕ) (r x : ℝ) (a : ℕ) : Jet :=
  phase (a * (x/n)) • strokes i n r a - atom 1

lemma series_shift {n : ℕ} (hn : 2 ≤ n) (i : Axis) (r x : ℝ) {j : ℤ} (hj : j ∈ band n) :
    series i n r x j - (if j = 0 then atom 1 else 0) =
      dft n (sample n 0 j) (displaced i n r x) := by
  rw [← baseline hn j hj, series, dft, dft, dft, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [displaced, smul_sub, smul_smul, ← phase_add]
  have h : a * sample n 0 j + a * (x/n) = a * sample n x j := by unfold sample; ring
  rw [h]

lemma displaced_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Axis, ∀ n : ℕ, 2 ≤ n → ∀ r ∈ Icc 0 (2*π),
      ∀ x : ℝ, |x| ≤ r → ∀ a ∈ Finset.range n, ‖displaced i n r x a‖ ≤ C*r := by
  obtain ⟨C,hC,hB,hL⟩ := seed_bound
  refine ⟨2*C,by positivity,fun i n hn r hr x hx a ha => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ha' : (a:ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp ha).le
  have h₀ : (0:ℝ) ∈ Icc 0 (2*π) := ⟨le_rfl,by positivity⟩
  have hr₀ := hr.1
  have h₁ := arg_mem hn hr (Finset.mem_range.mp ha).le
  have h₂ : (a:ℝ) * (r/n) ≤ r := by
    rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm r]
    gcongr
  rw [displaced, norm_sub_rev, ← seed_zero i]
  apply phase_diff_seed _ (hB i _ h₁)
  · rw [abs_mul, abs_div, abs_of_pos hn', abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_trans (by gcongr) h₂
  · refine (hL i 0 h₀ _ h₁).trans ?_
    rw [zero_sub, abs_neg, abs_of_nonneg h₁.1]
    gcongr

lemma wire_origin :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Axis, ∀ n : ℕ, 2 ≤ n → ∀ r ∈ Icc 0 (2*π),
      ∀ x : ℝ, |x| ≤ r → ‖series i n r x 0 - atom 1‖ ≤ C*r ∧
        ∑ j ∈ (band n).erase 0, ‖series i n r x j‖^2 ≤ C^2*r^2 := by
  obtain ⟨C,hC,h⟩ := displaced_bound
  refine ⟨4*C,by positivity,fun i n hn r hr x hx => ?_⟩
  have hb := dft_bound hn 0 (h i n hn r hr x hx)
  have hc : ∑ j ∈ band n, ‖series i n r x j - (if j=0 then atom 1 else 0)‖^2 ≤
      (4*C*r)^2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun j hj => ?_))) (hb.trans ?_)
    · rw [series_shift hn i r x hj]
    · nlinarith [sq_nonneg (C*r)]
  constructor
  · apply le_of_sq_le_sq _ (by have := hr.1; positivity)
    simpa using (Finset.single_le_sum (f := fun j => ‖series i n r x j -
      (if j=0 then atom 1 else 0)‖^2) (fun _ _ => sq_nonneg _) (band_zero n)).trans hc
  · rw [← mul_pow]
    refine le_trans ?_ hc
    rw [← Finset.sum_erase_add _ _ (band_zero n)]
    refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
    refine Finset.sum_le_sum fun j hj => ?_
    rw [ite_eq_right (Finset.mem_erase.mp hj).1, sub_zero]
end

end TruthMines.Results.WilsonThinSlope
