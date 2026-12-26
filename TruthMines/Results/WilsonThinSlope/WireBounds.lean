module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Parseval
public import TruthMines.Results.WilsonThinSlope.JetRegular


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Complex (I)

lemma dft_sq_sum {n : ℕ} (hn : 2 ≤ n) (x : ℝ) (v : ℕ → Jet) (k : Fin 10) :
    ∑ j ∈ band n, ‖dft n (sample n x j) v k‖^2 =
      (n : ℝ)⁻¹ * ∑ a ∈ Finset.range n, ‖v a k‖^2 := by
  have he (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    he, smul_eq_mul] using
      dft_inner (coord_paired k) hn x v

lemma norm_jet_sq (a : Jet) : ‖a‖^2 ≤ ∑ k, ‖a k‖^2 := by
  apply le_trans (b := (Real.sqrt (∑ k, ‖a k‖^2))^2)
  · apply pow_le_pow_left₀ (norm_nonneg _)
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro k
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖a j‖) (Finset.mem_univ k)
  · rw [Real.sq_sqrt (by positivity)]

lemma dft_bound {n : ℕ} (hn : 2 ≤ n) (x : ℝ) {v : ℕ → Jet} {C : ℝ}
    (hv : ∀ a ∈ Finset.range n, ‖v a‖ ≤ C) :
    ∑ j ∈ band n, ‖dft n (sample n x j) v‖^2 ≤ 10*C^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine (Finset.sum_le_sum fun j _ => norm_jet_sq _).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin 10, C^2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [dft_sq_sum hn, inv_mul_le_iff₀ hn']
      simpa using Finset.sum_le_card_nsmul (Finset.range n)
        (fun a => ‖v a k‖^2) (C^2)
        (fun a ha => pow_le_pow_left₀ (norm_nonneg _)
          ((norm_le_pi_norm _ _).trans (hv a ha)) 2)
    _ = _ := by simp

lemma seed_zero (i : Axis) : seed i 0 = atom 1 := by
  simp [seed, line, atom]

def strokes (i : Axis) (n : ℕ) (r : ℝ) (a : ℕ) := seed i (a*(r/n))

def series (i : Axis) (n : ℕ) (r x : ℝ) (j : ℤ) :=
  dft n (sample n x j) (strokes i n r)

lemma seed_bound :
    ∃ C : ℝ, 0 < C ∧ (∀ i t, t ∈ Icc 0 (2*π) → ‖seed i t‖ ≤ C) ∧
      ∀ i t, t ∈ Icc 0 (2*π) → ∀ s, s ∈ Icc 0 (2*π) →
        ‖seed i t - seed i s‖ ≤ C * |t-s| := by
  obtain ⟨C,hC,hB,hL⟩ := compact_bounds (s := Icc 0 (2*π)) (f := fun t i => seed i t)
    isCompact_Icc (by
      intro t _
      apply contDiffAt_pi.mpr
      intro i
      unfold seed line
      split_ifs <;> fun_prop)
  refine ⟨C,hC,fun i t ht => (norm_le_pi_norm _ i).trans (hB t ht),?_⟩
  intro i t ht s hs
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans (hL t ht s hs)

lemma arg_mem {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : r ∈ Icc 0 (2*π))
    {a : ℕ} (ha : a ≤ n) : (a:ℝ) * (r/n) ∈ Icc 0 (2*π) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr0 := hr.1
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm _ (n:ℝ)]
  gcongr
  exact hr.2

lemma energy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Axis, ∀ n : ℕ, 2 ≤ n → ∀ r ∈ Icc 0 (2*π), ∀ x : ℝ,
      ∑ j ∈ band n, ‖series i n r x j‖^2 ≤ C := by
  obtain ⟨C,hC,hB,_⟩ := seed_bound
  exact ⟨10*C^2, by positivity, fun i _ hn _ hr x =>
    dft_bound (v := strokes i _ _) hn x
      (fun a ha => hB i _ (arg_mem hn hr (Finset.mem_range.mp ha).le))⟩

lemma phase_move (x : ℝ) : ‖1 - phase x‖ ≤ |x| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [phase_norm_sq, ← sq_abs (2 * _), abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply pow_le_pow_left₀ (by positivity)
  have h : |Real.sin (x/2)| ≤ |x/2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith
end

end TruthMines.Results.WilsonThinSlope
