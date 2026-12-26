module

public import TruthMines.Results.SparseGap.FrequencyZeros

/-!
# The normalized derivative

The factor contributed by the number of stationary points cancels against
the frequency in the denominator of the normalized derivative.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Finset Real Core.NumberTheory.MahlerMeasure.LogKernel

variable {ι : Type*} {s : Finset ι} {a : ι → ℕ} {d : ℕ} {r : ℝ}

lemma weight_cont (hr : 0 < r) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun t ↦ weight r (g t)) := by
  unfold weight
  exact Continuous.div continuous_const (by fun_prop) (fun t ↦ by positivity)

lemma weight_nonneg (r x : ℝ) : 0 ≤ weight r x := by unfold weight; positivity

lemma weight_anti (hr : 0 < r) {x y : ℝ} (h : x^2 ≤ y^2) :
    weight r y ≤ weight r x :=
  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (add_le_add_right h _)

private lemma two_components (hr : 0 < r) (z w : ℂ) :
    weight r ‖z‖ * ‖w‖ ≤ weight r z.re * |w.re| + weight r z.im * |w.im| := by
  apply (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _)
    (weight_nonneg _ _)).trans
  rw [mul_add]
  have h (x : ℝ) (hx : |x| ≤ ‖z‖) : weight r ‖z‖ ≤ weight r x := by
    apply weight_anti hr
    simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  exact add_le_add (mul_le_mul_of_nonneg_right (h _ (Complex.abs_re_le_norm _)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (h _ (Complex.abs_im_le_norm _)) (abs_nonneg _))

private lemma mode_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x ↦ turn x ^ n) (n * Complex.I * turn t ^ n) t := by
  simp only [turn, ← Complex.exp_nat_mul]
  convert! (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).const_mul
    (n : ℂ)).cexp using 1
  simp
  ring

def diffCoeff (a : ι → ℕ) (c : ι → ℂ) (i : ι) := c i * ((a i : ℂ) * Complex.I)

private lemma wave_deriv (s : Finset ι) (a : ι → ℕ) (c : ι → ℂ) (t : ℝ) :
    HasDerivAt (wave s a c) (wave s a (diffCoeff a c) t) t := by
  unfold wave
  apply HasDerivAt.fun_sum
  intro i _
  rw [diffCoeff,mul_assoc]
  exact (mode_deriv _ _).const_mul (c i)

private lemma complex_variation (ha : ∀ i ∈ s, a i ≤ d) (hr : 0 < r) (c : ι → ℂ) :
    avg (fun t ↦ weight r ‖wave s a c t‖ * ‖wave s a (diffCoeff a c) t‖) ≤
      2 * ((2*d+1 : ℝ)*r) := by
  let f := wave s a c
  let g := wave s a (diffCoeff a c)
  have hf : Continuous f := wave_cont _ _ _
  have hg : Continuous g := wave_cont _ _ _
  have h1 := weighted_variation (g := fun t ↦ (g t).re) (f := fun t ↦ (f t).re) (Complex.continuous_re.comp hg)
    (fun t ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (wave_deriv s a c t))
    (real_zeros ha _) hr
  have h2 := weighted_variation (g := fun t ↦ (g t).im) (f := fun t ↦ (f t).im) (Complex.continuous_im.comp hg)
    (fun t ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (wave_deriv s a c t))
    (imag_zeros ha _) hr
  have ha1 : Continuous (fun t ↦ weight r (f t).re * |(g t).re|) :=
    (weight_cont hr (Complex.continuous_re.comp hf)).mul (Complex.continuous_re.comp hg).abs
  have ha2 : Continuous (fun t ↦ weight r (f t).im * |(g t).im|) :=
    (weight_cont hr (Complex.continuous_im.comp hf)).mul (Complex.continuous_im.comp hg).abs
  refine (avg_mono ((weight_cont hr hf.norm).mul hg.norm) (ha1.add ha2)
    (fun t ↦ two_components hr (f t) (g t))).trans ?_
  rw [two_mul]
  exact (avg_add ha1 ha2).le.trans (add_le_add h1 h2)

def normalized (d : ℕ) (a : ι → ℕ) (c : ι → ℂ) (i : ι) :=
  (2 / (d : ℂ)) * diffCoeff a c i

lemma norm_normalized (a : ι → ℕ) (c : ι → ℂ) (d : ℕ) (i : ι) :
    ‖normalized d a c i‖ = 2 / (d : ℝ) * (‖c i‖ * a i) := by
  simp [normalized,diffCoeff]

theorem normalized_variation [DecidableEq ι] (ha : ∀ i ∈ s, a i ≤ d)
    {j : ι} (hj : a j = 0) (hd : 0 < d) (hr : 0 < r) (c : ι → ℂ) :
    avg (fun t ↦ weight r ‖wave s a c t‖ * ‖wave (s.erase j) a (normalized d a c) t‖) ≤
      12*r := by
  have he (t : ℝ) : wave (s.erase j) a (normalized d a c) t =
      (2 / (d : ℂ)) * wave s a (diffCoeff a c) t := by
    rw [wave,wave,mul_sum]
    simp only [normalized,mul_assoc]
    apply sum_subset (erase_subset _ _)
    intro i hi hne
    obtain rfl : i = j := by_contra fun h ↦ hne (mem_erase.mpr ⟨h,hi⟩)
    simp [hj,diffCoeff]
  have hf (t) : weight r ‖wave s a c t‖ * ‖wave (s.erase j) a (normalized d a c) t‖ =
      2 / (d : ℝ) * (weight r ‖wave s a c t‖ * ‖wave s a (diffCoeff a c) t‖) := by
    rw [he,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_ofNat,mul_left_comm]
  simp_rw [hf]
  rw [avg_mul]
  apply (mul_le_mul_of_nonneg_left (complex_variation ha hr c)
    (by positivity : 0 ≤ 2/(d:ℝ))).trans
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  field_simp
  nlinarith

end TruthMines.Results.SparseGap
