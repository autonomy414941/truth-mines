module

public import TruthMines.Results.Depolarizing.Average

@[expose] public section

/-!
# Short products

For a small total step, the imaginary part has the sign of the argument
and grows at least linearly. This forces a loss in the real part from
the second step onwards.
-/
noncomputable section

namespace TruthMines.Results.Depolarizing

open Set MeasureTheory
open scoped ComplexConjugate BigOperators

variable {ι : Type*} {m : ℕ} {s : ℝ} {a : ι → ℝ} {A : Finset ι}

def wave (A : Finset ι) (a : ι → ℝ) (z : ℂ) : ℂ :=
  ∏ i ∈ A, (1 + (a i : ℂ) * Complex.I * z)

theorem wave_holo (A : Finset ι) (a : ι → ℝ) : Differentiable ℂ (wave A a) := by
  unfold wave
  fun_prop

theorem wave_step {i : ι} [DecidableEq ι] (hi : i ∉ A) (a : ι → ℝ) (x : ℝ) :
    (wave (insert i A) a x).re = (wave A a x).re - a i * (x * (wave A a x).im) ∧
    x * (wave (insert i A) a x).im = x * (wave A a x).im + x^2 * (a i * (wave A a x).re) := by
  simp only [wave, Finset.prod_insert hi, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor <;> ring

private theorem short_bounds (hs : 0 < s) {x : ℝ} (hx : |x| ≤ 1)
    (ha : ∀ i ∈ A, s ≤ a i ∧ a i ≤ 4*s) (hk : (A.card:ℝ)*s ≤ 1/10) :
    1-4*A.card*s ≤ (wave A a x).re ∧
    (wave A a x).re ≤ 1 - ((A.card:ℝ)-1)*s^2*x^2/2 ∧
    (wave A a x).re ≤ 1 ∧
    A.card*s*x^2/2 ≤ x * (wave A a x).im ∧ x * (wave A a x).im ≤ 4*A.card*s := by
  classical
  have hx2 : x^2 ≤ 1 := by nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  induction A using Finset.induction_on with
  | empty =>
    simp [wave]
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg x)]
  | @insert i T hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at hk ⊢
    obtain ⟨hl,hu⟩ := ha i (by simp)
    obtain ⟨h1,-,h2,h3,h4⟩ :=
      ih (fun j hj => ha j (by simp [hj])) (by linarith)
    rw [(wave_step hi a x).1, (wave_step hi a x).2]
    have hn : 0 ≤ x * (wave T a x).im := le_trans (by positivity) h3
    have hc : x * (wave T a x).im ≤ 1 := by linarith
    have hr : 1/2 ≤ (wave T a x).re := by linarith
    have h5 := mul_le_mul hl h3 (by positivity) (show 0 ≤ a i by linarith)
    have h6 := mul_le_mul hu hc hn (by linarith)
    have h7 := mul_le_mul_of_nonneg_left (mul_le_mul hl hr (by norm_num)
      (by linarith : 0 ≤ a i)) (sq_nonneg x)
    have h8 := mul_le_mul hx2 (mul_le_mul hu h2 (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith [mul_nonneg (show 0 ≤ a i by linarith) hn]
    · linarith
    · linarith

theorem avg_wave_short (h : Scale m s) (ha : ∀ i ∈ A, s ≤ a i ∧ a i ≤ 4*s)
    (hk : (A.card:ℝ)*s ≤ 1/10) (hk2 : 2 ≤ A.card) :
    |avg m (fun x => wave A a x)| ≤ (1-s^2/100000)^A.card := by
  let g := fun x : ℝ => weight m x * (wave A a x).re
  let c := ((A.card:ℝ)-1)*s^2/2
  have hg : Continuous g := (wt_cont m).mul
    (Complex.continuous_re.comp ((wave_holo A a).continuous.comp Complex.continuous_ofReal))
  have h2 : (2:ℝ) ≤ A.card := by exact_mod_cast hk2
  have hc : 0 ≤ c := by unfold c; nlinarith [mul_nonneg (show 0 ≤ (A.card:ℝ)-1 by linarith) (sq_nonneg s)]
  have hn : 0 ≤ ∫ x in (-1:ℝ)..1, g x := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx
    have hh := short_bounds h.pos (x := x) (abs_le.mpr hx) ha hk
    exact mul_nonneg (weight_nn (abs_le.mpr hx)) (by linarith [hh.1])
  have hn' := mass_pos h
  change |(∫ x in (-1:ℝ)..1, g x) / mass m| ≤ _
  rw [abs_of_nonneg (div_nonneg hn hn'.le), div_le_iff₀ hn']
  have hf : Continuous (fun x : ℝ => weight m x * x^2) := (wt_cont m).mul (continuous_id.pow 2)
  have hi := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    (hg.intervalIntegrable (μ := volume) _ _) (((wt_cont m).sub
      ((continuous_const (y := c)).mul hf)).intervalIntegrable _ _)
    (show ∀ x ∈ Icc (-1:ℝ) 1, g x ≤ weight m x - c * (weight m x * x^2) from by
      intro x hx
      have hh := short_bounds h.pos (x := x) (abs_le.mpr hx) ha hk
      unfold g c
      linarith [mul_le_mul_of_nonneg_left hh.2.1 (weight_nn (m := m) (abs_le.mpr hx))])
  simp only [Pi.sub_apply, Pi.mul_apply] at hi
  have hh : Continuous (fun x => c*(weight m x*x^2)) := continuous_const.mul hf
  rw [intervalIntegral.integral_sub (wt_int m _ _) (hh.intervalIntegrable ..),
    intervalIntegral.integral_const_mul] at hi
  apply hi.trans
  have ht := pow_low (a := s^2/100000) (by nlinarith [h.pos, h.small]) A.card
  apply le_trans _ (mul_le_mul_of_nonneg_right ht hn'.le)
  have hi' := mul_le_mul_of_nonneg_left (mass_second h) hc
  change mass m - _ ≤ _
  dsimp only [c] at *
  linarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg s) hn'.le),
    mul_nonneg (sq_nonneg s) hn'.le]

end TruthMines.Results.Depolarizing
