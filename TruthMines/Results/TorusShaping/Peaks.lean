module

public import TruthMines.Results.TorusShaping.Kernel

/-!
# A filter generator with bounded real part

Averaging the positive-frequency halves centers the generator at zero.
Off the selected arcs its real part is strictly negative.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset Complex

open scoped ComplexConjugate

/-- Frequencies at distance at most 128/m from the selected grid points. -/
def selected (m : ℕ) (s : Finset ℕ) (z : ℂ) : Prop :=
  ∃ j ∈ s, ‖z - pt (2*m) j‖ ≤ 128 / (m : ℝ)

/-- The unscaled positive-frequency part of the filter. -/
def generator (m : ℕ) (s : Finset ℕ) (z : ℂ) : ℂ :=
  ((2 / (center m * (s.card : ℝ)) : ℝ) : ℂ) *
    ∑ j ∈ s, peak m (pt (2*m) j * z)

lemma generator_freq (m : ℕ) (s : Finset ℕ) :
    PositiveFreq (2*m) (generator m s) := by
  unfold generator
  apply PositiveFreq.const_mul
  exact PositiveFreq.sum fun _ _ => peak_freq m _

variable {m : ℕ} {s : Finset ℕ}

private lemma mass_lower (hm : 0 < m) (hs : m ≤ 257*s.card) :
    (m : ℝ) ^ 4 ≤ 514 * (center m * (s.card : ℝ)) := by
  have hsr : (m : ℝ) ≤ 257 * s.card := by exact_mod_cast hs
  calc
    _ = (m : ℝ)^3 * m := by ring
    _ ≤ 2 * center m * (257 * (s.card : ℝ)) :=
      mul_le_mul (center_lower hm) hsr (by positivity) (by have := center_pos hm; positivity)
    _ = _ := by ring

lemma generator_norm (hm : 0 < m) (hs : m ≤ 257*s.card) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖generator m s z‖ ≤ 4 * (m : ℝ) := by
  have hC := center_pos hm
  have hcard : 0 < s.card := by omega
  unfold generator
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hsum : ‖∑ j ∈ s, peak m (pt (2*m) j * z)‖ ≤ s.card * (m : ℝ)^4 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply norm_sum_le_of_le
    intro j _
    exact peak_norm _ (by rw [norm_mul, norm_pt, hz, one_mul])
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  field_simp
  linarith [center_lower hm]

private lemma generator_identity (hm : 0 < m) (hs : m ≤ 257*s.card)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (1 + (generator m s z).re) * (center m * (s.card : ℝ)) =
      ∑ j ∈ s, ‖dirichlet m (pt (2*m) j * z)‖ ^ 4 := by
  have hcard : 0 < s.card := by omega
  have hC := center_pos hm
  rw [generator, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum]
  have h :
      ∑ j ∈ s, ‖dirichlet m (pt (2*m) j * z)‖ ^ 4 =
        ∑ j ∈ s, (center m + 2 * (peak m (pt (2*m) j * z)).re) :=
    sum_congr rfl fun _ _ => peak_identity m (by rw [norm_mul, norm_pt, hz, one_mul])
  rw [h, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  generalize (∑ j ∈ s, (peak m (pt (2*m) j * z)).re) = X
  field_simp

private lemma fourth_upper (hs : s ⊆ range (2*m)) {z : ℂ} (hz : ‖z‖ = 1)
    (D : ℝ) (hD : ∀ j ∈ s, ‖dirichlet m (pt (2*m) j * z)‖ ≤ D) :
    ∑ j ∈ s, ‖dirichlet m (pt (2*m) j * z)‖ ^ 4 ≤ D^2 * (2 * (m : ℝ)^2) := by
  rw [← parseval_grid m hz, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro j hj
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hD j hj) 2) (by positivity)

lemma generator_re (hm : 0 < m) (hs : m ≤ 257*s.card) (hin : s ⊆ range (2*m))
    {z : ℂ} (hz : ‖z‖ = 1) : (generator m s z).re ≤ 1027 := by
  have hcard : 0 < s.card := by omega
  have hC := center_pos hm
  have h := fourth_upper hin hz (m : ℝ)
    (fun j _ => dirichlet_bound m (by rw [norm_mul, norm_pt, hz, one_mul]))
  rw [← generator_identity hm hs hz] at h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < center m * (s.card : ℝ))
  linarith only [h, mass_lower hm hs]

lemma generator_off (hm : 0 < m) (hs : m ≤ 257*s.card) (hin : s ⊆ range (2*m))
    {z : ℂ} (hz : ‖z‖ = 1) (hout : ¬selected m s (conj z)) :
    (generator m s z).re ≤ -(1/2) := by
  have hcard : 0 < s.card := by omega
  have hC := center_pos hm
  have h := fourth_upper hin hz (2*(m : ℝ)/128)
    (fun j hj => dirichlet_off hm hz (norm_pt _ _) (lt_of_not_ge fun he => hout ⟨j,hj,he⟩))
  rw [← generator_identity hm hs hz] at h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < center m * (s.card : ℝ))
  linarith only [h, mass_lower hm hs, pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 4]

end TruthMines.Results.TorusShaping

end
