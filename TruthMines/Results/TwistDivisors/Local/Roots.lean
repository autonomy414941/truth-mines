module

public import TruthMines.Results.TwistDivisors.Characters

/-! # Unitary and disjoint local spectra in degree forty -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.LocalTheory

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

lemma norm_root {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : |t| < 1)
    {z : ℂ} (h : block m t z = 0) : ‖z‖ = 1 := by
  have e : 1 - t * z = -(z ^ (m - 1) * (z - t)) := by
    unfold block at h
    rw [show z ^ m = z ^ (m - 1) * z by rw [← pow_succ, Nat.sub_add_cancel hm]] at h
    linear_combination h
  have he : ‖1 - t * z‖ ^ 2 - ‖z - (t : ℂ)‖ ^ 2 =
      (1 - ‖(t : ℂ)‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re,
      ofReal_im, one_re, one_im]
    ring
  rw [e, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at he
  have ht' : 0 < 1 - |t| ^ 2 := by nlinarith [abs_nonneg t]
  rcases lt_trichotomy ‖z‖ 1 with hz | hz | hz
  · have h₁ : 0 < (1 - |t| ^ 2) * (1 - ‖z‖ ^ 2) :=
      mul_pos ht' (by nlinarith [norm_nonneg z])
    have h₂ := mul_le_of_le_one_left (norm_nonneg (z - t))
      (pow_le_one₀ (norm_nonneg z) hz.le (n := m - 1))
    linarith [pow_le_pow_left₀ (by positivity) h₂ 2]
  · exact hz
  · have h₁ : (1 - |t| ^ 2) * (1 - ‖z‖ ^ 2) < 0 :=
      mul_neg_of_pos_of_neg ht' (by nlinarith)
    have h₂ := le_mul_of_one_le_left (norm_nonneg (z - t)) (one_le_pow₀ hz.le (n := m - 1))
    linarith [pow_le_pow_left₀ (norm_nonneg _) h₂ 2]

lemma block_diff (m : ℕ) (t : ℝ) : Differentiable ℂ (block m t) := by
  unfold block; fun_prop

lemma simple_root {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : |t| < 1)
    {z : ℂ} (hz : ‖z‖ = 1) : deriv (block m t) z ≠ 0 := by
  have hder : HasDerivAt (block m t)
      (0 - t * 1 - t * ((m - 1 : ℕ) * z ^ (m - 1 - 1)) + m * z ^ (m - 1)) z :=
    (((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (t : ℂ))).sub
      ((hasDerivAt_pow (m - 1) z).const_mul (t : ℂ))).add (hasDerivAt_pow m z)
  intro h
  rw [hder.deriv] at h
  have e : m * z ^ (m - 1) = t + t * ((m - 1 : ℕ) * z ^ (m - 1 - 1)) := by
    linear_combination h
  have he := (congrArg norm e).le.trans (norm_add_le _ _)
  simp only [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs] at he
  rw [Nat.cast_sub hm, Nat.cast_one] at he
  nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]

lemma near_minus {m : ℕ} {t : ℝ} (ht : |t| ≤ 1 / 1000) {z : ℂ} (hz : ‖z‖ = 1)
    (h : block m t z = 0) : ‖z ^ m - (-1)‖ ≤ 2 / 1000 := by
  unfold block at h
  have e : z ^ m - (-1) = t * z + t * z ^ (m - 1) := by linear_combination h
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
  linarith

lemma power_gap {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (k : ℕ) :
    ‖z ^ k - w ^ k‖ ≤ k * ‖z - w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show z ^ (k + 1) - w ^ (k + 1) = (z ^ k - w ^ k) * z + w ^ k * (z - w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hz, norm_pow, hw, one_pow, Nat.cast_add, Nat.cast_one]
    linarith

lemma disjoint {t v : ℝ} (ht : |t| ≤ 1 / 1000) (hv : |v| ≤ 1 / 1000) {z : ℂ}
    (h : block 16 t z = 0) (h' : block 24 v z = 0) : False := by
  have hz := norm_root (by decide : 1 ≤ 16) (by linarith : |t| < 1) h
  have h₁ := power_gap (by rw [norm_pow, hz, one_pow] : ‖z ^ 16‖ = 1)
    (by simp : ‖(-1 : ℂ)‖ = 1) 3
  have h₂ := power_gap (by rw [norm_pow, hz, one_pow] : ‖z ^ 24‖ = 1)
    (by simp : ‖(-1 : ℂ)‖ = 1) 2
  rw [← pow_mul, show 16 * 3 = 48 by rfl, show (-1 : ℂ) ^ 3 = -1 by norm_num] at h₁
  rw [← pow_mul, show 24 * 2 = 48 by rfl, show (-1 : ℂ) ^ 2 = 1 by norm_num] at h₂
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) (z ^ 48) (-1)
  rw [norm_sub_rev (1 : ℂ) (z ^ 48), show (1 : ℂ) - -1 = 2 by norm_num, norm_ofNat] at h₃
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  linarith [near_minus ht hz h, near_minus hv hz h']

lemma tempered {t v : Nat.Primes → ℝ} {p : Nat.Primes} (ht : |t p| ≤ 1 / 1000)
    (hv : |v p| ≤ 1 / 1000) {z : ℂ} (h : localPoly t v p z = 0) :
    ‖z‖ = 1 ∧ deriv (localPoly t v p) z ≠ 0 := by
  rw [localPoly, mul_eq_zero] at h
  unfold localPoly
  rw [deriv_fun_mul (block_diff 16 (t p) z) (block_diff 24 (v p) z)]
  rcases h with h | h
  · have hz := norm_root (by decide : 1 ≤ 16) (by linarith : |t p| < 1) h
    rw [h, zero_mul, add_zero]
    exact ⟨hz, mul_ne_zero (simple_root (by decide) (by linarith) hz) (disjoint ht hv h)⟩
  · have hz := norm_root (by decide : 1 ≤ 24) (by linarith : |v p| < 1) h
    rw [h, mul_zero, zero_add]
    exact ⟨hz, mul_ne_zero (fun h₀ => disjoint ht hv h₀ h) (simple_root (by decide) (by linarith) hz)⟩

end TruthMines.Results.TwistDivisors.LocalTheory
