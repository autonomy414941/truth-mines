module

public import TruthMines.Results.BernoulliEndpoint.Phase

/-!
# Resolving small phases by repeated doubling
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma double_err (χ : AddChar G ℂ) (x : G) :
    err χ (2 • x) ^ 2 = err χ x ^ 2 * (4 - err χ x ^ 2) := by
  have he : ‖χ x + 1‖ ^ 2 = 4 - err χ x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, χ.norm_apply, err_square]
    simp
    ring
  rw [← he, err, χ.map_nsmul_eq_pow, show χ x ^ 2 - 1 = (χ x - 1) * (χ x + 1) by ring, norm_mul, mul_pow, err]

lemma double_lower {a b : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (hb : 0 ≤ b)
    (h : b^2 = a^2 * (4-a^2)) : 2*a ≤ (1+a/2)*b := by
  have hc : 4 ≤ (1+a/2)^2 * (4-a^2) := by
    have hh : a^2 ≤ a := by nlinarith
    have he : 4 ≤ (1+a)*(4-a^2) := by
      nlinarith [mul_le_mul_of_nonneg_left hh ha]
    exact he.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg a]) (by linarith))
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, h]
  linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg a)]

def odds (z : ℝ) := z / (1 - z/2)

lemma odds_step (χ : AddChar G ℂ) (x : G)
    (h : err χ x ≤ 1) (h' : err χ (2 • x) ≤ 1) :
    2 * odds (err χ x) ≤ odds (err χ (2 • x)) := by
  unfold odds
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith [double_lower (err_nn ..) h (err_nn ..) (double_err ..)]

/-- Intermediate doublings are small because their multiplier is at
most half the full multiplier. -/
lemma odds_dyadic (χ : AddChar G ℂ) (x : G) (k : ℕ)
    (h : (2:ℝ)^k * err χ x ≤ 2) (h' : err χ ((2:ℕ)^k • x) ≤ 1) :
    (2:ℝ)^k * odds (err χ x) ≤ odds (err χ ((2:ℕ)^k • x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h
    have hh : err χ ((2:ℕ)^k • x) ≤ 1 := by
      refine (err_smul ..).trans ?_
      push_cast
      linarith
    rw [pow_succ', mul_smul] at h'
    rw [pow_succ', mul_assoc, pow_succ', mul_smul]
    exact (mul_le_mul_of_nonneg_left (ih (by linarith) hh) (by norm_num)).trans
      (odds_step χ _ hh h')

lemma resolve (χ : AddChar G ℂ) (x : G) {D : ℕ} (hD : 2 ≤ D)
    (hd : ∃ k : ℕ, D = 2^k) (r : ℕ)
    (h : ∀ k ≤ r, D * err χ (D^k • x) ≤ 2) :
    (D:ℝ)^(r+1) * err χ x ≤ 4 := by
  have hc : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hh (k) (hk : k ≤ r) : err χ (D^k • x) ≤ 1 := by
    nlinarith [h k hk, err_nn χ (D^k • x)]
  have he : (D:ℝ)^r * odds (err χ x) ≤ odds (err χ (D^r • x)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have u := ih (fun i hi ↦ h i (by omega)) (fun i hi ↦ hh i (by omega))
      have ht := hh (r+1) le_rfl
      rw [pow_succ', mul_smul] at ht
      rw [pow_succ', mul_assoc, pow_succ', mul_smul]
      refine (mul_le_mul_of_nonneg_left u (by positivity)).trans ?_
      have hv := h r (by omega)
      obtain ⟨k,rfl⟩ := hd
      push_cast at hv ⊢
      exact odds_dyadic χ _ k hv ht
  have hx : err χ x ≤ 1 := by simpa using hh 0 (Nat.zero_le _)
  have hy : err χ x ≤ odds (err χ x) := by
    rw [odds, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (err χ x)]
  rw [pow_succ', mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hy (by positivity)).trans he) (by positivity)).trans ?_
  have hu := hh r le_rfl
  rw [odds, ← mul_div_assoc, div_le_iff₀ (by linarith)]
  linarith [h r le_rfl]

end TruthMines.Results.BernoulliEndpoint
