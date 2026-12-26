module

public import TruthMines.Results.TorusShaping.Greedy

/-!
# Finite degree and error accounting

Use B = q^50000, m = q^120000, and period precision exponent 120010.
Keep exponents symbolic in the error estimates. The three contributions
are uniform on the whole cube.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset TruthMines.Results.TorusPolynomialBounds

variable {n q : ℕ}

private lemma greedy_error {Q B m N S : ℝ} (hQ : 0 < Q) (hB : 0 < B) (hm : 0 < m)
    (hm' : B^2 * Q^14 ≤ m) (hn : N ≤ Q^4)
    (hS : 1 / (B * Q^5) * |S| ≤ N + m * (4 * (1 / (B * Q^5))^2)) :
    |B / m * S| ≤ 5 / Q^5 := by
  let η := 1 / (B * Q^5)
  have hη : 0 < η := by unfold η; positivity
  have h : N ≤ m * η^2 := by
    refine hn.trans ?_
    unfold η
    field_simp
    rwa [mul_comm]
  have h' : |S| ≤ 5 * m * η := by
    apply le_of_mul_le_mul_left _ hη
    change η * |S| ≤ N + m * (4 * η^2) at hS
    linarith
  rw [abs_mul, abs_of_pos (by positivity : 0 < B/m)]
  refine (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ B/m)).trans_eq ?_
  unfold η
  field_simp

private lemma error_sum {Q N : ℝ} (hQ : 16 ≤ Q) (hn : N ≤ Q^4) (r : ℕ) :
    Q^r * (1 / Q^(r+10)) + 5 / Q^5 + N * (2 / Q^16) ≤ 1 / (20 * Q^3) := by
  have h : 1 ≤ Q := by linarith
  have hp : 0 < Q := by linarith
  have h₁ : Q^r * (1 / Q^(r+10)) ≤ 1 / Q^5 := by
    rw [pow_add, show Q^r * (1 / (Q^r * Q^10)) = 1 / Q^10 by field_simp]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h (by decide))
  have h₂ : N * (2 / Q^16) ≤ 2 / Q^5 := by
    refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2 / Q^16)).trans ?_
    rw [show Q^4 * (2 / Q^16) = 2 / Q^12 by field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ h (by decide))
  calc
    _ ≤ 1 / Q^5 + 5 / Q^5 + 2 / Q^5 := add_le_add (add_le_add h₁ le_rfl) h₂
    _ = 8 / Q^5 := by rw [← add_div, ← add_div]; norm_num
    _ ≤ _ := by field_simp; nlinarith

private lemma combine_errors {B m X H S F ε δ : ℝ} (hm : 0 < m)
    {i j : ℤ} (h₁ : |X - B/m*(m*H-S) - i| ≤ ε) (h₂ : |B*H - F - j| ≤ δ) :
    |X - F - (↑(i+j : ℤ) : ℝ)| ≤ ε + |B/m*S| + δ := by
  have he : X - F - (↑(i+j : ℤ) : ℝ) =
      (X - B/m*(m*H-S) - i) + -(B/m*S) + (B*H - F - j) := by
    rw [Int.cast_add]
    field_simp
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add h₁ (by rw [abs_neg]))) h₂)

lemma approximate_lift (hq : 16 ≤ q) (hn : n ≤ q^3) (k r : ℕ) (hr : 2*k + 14 ≤ r)
    {h F : Cube n → ℝ} (hs : Supported q h)
    (hf : ∀ x, ∃ j : ℤ, |(q:ℝ)^k * h x - F x - j| ≤ ((n:ℝ) + 1) * (2 / (q:ℝ)^16)) :
    Approximable F (16*q*(r+10)^2) (1 / (20 * (q:ℝ)^3)) := by
  let B := (q:ℝ)^k
  let m := q^r
  let η := 1 / (B * (q:ℝ)^5)
  have hQ : (16:ℝ) ≤ q := by exact_mod_cast hq
  have h₁ : (1:ℝ) ≤ q := by linarith
  have hp : (0:ℝ) < q := by linarith
  have hB : 1 ≤ B := one_le_pow₀ h₁
  have hm : 0 < (m:ℝ) := by unfold m; push_cast; positivity
  have hm' : B^2 * (q:ℝ)^14 ≤ (m:ℝ) := by
    unfold m B
    rw [Nat.cast_pow, ← pow_mul, ← pow_add, Nat.mul_comm k 2]
    exact pow_le_pow_right₀ h₁ hr
  have hη : η ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have hh : (q:ℝ) ≤ (q:ℝ)^5 := le_self_pow₀ h₁ (by decide)
    nlinarith
  have hN := n_add_one_bound (show (2:ℝ) ≤ q by linarith)
    (by exact_mod_cast hn : (n:ℝ) ≤ (q:ℝ)^3)
  obtain ⟨S,hS,P,hP,happ⟩ := hs.greedy (by omega) (by unfold η; positivity) hη (r+10) m (B / m)
  refine ⟨P,hP,?_⟩
  intro x
  obtain ⟨i,hi⟩ := happ x
  obtain ⟨j,hj⟩ := hf x
  refine ⟨i+j,?_⟩
  have he := greedy_error hp (by linarith : 0 < B) hm hm' hN (hS x)
  have hh := (combine_errors hm hi hj).trans (add_le_add (add_le_add le_rfl he) le_rfl)
  unfold m at hh
  rw [Nat.cast_pow] at hh
  exact hh.trans (error_sum hQ hN r)

/-- Finite-scale form of the upper bound, with a uniform degree constant. -/
theorem profiles_at_scale (hq : 16 ≤ q) (hh : 132 ≤ (primes q).card)
    (hlog : (q:ℝ) ≤ (primes q).card * Real.log q) (hn : n ≤ q^3) (F : ℕ → ℝ) :
    Approximable (fun x : Cube n => F (hammingWeight x)) (16*q*120010^2)
      (1 / (20 * (q:ℝ)^3)) := by
  obtain ⟨h,hs,hf⟩ := supported_lift hq hh hlog hn F
  exact approximate_lift hq hn 50000 120000 (by decide) hs hf


end TruthMines.Results.TorusShaping

end
