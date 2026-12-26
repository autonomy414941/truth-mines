module

public import TruthMines.Results.CompressionRate.Restricted

/-!
# Controlling the cost of a path

At accumulated excess x over the target cost, use price 2q max(x,0).
The logarithm of the potential lies above its tangent minus a quadratic
remainder. Thus each additional block loses only a fixed multiple of q
in the logarithm.
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real

noncomputable section

/-- Penalize only cost overruns. -/
def potential (q x : ℝ) : ℝ := exp (-q * (max x 0) ^ 2)

theorem potential_pos (q x : ℝ) : 0 < potential q x := exp_pos _

theorem potential_le_one {q : ℝ} (hq : 0 ≤ q) (x : ℝ) : potential q x ≤ 1 :=
  exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hq) (sq_nonneg _))

private theorem remainder_bound (x y : ℝ) :
    (max (x + y) 0) ^ 2 ≤ (max x 0) ^ 2 + 2 * max x 0 * y + y ^ 2 := by
  by_cases h : x + y ≤ 0
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (max x 0 + y)]
  · rw [max_eq_left (le_of_not_ge h)]
    have h' : x + y ≤ max x 0 + y := add_le_add_left (le_max_left _ _) _
    nlinarith [pow_le_pow_left₀ (le_of_not_ge h) h' 2]

/-- Pointwise comparison for one transition. -/
theorem transition {x y q b : ℝ} (hq : 0 ≤ q) (hy : y ^ 2 ≤ b) :
    potential q x * exp (-q * b) * exp (-(2 * q * max x 0) * y) ≤
      potential q (x + y) := by
  unfold potential
  rw [← exp_add, ← exp_add, exp_le_exp]
  have h := (remainder_bound x y).trans (add_le_add (le_refl _) hy)
  nlinarith [mul_le_mul_of_nonneg_left h hq]

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {F : Finset (Finset X)} {a c q x M η K : ℝ}

/-- The current block of a word. Weights can incorporate all future
charges. Only the past cost is needed to choose the price. -/
theorem Margin.step (h : Margin F a c) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hη : 0 < η) (hq : 0 ≤ q) (hx : 2 * q * max x 0 ≤ M)
    (hk : exp (c - K) * Fintype.card (Finset X) ≤
      (1 - exp (-η)) * exp (-M * Fintype.card X))
    (s : Z → Obs F) (p : Z → Option (Finset X)) (hp : ∀ z, ∃ T ⊆ (s z).1, Allowed (p z) T)
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∃ D : Finset X → Finset X,
      (∑ z, w z * exp (charge c η K (s z) (p z) - q * (Fintype.card X + a)^2)) *
        potential q x ≤
        ∑ T, ∑ z, if Accept (s z) (p z) T (D T) then
          w z * potential q (x + (T.card - a)) else 0 := by
  let t := 2 * q * max x 0
  have ht : 0 ≤ t := by unfold t; positivity
  let L := ((Fintype.card X : ℝ) + a)^2
  let B := potential q x * exp (-q * L) * exp (t * a)
  have hb : 0 ≤ B := mul_nonneg (mul_nonneg (potential_pos _ _).le (exp_pos _).le) (exp_pos _).le
  obtain ⟨D, hd⟩ := h.restricted ha hc hη ht hx hk s p hp w hw
  refine ⟨D, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hd hb |>.trans ?_)
  · rw [sum_mul, mul_sum]
    apply sum_le_sum
    intro z _
    unfold B L
    rw [show -t * a + charge c η K (s z) (p z) =
      -(t * a) + charge c η K (s z) (p z) by ring, exp_add, exp_neg, exp_sub, neg_mul q,
      exp_neg (q * ((Fintype.card X : ℝ) + a)^2)]
    have ht' := (exp_pos (t * a)).ne'
    field_simp
    exact le_rfl
  · rw [sum_comm]
    simp only [allowedScore, mul_sum]
    apply sum_le_sum
    intro z _
    apply sum_le_sum
    intro T _
    split
    · have hT : (T.card : ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ _
      have hT' : ((T.card : ℝ) - a)^2 ≤ L := by
        unfold L
        exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) T.card]) (by linarith)
      have hh := transition (x := x) hq hT'
      calc
        _ = w z * (potential q x * exp (-q * L) * exp (-t * (T.card - a))) := by
          unfold B
          rw [show -t * (T.card - a) = t * a + -t * T.card by ring, exp_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (hw z)
    · simp

end

end TruthMines.Results.CompressionRate
