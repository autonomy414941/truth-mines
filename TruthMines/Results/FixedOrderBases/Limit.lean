module

public import TruthMines.Results.FixedOrderBases.LiftBound
public import TruthMines.Core.Combinatorics.PowerScaleCounting

/-! # Passing to the counting constant at every sufficiently large degree -/

@[expose] public section

open TruthMines.Results.CyclicTripleBasis TruthMines.Core.Combinatorics.PowerScaleCounting

namespace TruthMines.Results.FixedOrderBases

open Lift

private lemma rescale {k q g L t n b p : ℕ} {u v : ℝ} (hv : 0 < v)
    (ht : (t + 1 : ℝ) ^ (k+1) ≤ u * g)
    (hl : u * (L + p + 1 : ℝ) ^ (height q k * (k+1)) ≤ v * (L : ℝ) ^ (height q k * (k+1)))
    (hn : q * (g * L ^ (k+1)) ^ height q k ≤ n)
    (hb : b ^ (k+1) ≤ (t + 1) ^ (k+1) * q * copies q k g (L+p) ^ (k+1)) :
    (b : ℝ) ^ (k+1) ≤ v * n := by
  have h₁ : (b : ℝ) ^ (k+1) ≤ (t + 1 : ℝ) ^ (k+1) * q * (copies q k g (L+p) : ℝ) ^ (k+1) := by
    exact_mod_cast hb
  have h₂ : (q : ℝ) * (g * (L : ℝ) ^ (k+1)) ^ height q k ≤ n := by exact_mod_cast hn
  apply h₁.trans
  calc
    _ ≤ u * g * q * (copies q k g (L+p) : ℝ) ^ (k+1) := by gcongr
    _ = (q : ℝ) * (g : ℝ) ^ height q k * (u * (L + p + 1 : ℝ) ^ (height q k * (k+1))) := by
      unfold copies height
      push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ (g : ℝ) (q*(k+1))]
      ring
    _ ≤ (q : ℝ) * (g : ℝ) ^ height q k * (v * (L : ℝ) ^ (height q k * (k+1))) := by
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    _ = v * ((q : ℝ) * (g * (L : ℝ) ^ (k+1)) ^ height q k) := by
      rw [mul_pow, ← pow_mul, mul_comm (k+1) (height q k)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hv.le

theorem lift_to_constant {V S : Type} [Fintype V] [Fintype S] [Nonempty S] {q k t : ℕ}
    [NeZero q] (D : Lift V S q k) (hk : 0 < k) (ht : 0 < t)
    (hV : Fintype.card V ^ (k+1) ≤ t ^ (k+1) * q)
    (hh : (expense k : ℝ) * (hits (fun s => ¬D.good s) * Fintype.card S) ≤ (q : ℝ))
    {u v : ℝ} (hu : 0 < u) (hv : u < v) (hg : (t + 1 : ℝ) ^ (k+1) ≤ u * Fintype.card S) :
    ∃ N : ℕ, ∀ d ≥ N, ∃ n : ℕ, 0 < n ∧ (d : ℝ) ^ (k+1) ≤ v * n ∧
      ∃ B : Finset (ZMod n), B.card ≤ d ∧ IsBasis (k+1) B := by
  obtain ⟨p, hp, M, H⟩ := D.finite_estimate hk ht hV hh
  let g := Fintype.card S
  let C := (t + 1) ^ (k+1) * q * g ^ (q * (k+1))
  have hc : 0 < C := by
    have hg' : 0 < g := Fintype.card_pos
    have hq := NeZero.pos q
    unfold C
    positivity
  have he (L : ℕ) : (t + 1) ^ (k+1) * q * copies q k g L ^ (k+1) = C * (L + 1) ^ (height q k * (k+1)) := by
    unfold C copies
    rw [mul_pow (g ^ q), ← pow_mul, ← pow_mul, mul_assoc ((t+1)^(k+1) * q)]
  obtain ⟨m, hm⟩ := absorb (height q k * (k+1)) (p+1) hu hv
  obtain ⟨N, hN⟩ := sandwich (Nat.succ_ne_zero k) hc hp (show 0 < height q k * (k+1) by unfold height; positivity) (max M (m+1))
  refine ⟨N, fun d hd => ?_⟩
  obtain ⟨L, hL, hdiv, h₁, h₂⟩ := hN d hd
  obtain ⟨n, hn, hsize, B, hB, hcard⟩ := H L (by omega) hdiv
  have hl := hm L (by omega)
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hl
  rw [← he L] at h₁
  rw [← he (L+p)] at h₂
  exact ⟨n, hn, rescale (hu.trans hv) hg hl hsize h₂.le, B,
    (Nat.pow_le_pow_iff_left (by omega : k+1 ≠ 0)).mp (hcard.trans h₁), hB⟩

end TruthMines.Results.FixedOrderBases
