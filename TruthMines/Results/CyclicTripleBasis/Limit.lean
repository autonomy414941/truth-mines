module

public import TruthMines.Results.CyclicTripleBasis.LiftBound
public import TruthMines.Core.Combinatorics.PowerScaleCounting

/-! # Passing to the counting constant at every sufficiently large degree -/

@[expose] public section

open TruthMines.Core.Combinatorics.PowerScaleCounting

namespace TruthMines.Results.CyclicTripleBasis

open Design

private lemma rescale {q g L t n b p : ℕ} {u v : ℝ} (hv : 0 < v)
    (ht : (t + 1 : ℝ) ^ 3 ≤ u * g)
    (hl : u * (L + p + 1 : ℝ) ^ (dim q * 3) ≤ v * (L : ℝ) ^ (dim q * 3))
    (hn : q * (g * L ^ 3) ^ dim q ≤ n)
    (hb : b ^ 3 ≤ (t + 1) ^ 3 * q * copies q g (L+p) ^ 3) :
    (b : ℝ) ^ 3 ≤ v * n := by
  have h₁ : (b : ℝ) ^ 3 ≤ (t + 1 : ℝ) ^ 3 * q * (copies q g (L+p) : ℝ) ^ 3 := by
    exact_mod_cast hb
  have h₂ : (q : ℝ) * (g * (L : ℝ) ^ 3) ^ dim q ≤ n := by exact_mod_cast hn
  apply h₁.trans
  calc
    _ ≤ u * g * q * (copies q g (L+p) : ℝ) ^ 3 := by gcongr
    _ = (q : ℝ) * (g : ℝ) ^ dim q * (u * (L + p + 1 : ℝ) ^ (dim q * 3)) := by
      unfold copies dim
      push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ (g : ℝ) (q*3)]
      ring
    _ ≤ (q : ℝ) * (g : ℝ) ^ dim q * (v * (L : ℝ) ^ (dim q * 3)) := by
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    _ = v * ((q : ℝ) * (g * (L : ℝ) ^ 3) ^ dim q) := by
      rw [mul_pow, ← pow_mul, mul_comm 3 (dim q)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hv.le

theorem lift_to_constant {V S : Type} [Fintype V] [Fintype S] [Nonempty S] {q t : ℕ}
    [NeZero q] (D : Design V S q) (ht : 0 < t)
    (hV : Fintype.card V ^ 3 ≤ t ^ 3 * q)
    (hh : 512 * (hits (fun s => ¬D.good s) * Fintype.card S) ≤ (q : ℝ))
    {u v : ℝ} (hu : 0 < u) (hv : u < v) (hg : (t + 1 : ℝ) ^ 3 ≤ u * Fintype.card S) :
    ∃ N : ℕ, ∀ d ≥ N, ∃ n : ℕ, 0 < n ∧ (d : ℝ) ^ 3 ≤ v * n ∧
      ∃ B : Finset (ZMod n), B.card ≤ d ∧ IsTripleBasis B := by
  obtain ⟨p, hp, M, H⟩ := D.finite_estimate ht hV hh
  let g := Fintype.card S
  let C := (t + 1) ^ 3 * q * g ^ (q * 3)
  have hc : 0 < C := by
    have hg' : 0 < g := Fintype.card_pos
    have hq := NeZero.pos q
    unfold C
    positivity
  have he (L : ℕ) : (t + 1) ^ 3 * q * copies q g L ^ 3 = C * (L + 1) ^ (dim q * 3) := by
    unfold C copies
    rw [mul_pow (g ^ q), ← pow_mul, ← pow_mul, mul_assoc ((t+1)^3 * q)]
  obtain ⟨m, hm⟩ := absorb (dim q * 3) (p+1) hu hv
  obtain ⟨N, hN⟩ := sandwich (by decide : 3 ≠ 0) hc hp (show 0 < dim q * 3 by unfold dim; omega) (max M (m+1))
  refine ⟨N, fun d hd => ?_⟩
  obtain ⟨L, hL, hdiv, h₁, h₂⟩ := hN d hd
  obtain ⟨n, hn, hsize, B, hB, hcard⟩ := H L (by omega) hdiv
  have hl := hm L (by omega)
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hl
  rw [← he L] at h₁
  rw [← he (L+p)] at h₂
  exact ⟨n, hn, rescale (hu.trans hv) hg hl hsize h₂.le, B,
    (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (hcard.trans h₁), hB⟩

end TruthMines.Results.CyclicTripleBasis
