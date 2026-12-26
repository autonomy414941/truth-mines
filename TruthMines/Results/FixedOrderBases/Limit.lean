module

public import TruthMines.Results.FixedOrderBases.LiftBound
public import TruthMines.Results.CyclicTripleBasis.Accuracy

/-! # Passing to the counting constant at every sufficiently large degree -/

@[expose] public section

open TruthMines.Results.CyclicTripleBasis

namespace TruthMines.Results.FixedOrderBases

lemma absorb (d k : ℕ) {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    ∃ n : ℕ, ∀ L : ℕ, n < L → u * ((L : ℝ) + k) ^ d ≤ v * (L : ℝ) ^ d := by
  have v0 := hu.trans hv
  let δ := 1 - u / v
  have hd : 0 < δ := sub_pos.mpr ((div_lt_one v0).mpr hv)
  obtain ⟨n, hn⟩ := exists_nat_gt ((d : ℝ) * k / δ)
  refine ⟨n, fun L hL => ?_⟩
  have h : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_le n).trans_lt hL
  have hx : (d : ℝ) * ((L : ℝ) + k - L) ≤ δ * (L + k) := by
    rw [add_sub_cancel_left, mul_comm δ]
    rw [div_lt_iff₀ hd] at hn
    have := (Nat.cast_lt (α := ℝ)).mpr hL
    exact hn.le.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  have he := power_fraction (by positivity) h.le hx
  rw [show 1 - δ = u / v by unfold δ; ring, div_mul_eq_mul_div, div_le_iff₀ v0,
    mul_comm _ v] at he
  exact he

theorem choose_labels (h : ℕ) {u : ℝ} (hu : (h.factorial : ℝ) < u) :
    ∃ t : ℕ, h ≤ t ∧ (t + 1 : ℝ) ^ h ≤ u * t.choose h := by
  have hf : (0 : ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos h
  obtain ⟨n, hn⟩ := absorb h (h+1) hf hu
  let m := n + 1
  let t := m + h
  have hx : m ^ h ≤ h.factorial * t.choose h := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (by unfold t; omega) _).trans (Nat.pow_sub_le_descFactorial t h)
  have hm : (m : ℝ) ^ h ≤ (h.factorial : ℝ) * t.choose h := by exact_mod_cast hx
  have ht : (t : ℝ) + 1 = (m : ℝ) + ((h+1 : ℕ) : ℝ) := by unfold t; push_cast; ring
  refine ⟨t, by unfold t; omega, ?_⟩
  rw [ht]
  apply le_of_mul_le_mul_left _ hf
  exact (hn m (Nat.lt_succ_self _)).trans
    ((mul_le_mul_of_nonneg_left hm (hf.trans hu).le).trans (by ring_nf; exact le_rfl))

/-- Fit the budget between consecutive upper bounds in an arithmetic
progression of scales. -/
private lemma sandwich {C p k h : ℕ} (hh : h ≠ 0) (hC : 0 < C) (hp : 0 < p) (hk : 0 < k) (M : ℕ) :
    ∃ N : ℕ, ∀ d ≥ N, ∃ L ≥ M, p ∣ L ∧ C * (L + 1) ^ k ≤ d ^ h ∧
      d ^ h < C * (L + p + 1) ^ k := by
  refine ⟨C * (p * M + 1)^k, fun d hd => ?_⟩
  have H : ∃ r : ℕ, d ^ h < C * (p * r + 1)^k := by
    refine ⟨d ^ h, ?_⟩
    exact (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp)).trans_le
      ((Nat.le_self_pow hk.ne' _).trans (Nat.le_mul_of_pos_left _ hC))
  let r := Nat.find H
  have hr : d ^ h < C * (p * r + 1)^k := Nat.find_spec H
  have hM : M < r := by
    by_contra! h'
    apply hr.not_ge
    apply le_trans _ (hd.trans (Nat.le_self_pow hh d))
    gcongr
  refine ⟨p * (r-1), (show M ≤ r-1 by omega).trans (Nat.le_mul_of_pos_left _ hp),
    dvd_mul_right _ _, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min H (m := r-1) (by change r-1 < r; omega))
  · rw [← Nat.mul_succ, show (r-1).succ = r by omega]
    exact hr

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
