module

public import TruthMines.Results.AffineInvariance.Assemble
public import TruthMines.Results.AffineInvariance.Retained

/-! # The uniform upper bound -/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset Real Chebyshev
open scoped Classical

variable {p K Q t : ℕ} [Fact p.Prime]

lemma family_bounds (hK : 2 ≤ K) (hQ : Q = Nat.lcmUpto K ^ t) (ht : 0 < t)
    (hp : Q ^ 12 ≤ p) :
    valid (maps p Q) ∧ retained (maps p Q) K t ∧ 4 * (maps p Q).card ^ 2 ≤ p ∧
      0 < (maps p Q).card ∧ t * (maps p Q).card ≤ p := by
  have hk : K ≤ Nat.lcmUpto K := le_lcm (by omega) le_rfl
  have hkQ : K ≤ Q := by rw [hQ]; exact hk.trans (Nat.le_self_pow ht.ne' _)
  have htQ : t ≤ Q := by
    rw [hQ]
    exact (Nat.lt_pow_self (n := t) (show 1 < Nat.lcmUpto K by omega)).le
  have h2 : 2 ≤ Q := hK.trans hkQ
  have hpos : 0 < Q := by omega
  have hj : 2 * Q ^ 3 < p := calc
    _ ≤ Q * Q ^ 3 := Nat.mul_le_mul_right _ h2
    _ = Q ^ 4 := by ring
    _ < Q ^ 12 := Nat.pow_lt_pow_right h2 (by decide)
    _ ≤ p := hp
  have hs : 2 * Q < p := lt_of_le_of_lt (Nat.mul_le_mul_left 2
    (Nat.le_self_pow (by decide : 3 ≠ 0) Q)) hj
  have hm : (maps p Q).card ≤ Q ^ 5 := by
    rw [maps_card hs hj]
    calc
      _ ≤ Q * Q * Q ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 (Nat.card_divisors_le_self Q))
      _ = _ := by ring
  refine ⟨maps_valid hs, maps_retained hK hQ hkQ htQ hs hj, ?_, ?_, ?_⟩
  · have h4 : 4 ≤ Q ^ 2 := by nlinarith
    exact (Nat.mul_le_mul h4 (Nat.pow_le_pow_left hm 2)).trans (by
      rw [show Q ^ 2 * (Q ^ 5) ^ 2 = Q ^ 12 by ring]; exact hp)
  · rw [maps_card hs hj]
    have hd := card_pos.mpr (show Q.divisors.Nonempty from ⟨1, Nat.one_mem_divisors.mpr hpos.ne'⟩)
    positivity
  · refine (Nat.mul_le_mul htQ hm).trans ?_
    rw [show Q * Q ^ 5 = Q ^ 6 by ring]
    exact (Nat.pow_le_pow_right hpos (by decide : 6 ≤ 12)).trans hp

lemma construction (hK : 2 ≤ K) (ht : 0 < t) (hc : 100 * (t : ℝ) * K ≤ log p) :
    ∃ A : Finset (ZMod p), A.card = p / 2 ∧
      ∀ a b, allowed K a b → t * changes A a b ≤ 34 * (p : ℝ) := by
  let Q := Nat.lcmUpto K ^ t
  have hQ : 0 < Q := pow_pos (Nat.lcmUpto_pos K) _
  have hp := (Fact.out : p.Prime).pos
  have he : Q ^ 12 ≤ p := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    unfold Q
    rw [Nat.cast_pow, log_pow, Nat.cast_pow, log_pow, ← psi_eq_log_lcmUpto]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (psi_bounds hK).2 (Nat.cast_nonneg (α := ℝ) t)]
  obtain ⟨hv,hr,hm,hpos,htm⟩ := family_bounds hK rfl ht he
  exact balanced_of_family hv hr hm hpos htm

theorem upper (p : ℕ) [Fact p.Prime] (hK : 2 ≤ K) :
    ∃ A : Finset (ZMod p), A.card = p / 2 ∧
      ∀ a b, allowed K a b → changes A a b ≤ 10000 * scale p K := by
  have hL : 0 < log p := log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hk : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  by_cases h : 100 * (K : ℝ) ≤ log p
  · let t := ⌊log p / (100 * K)⌋₊
    have hc : (0 : ℝ) < 100 * K := by positivity
    have ht : 0 < t := Nat.floor_pos.mpr ((one_le_div hc).mpr h)
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hl : 100 * (t : ℝ) * K ≤ log p := by
      have := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hL.le hc.le))
      unfold t
      linarith
    have hu : log p ≤ 200 * (t : ℝ) * K := by
      have he : log p / (100 * K) ≤ 2 * (t : ℝ) :=
        (Nat.lt_floor_add_one _).le.trans (by change (t : ℝ) + 1 ≤ _; linarith)
      linarith [(div_le_iff₀ hc).mp he]
    obtain ⟨A,hA,hbound⟩ := construction hK ht hl
    refine ⟨A,hA,fun a b hab => ?_⟩
    rw [scale, min_eq_right ((div_le_one hL).mpr (by linarith)), ← mul_div_assoc,
      ← mul_div_assoc, le_div_iff₀ hL]
    calc
      _ ≤ changes A a b * (200 * t * K) := mul_le_mul_of_nonneg_left hu (changes_nonneg _ _ _)
      _ = 200 * (t * changes A a b) * K := by ring
      _ ≤ 200 * (34 * (p : ℝ)) * K := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound a b hab) (by norm_num)) hk.le
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hk.le]
  · obtain ⟨A,_,hA⟩ := exists_subset_card_eq
      (show p / 2 ≤ (univ : Finset (ZMod p)).card by rw [card_univ, ZMod.card]; omega)
    refine ⟨A,hA,fun a b _ => (changes_le A a b).trans ?_⟩
    have hm : 1 / 100 ≤ min 1 ((K : ℝ) / log p) :=
      le_min (by norm_num) ((le_div_iff₀ hL).mpr (by linarith))
    unfold scale
    nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) p)]

end TruthMines.Results.AffineInvariance
