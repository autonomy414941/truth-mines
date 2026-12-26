module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

/-!
# Keeping the largest fibres

For nonnegative weights on 18d points, d sufficiently large, keep
the d largest. Their 15/16 powers sum to at least the 15/16 power
of the original total. We deliberately allow ample slack in d.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.LexicographicSpectrum

def exponent : ℝ := 15 / 16

theorem exponent_pos : 0 < exponent := by norm_num [exponent]

variable {X : Type} [Fintype X]

theorem largest (a : X → ℝ) (d : ℕ) (hd : d ≤ Fintype.card X) :
    ∃ s : Finset X, #s = d ∧ ∀ x ∈ s, ∀ y ∉ s, a y ≤ a x := by
  obtain ⟨t, ht, ct⟩ := (univ : Finset X).exists_subset_card_eq (by simpa using hd : d ≤ #univ)
  obtain ⟨s, hs, best⟩ := (univ.powersetCard d).exists_max_image (fun u => ∑ x ∈ u, a x)
    ⟨t, mem_powersetCard.mpr ⟨ht,ct⟩⟩
  have cs := (mem_powersetCard.mp hs).2
  refine ⟨s, cs, ?_⟩
  intro x hx y hy
  have hy' : y ∉ s.erase x := fun e => hy (mem_of_mem_erase e)
  have he : #(insert y (s.erase x)) = d := by
    rw [card_insert_of_notMem hy', card_erase_add_one hx, cs]
  have z := best _ (mem_powersetCard.mpr ⟨subset_univ _, he⟩)
  rw [sum_insert hy'] at z
  exact le_of_add_le_add_right (z.trans_eq (add_sum_erase _ a hx).symm)

/-- Uniform lower bound on the gain of one retained weight.
Here t is the sixteenth root of the weight. -/
theorem gain {b x : ℝ} (hb : 0 ≤ b) (hx : b ≤ x) (h1 : x ≤ 1) :
    b ^ exponent * (1 - x) ≤ 16 * (x ^ exponent - x) := by
  have x0 := hb.trans hx
  let t := x ^ (1 / 16 : ℝ)
  have t0 : 0 ≤ t := Real.rpow_nonneg x0 _
  have tp : t ^ 16 = x := by
    simpa [t] using Real.rpow_inv_natCast_pow x0 (by decide : (16 : ℕ) ≠ 0)
  have te : x ^ exponent * t = x := by
    unfold t
    rw [← Real.rpow_add' x0 (by norm_num [exponent])]
    norm_num [exponent]
  have r := one_add_mul_le_pow (a := t - 1) (by linarith) 16
  rw [show 1 + (t - 1) = t by ring, tp] at r
  norm_num at r
  calc b ^ exponent * (1 - x)
      ≤ x ^ exponent * (1 - x) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hb hx exponent_pos.le) (by linarith)
    _ ≤ x ^ exponent * (16 * (1 - t)) := mul_le_mul_of_nonneg_left
        (by linarith) (Real.rpow_nonneg x0 _)
    _ = _ := by linear_combination -16 * te

theorem small_weight {b : ℝ} (hb : 0 ≤ b) (h : 512 ^ 16 * b ≤ 1) :
    512 * b ≤ b ^ exponent := by
  have rt : (512 : ℝ) * b ^ (1 / 16 : ℝ) ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := 16) (by decide) zero_le_one
    rw [mul_pow, one_pow]
    have tp : (b ^ (1 / 16 : ℝ)) ^ 16 = b := by
      simpa using Real.rpow_inv_natCast_pow hb (by decide : (16 : ℕ) ≠ 0)
    rwa [tp]
  calc 512 * b = (512 * b ^ (1 / 16 : ℝ)) * b ^ exponent := by
        rw [mul_assoc, ← Real.rpow_add' hb (by norm_num [exponent])]
        norm_num [exponent]
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hb _) rt

theorem normalized (a : X → ℝ) (na : ∀ i, 0 ≤ a i) (tot : ∑ i, a i = 1)
    (s : Finset X) (h : s = univ ∨
      (512 ^ 16 ≤ #s ∧ Fintype.card X = 18 * #s ∧
        ∀ x ∈ s, ∀ y ∉ s, a y ≤ a x)) :
    1 ≤ ∑ i ∈ s, a i ^ exponent := by
  have ha (i : X) : a i ≤ 1 :=
    (single_le_sum (f := a) (fun j _ => na j) (mem_univ i)).trans_eq tot
  rcases h with rfl | ⟨ds, cx, big⟩
  · rw [← tot]
    apply sum_le_sum
    intro i _
    have g := gain le_rfl (na i) (ha i)
    rw [Real.zero_rpow exponent_pos.ne', zero_mul] at g
    linarith
  have dn : 3 ≤ #s := le_trans (by decide) ds
  obtain ⟨j, hj, hj'⟩ := s.exists_min_image a (card_pos.mp (by omega))
  let b := a j
  have nb : 0 ≤ b := na j
  have sa := (sum_le_univ_sum_of_nonneg (s := s) na).trans_eq tot
  have mb : (↑(#s) : ℝ) * b ≤ 1 := by
    simpa [b] using (sum_le_sum hj').trans sa
  have hsmall : 512 * b ≤ b ^ exponent :=
    small_weight nb ((mul_le_mul_of_nonneg_right (by exact_mod_cast ds) nb).trans mb)
  have tail : ∑ i ∈ univ \ s, a i ≤ (18 * ↑(#s)) * b := by
    calc ∑ i ∈ univ \ s, a i
        ≤ ∑ _ ∈ univ \ s, b := sum_le_sum fun i hi => big j hj i (mem_sdiff.mp hi).2
      _ ≤ ∑ _ : X, b := sum_le_univ_sum_of_nonneg fun _ => nb
      _ = _ := by simp [cx]
  have g : b ^ exponent * (↑(#s) - ∑ i ∈ s, a i) ≤
      16 * (∑ i ∈ s, a i ^ exponent - ∑ i ∈ s, a i) := by
    simpa only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
      using sum_le_sum (s := s) (fun i hi => gain nb (hj' i hi) (ha i))
  have gap : 16 * ((18 * ↑(#s)) * b) ≤ b ^ exponent * (↑(#s) - ∑ i ∈ s, a i) := by
    have d3 : (3 : ℝ) ≤ #s := by exact_mod_cast dn
    calc 16 * ((18 * ↑(#s)) * b)
        ≤ 512 * b * (↑(#s) - ∑ i ∈ s, a i) := by
          rw [show 16 * ((18 * ↑(#s)) * b) = 288 * ↑(#s) * b by ring,
            show 512 * b * (↑(#s) - ∑ i ∈ s, a i) =
              (512 * (↑(#s) - ∑ i ∈ s, a i)) * b by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) nb
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by linarith)
  have split := (sum_sdiff (f := a) (subset_univ s)).trans tot
  linarith only [split, tail, gap, g]

/-- At full rank all weights can be kept, including for a tiny alphabet. -/
theorem select_weights (a : X → ℝ) (na : ∀ i, 0 ≤ a i)
    (d : ℕ) (hd : Fintype.card X = d ∨ (512 ^ 16 ≤ d ∧ Fintype.card X = 18 * d)) :
    ∃ s : Finset X, #s ≤ d ∧ (∑ i, a i) ^ exponent ≤ ∑ i ∈ s, a i ^ exponent := by
  let A := ∑ i, a i
  have nA : 0 ≤ A := sum_nonneg fun i _ => na i
  rcases nA.eq_or_lt with h|pos
  · exact ⟨∅, by simp, by rw [← show 0 = ∑ i, a i from h, Real.zero_rpow exponent_pos.ne',
      sum_empty]⟩
  let u := fun i => a i / A
  obtain ⟨s, cs, big⟩ := largest u d (by rcases hd with h|⟨_,h⟩ <;> omega)
  refine ⟨s, cs.le, ?_⟩
  have ns : ∑ i, u i = 1 := by
    simp only [u, ← sum_div, A, div_self pos.ne']
  have mass := normalized u (fun i => div_nonneg (na i) pos.le) ns s (by
    rcases hd with h|⟨h,c⟩
    · exact Or.inl (eq_univ_of_card s (cs.trans h.symm))
    · exact Or.inr ⟨cs.symm ▸ h, by rw [cs, c], big⟩)
  simp only [u, Real.div_rpow (na _) pos.le, ← sum_div] at mass
  simpa only [one_mul] using (le_div_iff₀ (Real.rpow_pos_of_pos pos exponent)).mp mass

end TruthMines.Results.LexicographicSpectrum
