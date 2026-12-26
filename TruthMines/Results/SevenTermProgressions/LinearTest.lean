module

public import TruthMines.Results.SevenTermProgressions.Binning
public import TruthMines.Results.SevenTermProgressions.LinearRows
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the linear test

A pair from the finite certificate expresses a positive multiple (at most
six) of the row cost as a sum of distances from cell endpoints with
nonnegative integer coefficients, plus a nonnegative multiple of the
period. At least one distance has positive coefficient.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SevenTermProgressions.LinearTest

variable {a b k i j : ℕ} {p x u v z w : ℤ} {f : Seq}

def weight (p : ℤ) (i : ℕ) (x : ℤ) : ℤ :=
  knot i (idx p x) * p + slope i (idx p x) * (12*x % p)

private theorem bounds {r : ℕ} (hi : i < 7) (hr : r < 10) :
    -20 ≤ knot i r ∧ knot i r ≤ 20 := by
  have check : ((List.range 7).all fun l => (List.range 10).all fun t =>
      -20 ≤ knot l t && knot l t ≤ 20) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at check
  exact check i hi r hr

theorem bound (hp : 0 < p) (h : Valid p x) (i : ℕ) (hi : i < 7) :
    -20*p ≤ weight p i x ∧ weight p i x ≤ 20*p := by
  obtain ⟨hl,hu⟩ := bounds hi (show idx p x < 10 by have := h.1; omega)
  obtain ⟨hl',hu'⟩ := bounds hi (show idx p x + 1 < 10 by have := h.1; omega)
  have a := Int.emod_nonneg (12*x) hp.ne'
  have b := sub_nonneg.mpr (Int.emod_lt_of_pos (12*x) hp).le
  unfold weight slope
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl b, mul_le_mul_of_nonneg_right hl' a]
  · linarith [mul_le_mul_of_nonneg_right hu b, mul_le_mul_of_nonneg_right hu' a]

private theorem knot_sum (r : ℕ) (hr : r < 10) : ∑ i ∈ range 7, knot i r = 0 := by
  have check : ((List.range 10).all fun s => sum7 (fun i => knot i s) == 0) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, sum7_eq] at check
  exact check r hr

theorem balance (h : Valid p x) : ∑ i ∈ range 7, weight p i x = 0 := by
  have hx := h.1
  simp only [weight, slope, sum_add_distrib, ← sum_mul, sum_sub_distrib,
    knot_sum (idx p x) (by omega), knot_sum (idx p x + 1) (by omega)]
  ring

private theorem cost (h : Parts p f a b k z w u v) :
    (∑ i ∈ range 7, weight p i (f i)) = U a b k*u + V a b k*v + W a b k*p := by
  simp only [U, V, W, sum7_eq, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [weight, h.index i (mem_range.mp hi), (h i (mem_range.mp hi)).2]
  ring

private theorem margin {R : ℤ} (lo : p ≤ 10000*R) (hi : p ≤ 10000*(p-R)) (A : ℤ) :
    p * |A| + 10000 * p * min A 0 ≤ 10000 * A * R := by
  rcases le_total 0 A with h | h
  · rw [abs_of_nonneg h, min_eq_right h]
    linarith [mul_le_mul_of_nonneg_left lo h]
  · rw [abs_of_nonpos h, min_eq_left h]
    linarith [mul_le_mul_of_nonneg_left hi (neg_nonneg.mpr h)]

private theorem dual {l s t c e : ℤ} (hp : 0 < p)
    (hi : p ≤ 10000*(u+s*v-p*c)) (hi' : p ≤ 10000*(p-(u+s*v-p*c)))
    (hj : p ≤ 10000*(u+t*v-p*e)) (hj' : p ≤ 10000*(p-(u+t*v-p*e)))
    (hst : 0 < t-s) (hst' : t-s ≤ 6)
    (U V W : ℤ) (hl : l = U*u + V*v + W*p)
    (h : t*U-V ≠ 0 ∨ V-s*U ≠ 0)
    (hd : 0 ≤ (t-s)*W + (t*U-V)*c + (V-s*U)*e + min (t*U-V) 0 + min (V-s*U) 0) :
    0 ≤ l ∧ p ≤ 60000*l := by
  have nonzero : 1 ≤ |t*U-V| + |V-s*U| := by
    rcases h with h | h
    · have h₁ := abs_pos.mpr h
      have h₂ := abs_nonneg (V-s*U)
      omega
    · have h₁ := abs_pos.mpr h
      have h₂ := abs_nonneg (t*U-V)
      omega
  have hh : p ≤ 10000*(t-s)*l := by
    rw [hl]
    linarith only [mul_le_mul_of_nonneg_left nonzero hp.le, margin hi hi' (t*U-V),
      margin hj hj' (V-s*U), mul_nonneg hp.le hd]
  have pos : 0 ≤ l := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hst.le h.le]
  exact ⟨pos, by linarith [mul_le_mul_of_nonneg_right hst' pos]⟩

theorem detect (hp : 0 < p) (hf : Linear f) (hv : ∀ i < 7, Valid p (f i)) :
    0 ≤ (∑ i ∈ range 7, weight p i (f i)) ∧
    (p ≤ 60000 * (∑ i ∈ range 7, weight p i (f i)) ∨ Linear (fun i => (6*f i) % p)) := by
  obtain ⟨a,b,k,z,w,u,v,ha,hb,hk,h⟩ := decompose hp hf (hv 0 (by decide)).1
  have hl (i : ℕ) (hi : i < 7) : label a b k i < 9 := by
    rw [← h.index i hi]
    exact (hv i hi).1
  rcases certificate ha hb hk hl with ⟨hU,hV,hW,he⟩ | ⟨i,j,hij,hj,he⟩
  · refine ⟨?_, Or.inr (h.lift hp hf he)⟩
    rw [cost h, hU, hV, hW]
    simp
  · have hi := hij.trans hj
    have H := (hv i hi).2
    have G := (hv j hj).2
    rw [(h i hi).2] at H
    rw [(h j hj).2] at G
    simp only [pair, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at he
    have hh := dual hp H.1 H.2 G.1 G.2 (by omega) (by omega)
      (U a b k) (V a b k) (W a b k) (cost h) he.1 he.2
    exact ⟨hh.1, Or.inl hh.2⟩

def testLinear : RowTest Linear 6 where
  valid := Valid
  weight := weight
  bound := bound
  balance := fun _ h => balance h
  detect := detect

end TruthMines.Results.SevenTermProgressions.LinearTest
