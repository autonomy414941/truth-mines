module

public import TruthMines.Results.LogBipartisation.Rings

/-!
# The winding obstruction to three colors
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

namespace Rings

open SimpleGraph

private def turn (a b : Fin 3) : ℤ :=
  if (b.val + 3 - a.val) % 3 = 1 then 1 else -1

private lemma reverse : ∀ a b, a ≠ b → turn b a = -turn a b := by decide

private lemma square : ∀ a b c d, a ≠ b → b ≠ c → c ≠ d → a ≠ d →
    turn a b + turn b c + turn c d = turn a d := by decide

private def total (f : ℕ → Fin 3) (n : ℕ) :=
  ∑ i ∈ range n, turn (f i) (f (i+1))

private lemma total_step (f : ℕ → Fin 3) (n : ℕ) :
    total f (n+1) = total f n + turn (f n) (f (n+1)) :=
  sum_range_succ ..

private lemma total_parity (f : ℕ → Fin 3) (n : ℕ) :
    total f n % 2 = (n : ℤ) % 2 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total_step]
    unfold turn
    split <;> omega

variable {m : ℕ} (hm : 3 ≤ m) (c : (block m).Coloring (Fin 3))

private def colors (c : (block m).Coloring (Fin 3)) (j i : ℕ) : Fin 3 :=
  c (site m j i)

include hm in
private lemma triples {j : ℕ} (hj : j < 2^m) (n : ℕ) (hn : n ≤ 2*width m j) :
    total (colors c j) n + turn (colors c j n) (colors c (j+1) (3*n)) =
    turn (colors c j 0) (colors c (j+1) 0) + total (colors c (j+1)) (3*n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    specialize ih (by omega)
    have h₁ := c.valid ((Step.up j n hj (by omega)).adj hm)
    have h₂ := c.valid ((Step.along (j+1) (3*n) hj (by rw [width_succ]; omega)).adj hm)
    have h₃ := c.valid ((Step.along (j+1) (3*n+1) hj (by rw [width_succ]; omega)).adj hm)
    have h₄ := c.valid ((Step.across j n hj hn).adj hm)
    have h₅ := c.valid ((Step.along (j+1) (3*n+2) hj (by rw [width_succ]; omega)).adj hm)
    have h₆ := c.valid ((Step.up j (n+1) hj hn).adj hm)
    have h₇ := c.valid ((Step.along j n hj.le hn).adj hm)
    rw [Nat.mul_succ, total_step, total_step _ (3*n+2), total_step _ (3*n+1),
      total_step _ (3*n)]
    unfold colors at ih ⊢
    have q₁ := square _ _ _ _ h₁ h₂ h₃ h₄
    rw [Nat.mul_succ] at h₆
    have q₂ := square _ _ _ _ h₄ h₅ (Ne.symm h₆) h₇
    rw [reverse _ _ h₆] at q₂
    simp only [show 3*n+1+1 = 3*n+2 by omega, show 3*n+2+1 = 3*n+3 by omega] at q₁ q₂ ⊢
    omega

include hm in
private lemma constant_rows (j : ℕ) (hj : j ≤ 2^m) :
    total (colors c 0) (2*m) = total (colors c j) (2*width m j) := by
  induction j with
  | zero => rw [width_zero]
  | succ j ih =>
    rw [ih (by omega)]
    have h := triples hm c hj _ le_rfl
    have eq : 3 * (2 * width m j) = 2 * width m (j+1) := by rw [width_succ]; omega
    rw [eq] at h
    have a : ∀ k, colors c k (2*width m k) = colors c k 0 := by simp [colors]
    rw [a, a] at h
    omega

include hm in
private lemma cap_total (n : ℕ) (hn : n ≤ width m (2^m)) :
    total (colors c (2^m)) (2*n) + turn (colors c (2^m) (2*n)) (c (pole m)) =
    turn (colors c (2^m) 0) (c (pole m)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    specialize ih (by omega)
    have h₁ := c.valid ((Step.along (2^m) (2*n) le_rfl (by omega)).adj hm)
    have h₂ := c.valid ((Step.along (2^m) (2*n+1) le_rfl (by omega)).adj hm)
    have h₃ := c.valid ((Step.cap (n+1) hn).adj hm)
    have h₄ := c.valid ((Step.cap n (by omega)).adj hm)
    rw [Nat.mul_succ] at h₃ ⊢
    have h := square _ _ _ _ h₁ h₂ h₃ h₄
    rw [total_step _ (2*n+1), total_step _ (2*n)]
    unfold colors at ih ⊢
    simp only [show 2*n+1+1 = 2*n+2 by omega] at h ⊢
    omega

private lemma twice :
    total (colors c 0) (2*m) = 2 * total (colors c 0) m := by
  rw [two_mul, total, sum_range_add, two_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  unfold colors
  rw [bottom m i (by omega), Nat.add_assoc, bottom m (i+1) (by omega)]

include hm in
theorem block_not_three (ho : m%2 = 1) : ¬ (block m).Colorable 3 := by
  rintro ⟨d⟩
  have h := cap_total hm d _ le_rfl
  have htop : colors d (2^m) (2*width m (2^m)) = colors d (2^m) 0 := by simp [colors]
  rw [htop, ← constant_rows hm d _ le_rfl, twice] at h
  have := total_parity (colors d 0) m
  omega

end Rings
end TruthMines.Results.LogBipartisation
