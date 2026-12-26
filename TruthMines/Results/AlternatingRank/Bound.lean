module

public import TruthMines.Results.AlternatingRank.Tree
public import TruthMines.Results.AlternatingRank.Subspace

/-!
A parity decision tree bound with degree growth √(32/3) per step.
The statement keeps the even and odd cases together in natural numbers.
-/

@[expose] public section

namespace TruthMines.AlternatingRank

theorem charge_eq (b k : ℕ) :
    charge b k = (32^(k/2) * 4^(k%2) * b) / 3^(k/2) := by
  unfold charge
  have he : 2^k = (4:ℕ)^(k/2) * 2^(k%2) := by
    calc
      _ = 2^(2*(k/2) + k%2) := by rw [Nat.div_add_mod]
      _ = _ := by rw [pow_add, pow_mul]; rfl
  rw [he, show (32:ℕ) = 8*4 by decide, mul_pow, show (4:ℕ)^(k%2) = 2^(k%2) * 2^(k%2) by
    rw [← mul_pow]; rfl]
  congr 1
  ring

theorem charge_double (b k : ℕ) : 2 * charge b k ≤ charge b (k+1) := by
  rw [charge_eq, charge_eq, Nat.le_div_iff_mul_le (by positivity)]
  have he := Nat.div_mul_le_self (32^(k/2) * 4^(k%2) * b) (3^(k/2))
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [show (k+1)/2 = k/2 by omega, show (k+1)%2 = 1 by omega, h]
    rw [h] at he
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2 he).trans (by
      simp only [pow_zero, pow_one]
      nlinarith only [Nat.zero_le (32^(k/2) * b)])
  · rw [show (k+1)/2 = k/2+1 by omega, show (k+1)%2 = 0 by omega, h]
    rw [pow_succ 3, pow_succ 32, pow_zero]
    rw [h] at he
    have := Nat.mul_le_mul_left 6 he
    simp only [pow_one] at *
    nlinarith only [this, Nat.zero_le (32^(k/2) * b)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bounded_tree (k b : ℕ) (f : Bits ι → Bit)
    (h : Degree f (k+2)) (hb : (xorTable f).rank ≤ 2^b) :
    Computes f (1 + 2 * charge b k) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨U,hu,hp⟩ := degree_drop f 0 b h hb
    obtain ⟨t,ht,he⟩ := coset_tree f U _ 1 hu
      (fun P hP a => affine_tree _ (hp P hP a))
    exact ⟨t,by omega,he⟩
  | succ k ih =>
    obtain ⟨U,hu,hp⟩ := degree_drop f (k+1) b h hb
    obtain ⟨t,ht,he⟩ := coset_tree f U _ (1 + 2 * charge b k) hu
      (fun P hP a => ih _ (hp P hP a) ((rank_affine f P a).trans hb))
    have hc := charge_double b k
    exact ⟨t,by omega,he⟩

/-- For binary degree at most k+2 and real XOR sign rank r,
the worst-case parity query depth is at most
1 + 2 (32/3)^⌊k/2⌋ 4^(k mod 2) ⌈log₂ r⌉. -/
theorem parity_tree (k : ℕ) (f : Bits ι → Bit) (h : Degree f (k+2)) :
    ∃ t : Tree ι, (∀ x, t.run x = f x) ∧
      3^(k/2) * t.depth ≤ 3^(k/2) +
        2 * 32^(k/2) * 4^(k%2) * Nat.clog 2 (xorTable f).rank := by
  obtain ⟨t,ht,he⟩ := bounded_tree k (Nat.clog 2 (xorTable f).rank)
    f h (Nat.le_pow_clog (by decide) _)
  rw [charge_eq] at ht
  refine ⟨t,he, ?_⟩
  have hh := Nat.mul_le_mul_left (3^(k/2)) ht
  have hd := Nat.div_mul_le_self (32^(k/2) * 4^(k%2) * Nat.clog 2 (xorTable f).rank) (3^(k/2))
  nlinarith only [hh, hd]

end TruthMines.AlternatingRank
