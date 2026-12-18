module

public import TruthMines.OddCosine.Phase

/-!
# Exact local moment and Pascal sum-of-squares parity inequality
-/

@[expose] public section

noncomputable section

namespace TruthMines.OddCosine

open Finset Function Real
open scoped Classical ComplexConjugate

open TruthMines.Core.InformationTheory.SubsetSum

def LCos (s : ℕ) : ℝ :=
  1 + 2 * (s : ℝ) * rCos s / ((s : ℝ) + 1)

theorem one_lt_LCos {s : ℕ} (hs : 1 ≤ s) : 1 < LCos s := by
  have hr := rCos_pos hs
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  unfold LCos
  have hpos : 0 < 2 * (s : ℝ) * rCos s / ((s : ℝ) + 1) := by positivity
  linarith

theorem LCos_pos {s : ℕ} (hs : 1 ≤ s) : 0 < LCos s :=
  lt_trans zero_lt_one (one_lt_LCos hs)

def gammaCos (s : ℕ) : ℝ :=
  LCos s / base s

theorem base_mul_gammaCos (s : ℕ) : base s * gammaCos s = LCos s :=
  mul_div_cancel₀ _ (base_pos s).ne'

def muCos (s : ℕ) : ℝ :=
  2 * (s : ℝ) * rCos s / ((s : ℝ) + 1 + 2 * (s : ℝ) * rCos s)

def W0 (s : ℕ) (A B : ℂ) : ℝ :=
  ∑ i ∈ range (s + 1), ((s.choose i : ℝ) ^ 2) * ‖A‖ ^ (2 * (s - i)) * ‖B‖ ^ (2 * i)

def W1 (s : ℕ) (A B : ℂ) : ℝ :=
  2 * rCos s * (A * conj B).re *
    ∑ i ∈ range s, (s.choose i : ℝ) * (s.choose (i + 1) : ℝ) *
      ‖A‖ ^ (2 * (s - 1 - i)) * ‖B‖ ^ (2 * i)

private def bTerm (s : ℕ) (A B : ℂ) (i : ℕ) : ℂ :=
  (s.choose i : ℂ) * A ^ (s - i) * B ^ i

private theorem bTerm_diag (s : ℕ) (A B : ℂ) (i : ℕ) :
    (bTerm s A B i * conj (bTerm s A B i)).re =
      ((s.choose i : ℝ) ^ 2) * ‖A‖ ^ (2 * (s - i)) * ‖B‖ ^ (2 * i) := by
  have h : bTerm s A B i * conj (bTerm s A B i) =
      ((((s.choose i : ℝ) ^ 2) * ‖A‖ ^ (2 * (s - i)) * ‖B‖ ^ (2 * i) : ℝ) : ℂ) := by
    rw [conj_pair, bTerm, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
    push_cast
    rw [Nat.mul_comm 2 (s - i), Nat.mul_comm 2 i, pow_mul, pow_mul]
    ring
  rw [h, Complex.ofReal_re]

private theorem bTerm_step {s i : ℕ} (hi : i < s) (A B : ℂ) :
    (bTerm s A B i * conj (bTerm s A B (i + 1))).re =
      (s.choose i : ℝ) * (s.choose (i + 1) : ℝ) *
        ‖A‖ ^ (2 * (s - 1 - i)) * ‖B‖ ^ (2 * i) * (A * conj B).re := by
  have hsub1 : s - i = (s - 1 - i) + 1 := by omega
  have hsub2 : s - (i + 1) = s - 1 - i := by omega
  have hcalc : bTerm s A B i * conj (bTerm s A B (i + 1)) =
      (((s.choose i : ℝ) * (s.choose (i + 1) : ℝ) *
        ‖A‖ ^ (2 * (s - 1 - i)) * ‖B‖ ^ (2 * i) : ℝ) : ℂ) * (A * conj B) := by
    unfold bTerm
    rw [hsub1, hsub2, pow_succ A, pow_succ B, map_mul, map_mul, Complex.conj_natCast, map_mul]
    have hA : A ^ (s - 1 - i) * conj (A ^ (s - 1 - i)) = ((‖A‖ ^ (2 * (s - 1 - i)) : ℝ) : ℂ) := by
      rw [conj_pair, norm_pow, Nat.mul_comm 2, pow_mul]
      push_cast
      rfl
    have hB : B ^ i * conj (B ^ i) = ((‖B‖ ^ (2 * i) : ℝ) : ℂ) := by
      rw [conj_pair, norm_pow, Nat.mul_comm 2, pow_mul]
      push_cast
      rfl
    push_cast
    calc
      (s.choose i : ℂ) * (A ^ (s - 1 - i) * A) * B ^ i *
          ((s.choose (i + 1) : ℂ) * conj (A ^ (s - 1 - i)) * (conj (B ^ i) * conj B))
        = (s.choose i : ℂ) * (s.choose (i + 1) : ℂ) *
            (A ^ (s - 1 - i) * conj (A ^ (s - 1 - i))) *
            (B ^ i * conj (B ^ i)) * (A * conj B) := by ring
      _ = _ := by
          rw [hA, hB]
          push_cast
          ring
  rw [hcalc, Complex.re_ofReal_mul]

theorem local_moment (s : ℕ) (A B : ℂ) :
    ∑ m : Mode s, prob s m * ‖A + rotor s m * B‖ ^ (2 * s) = W0 s A B + W1 s A B := by
  have hexp (m : Mode s) :
      ((‖A + rotor s m * B‖ ^ (2 * s) : ℝ) : ℂ) =
        ∑ i ∈ range (s + 1), ∑ j ∈ range (s + 1),
          (bTerm s A B i * conj (bTerm s A B j)) * (rotor s m ^ i * conj (rotor s m ^ j)) := by
    have hnorm : ((‖A + rotor s m * B‖ ^ (2 * s) : ℝ) : ℂ) =
        (A + rotor s m * B) ^ s * conj ((A + rotor s m * B) ^ s) := by
      rw [conj_pair, norm_pow, Nat.mul_comm 2 s, pow_mul, Complex.ofReal_pow, Complex.ofReal_pow]
    have hpow : (A + rotor s m * B) ^ s = ∑ i ∈ range (s + 1), bTerm s A B i * rotor s m ^ i := by
      rw [add_comm, add_pow]
      apply sum_congr rfl
      intro i _
      unfold bTerm
      rw [mul_pow]
      ring
    rw [hnorm, hpow, map_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul]
    ring
  have hsumC :
      (∑ m : Mode s, (prob s m : ℂ) * ((‖A + rotor s m * B‖ ^ (2 * s) : ℝ) : ℂ)) =
        ∑ i ∈ range (s + 1), ∑ j ∈ range (s + 1),
          (bTerm s A B i * conj (bTerm s A B j)) * (K s i j : ℂ) := by
    simp_rw [hexp, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    have hi' : i ≤ s := Nat.le_of_lt_succ (mem_range.mp hi)
    have hj' : j ≤ s := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [← rotate_kernel hi' hj', mul_sum]
    apply sum_congr rfl
    intro m _
    ring
  have hre := congrArg Complex.re hsumC
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re,
    Complex.re_sum, mul_comm _ (K s _ _ : ℂ), Complex.re_ofReal_mul] at hre
  rw [hre]
  have hKsplit (i j : ℕ) :
      K s i j = (if i = j then 1 else 0) + (if i + 1 = j then rCos s else 0) +
        (if j + 1 = i then rCos s else 0) := by
    unfold K
    split_ifs <;> first | omega | ring
  simp_rw [hKsplit, add_mul, sum_add_distrib]
  have h0 :
      (∑ i ∈ range (s + 1), ∑ j ∈ range (s + 1),
        (if i = j then (1 : ℝ) else 0) * (bTerm s A B i * conj (bTerm s A B j)).re) =
      W0 s A B := by
    unfold W0
    apply sum_congr rfl
    intro i hi
    rw [sum_eq_single i]
    · simp only [↓reduceIte, one_mul, bTerm_diag]
    · intro j _ hne
      have hne' : i ≠ j := hne.symm
      simp [hne']
    · intro hnot
      exact False.elim (hnot hi)
  have h1 :
      (∑ i ∈ range (s + 1), ∑ j ∈ range (s + 1),
        (if i + 1 = j then rCos s else 0) * (bTerm s A B i * conj (bTerm s A B j)).re) =
      rCos s * (A * conj B).re *
        ∑ i ∈ range s, (s.choose i : ℝ) * (s.choose (i + 1) : ℝ) *
          ‖A‖ ^ (2 * (s - 1 - i)) * ‖B‖ ^ (2 * i) := by
    rw [sum_range_succ]
    have hlast :
        (∑ j ∈ range (s + 1),
          (if s + 1 = j then rCos s else 0) * (bTerm s A B s * conj (bTerm s A B j)).re) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hj' : j < s + 1 := mem_range.mp hj
      have hne : s + 1 ≠ j := by omega
      simp [hne]
    rw [hlast, add_zero, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i < s := mem_range.mp hi
    rw [sum_eq_single (i + 1)]
    · simp only [↓reduceIte, bTerm_step hi']
      ring
    · intro j _ hne
      have hne' : i + 1 ≠ j := hne.symm
      simp [hne']
    · intro hnot
      exact False.elim (hnot (mem_range.mpr (by omega)))
  have h2 :
      (∑ i ∈ range (s + 1), ∑ j ∈ range (s + 1),
        (if j + 1 = i then rCos s else 0) * (bTerm s A B i * conj (bTerm s A B j)).re) =
      (∑ i ∈ range (s + 1), ∑ j ∈ range (s + 1),
        (if i + 1 = j then rCos s else 0) * (bTerm s A B i * conj (bTerm s A B j)).re) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    congr 1
    have hconj : conj (bTerm s A B j * conj (bTerm s A B i)) =
        bTerm s A B i * conj (bTerm s A B j) := by
      simp [mul_comm]
    rw [← hconj, Complex.conj_re]
  rw [h0, h2, h1]
  unfold W1
  ring

private theorem succ_mul_choose (n : ℕ) :
    ∀ i : ℕ, (n + 1) * n.choose i = (n + 1).choose (i + 1) * (i + 1) := by
  induction n with
  | zero =>
    intro i
    cases i with
    | zero => simp
    | succ j => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 1 + 1)]
  | succ m ih =>
    intro i
    cases i with
    | zero => simp
    | succ j =>
      have h1 := ih j
      have h2 := ih (j + 1)
      have hp1 := Nat.choose_succ_succ (m + 1) (j + 1)
      have hp2 := Nat.choose_succ_succ m j
      nlinarith

private theorem choose_cross_nat (k i : ℕ) :
    (k + 1) * k.choose i * (k + 2).choose (i + 1) =
      (k + 2) * (k + 1).choose i * (k + 1).choose (i + 1) := by
  have h1 := succ_mul_choose k i
  have h2 := succ_mul_choose (k + 1) i
  apply Nat.mul_right_cancel (Nat.succ_pos i)
  calc
    (k + 1) * k.choose i * (k + 2).choose (i + 1) * (i + 1)
      = ((k + 1) * k.choose i) * ((k + 2).choose (i + 1) * (i + 1)) := by ring
    _ = ((k + 1).choose (i + 1) * (i + 1)) * ((k + 2) * (k + 1).choose i) := by rw [h1, ← h2]
    _ = (k + 2) * (k + 1).choose i * (k + 1).choose (i + 1) * (i + 1) := by ring

private theorem pascal_even (k : ℕ) (x y : ℝ) :
    (∑ i ∈ range (k + 2), (((k + 1).choose i : ℝ) ^ 2) *
        x ^ (2 * (k + 1 - i)) * y ^ (2 * i)) =
      (x ^ 2 + y ^ 2) *
          (∑ j ∈ range (k + 1), ((k.choose j : ℝ) * x ^ (k - j) * y ^ j) ^ 2) +
        2 * x * y * ∑ j ∈ range k,
          ((k.choose j : ℝ) * x ^ (k - j) * y ^ j) *
            ((k.choose (j + 1) : ℝ) * x ^ (k - (j + 1)) * y ^ (j + 1)) := by
  let a (j : ℕ) : ℝ := (k.choose j : ℝ) * x ^ (k - j) * y ^ j
  change _ = (x ^ 2 + y ^ 2) * (∑ j ∈ range (k + 1), a j ^ 2) +
      2 * x * y * ∑ j ∈ range k, a j * a (j + 1)
  rw [sum_range_succ' _ (k + 1), sum_range_succ _ k]
  have h0 : (((k + 1).choose 0 : ℝ) ^ 2) * x ^ (2 * (k + 1 - 0)) * y ^ (2 * 0) = x ^ 2 * a 0 ^ 2 := by
    dsimp [a]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_pow, one_mul]
    rw [show 2 * (k + 1) = 2 + k * 2 by omega, pow_add, pow_mul]
  have hk : (((k + 1).choose (k + 1) : ℝ) ^ 2) * x ^ (2 * (k + 1 - (k + 1))) *
      y ^ (2 * (k + 1)) = y ^ 2 * a k ^ 2 := by
    dsimp [a]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_pow, one_mul]
    rw [show 2 * (k + 1) = 2 + k * 2 by omega, pow_add, pow_mul]
    ring
  have hmid :
      (∑ j ∈ range k, (((k + 1).choose (j + 1) : ℝ) ^ 2) *
        x ^ (2 * (k + 1 - (j + 1))) * y ^ (2 * (j + 1))) =
      ∑ j ∈ range k, (y ^ 2 * a j ^ 2 + 2 * x * y * (a j * a (j + 1)) + x ^ 2 * a (j + 1) ^ 2) := by
    apply sum_congr rfl
    intro j hj
    have hj' : j < k := mem_range.mp hj
    have hlin : ((k + 1).choose (j + 1) : ℝ) * x ^ (k + 1 - (j + 1)) * y ^ (j + 1) =
        y * a j + x * a (j + 1) := by
      dsimp [a]
      rw [Nat.choose_succ_succ, Nat.cast_add,
        show k + 1 - (j + 1) = k - j by omega,
        show k - j = (k - (j + 1)) + 1 by omega]
      simp only [pow_succ]
      ring
    have hsq : (((k + 1).choose (j + 1) : ℝ) ^ 2) *
        x ^ (2 * (k + 1 - (j + 1))) * y ^ (2 * (j + 1)) =
        (((k + 1).choose (j + 1) : ℝ) * x ^ (k + 1 - (j + 1)) * y ^ (j + 1)) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm _ 2, Nat.mul_comm (j + 1) 2]
    rw [hsq, hlin]
    ring
  rw [h0, hk, hmid, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have hy : y ^ 2 * (∑ j ∈ range k, a j ^ 2) + y ^ 2 * a k ^ 2 =
      y ^ 2 * ∑ j ∈ range (k + 1), a j ^ 2 := by
    rw [sum_range_succ, mul_add]
  have hx : x ^ 2 * (∑ j ∈ range k, a (j + 1) ^ 2) + x ^ 2 * a 0 ^ 2 =
      x ^ 2 * ∑ j ∈ range (k + 1), a j ^ 2 := by
    rw [sum_range_succ' (fun j ↦ a j ^ 2) k, mul_add]
  linarith

private theorem pascal_odd (k : ℕ) (x y : ℝ) :
    ((k : ℝ) + 2) * (∑ i ∈ range (k + 1), ((k + 1).choose i : ℝ) *
        ((k + 1).choose (i + 1) : ℝ) * x ^ (2 * (k - i) + 1) * y ^ (2 * i + 1)) =
      ((k : ℝ) + 1) * (2 * x * y *
          (∑ j ∈ range (k + 1), ((k.choose j : ℝ) * x ^ (k - j) * y ^ j) ^ 2) +
        (x ^ 2 + y ^ 2) * ∑ j ∈ range k,
          ((k.choose j : ℝ) * x ^ (k - j) * y ^ j) *
            ((k.choose (j + 1) : ℝ) * x ^ (k - (j + 1)) * y ^ (j + 1))) := by
  let a (j : ℕ) : ℝ := (k.choose j : ℝ) * x ^ (k - j) * y ^ j
  change _ = ((k : ℝ) + 1) * (2 * x * y * (∑ j ∈ range (k + 1), a j ^ 2) +
      (x ^ 2 + y ^ 2) * ∑ j ∈ range k, a j * a (j + 1))
  have h1 : 2 * x * y * (∑ i ∈ range (k + 1), a i ^ 2) =
      ∑ i ∈ range (k + 1), 2 * ((k.choose i : ℝ) ^ 2) * x ^ (2 * (k - i) + 1) * y ^ (2 * i + 1) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp [a]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (k - i) 2, Nat.mul_comm i 2,
      pow_succ, pow_succ]
    ring
  have h2 : x ^ 2 * (∑ i ∈ range k, a i * a (i + 1)) =
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * (k.choose (i + 1) : ℝ) *
        x ^ (2 * (k - i) + 1) * y ^ (2 * i + 1) := by
    rw [sum_range_succ _ k, Nat.choose_eq_zero_of_lt (by omega : k < k + 1)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i < k := mem_range.mp hi
    dsimp [a]
    have hpow : x ^ 2 * x ^ (k - i) * x ^ (k - (i + 1)) = x ^ (2 * (k - i) + 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hypow : y ^ i * y ^ (i + 1) = y ^ (2 * i + 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      x ^ 2 * ((k.choose i : ℝ) * x ^ (k - i) * y ^ i *
          ((k.choose (i + 1) : ℝ) * x ^ (k - (i + 1)) * y ^ (i + 1)))
        = (k.choose i : ℝ) * (k.choose (i + 1) : ℝ) *
            (x ^ 2 * x ^ (k - i) * x ^ (k - (i + 1))) * (y ^ i * y ^ (i + 1)) := by ring
      _ = _ := by rw [hpow, hypow]
  have h3 : y ^ 2 * (∑ j ∈ range k, a j * a (j + 1)) =
      ∑ i ∈ range (k + 1), (if i = 0 then (0 : ℝ) else (k.choose (i - 1) : ℝ)) *
        (k.choose i : ℝ) * x ^ (2 * (k - i) + 1) * y ^ (2 * i + 1) := by
    rw [sum_range_succ' _ k]
    simp only [↓reduceIte, zero_mul, add_zero, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j < k := mem_range.mp hj
    have hne : j + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    dsimp [a]
    have hxpow : x ^ (k - j) * x ^ (k - (j + 1)) = x ^ (2 * (k - (j + 1)) + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hypow : y ^ 2 * y ^ j * y ^ (j + 1) = y ^ (2 * (j + 1) + 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    calc
      y ^ 2 * ((k.choose j : ℝ) * x ^ (k - j) * y ^ j *
          ((k.choose (j + 1) : ℝ) * x ^ (k - (j + 1)) * y ^ (j + 1)))
        = (k.choose j : ℝ) * (k.choose (j + 1) : ℝ) *
            (x ^ (k - j) * x ^ (k - (j + 1))) * (y ^ 2 * y ^ j * y ^ (j + 1)) := by ring
      _ = _ := by rw [hxpow, hypow]
  rw [add_mul (x ^ 2) (y ^ 2), h1, h2, h3, ← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  have hcross : (((k + 1) * k.choose i * (k + 2).choose (i + 1) : ℕ) : ℝ) =
      (((k + 2) * (k + 1).choose i * (k + 1).choose (i + 1) : ℕ) : ℝ) := by
    exact_mod_cast choose_cross_nat k i
  push_cast at hcross
  have hpasc : ((k + 2).choose (i + 1) : ℝ) =
      2 * (k.choose i : ℝ) + (k.choose (i + 1) : ℝ) +
        (if i = 0 then (0 : ℝ) else (k.choose (i - 1) : ℝ)) := by
    cases i with
    | zero =>
      simp only [↓reduceIte, add_zero, zero_add]
      rw [Nat.choose_succ_succ (k + 1) 0, Nat.choose_succ_succ k 0]
      simp only [Nat.choose_zero_right]
      push_cast
      ring
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Nat.choose_succ_succ (k + 1) (j + 1), Nat.choose_succ_succ k j,
        Nat.choose_succ_succ k (j + 1)]
      push_cast
      ring
  rw [hpasc] at hcross
  calc
    ((k : ℝ) + 2) * (((k + 1).choose i : ℝ) * ((k + 1).choose (i + 1) : ℝ) *
        x ^ (2 * (k - i) + 1) * y ^ (2 * i + 1))
      = (((k : ℝ) + 2) * ((k + 1).choose i : ℝ) * ((k + 1).choose (i + 1) : ℝ)) *
          (x ^ (2 * (k - i) + 1) * y ^ (2 * i + 1)) := by ring
    _ = (((k : ℝ) + 1) * (k.choose i : ℝ) *
          (2 * (k.choose i : ℝ) + (k.choose (i + 1) : ℝ) +
            if i = 0 then 0 else (k.choose (i - 1) : ℝ))) *
          (x ^ (2 * (k - i) + 1) * y ^ (2 * i + 1)) := by rw [← hcross]
    _ = _ := by ring

private theorem pascal_identity (k : ℕ) (x y : ℝ) :
    ((k : ℝ) + 1) * (∑ i ∈ range (k + 2), (((k + 1).choose i : ℝ) ^ 2) *
        x ^ (2 * (k + 1 - i)) * y ^ (2 * i)) -
      ((k : ℝ) + 2) * (∑ i ∈ range (k + 1), ((k + 1).choose i : ℝ) *
        ((k + 1).choose (i + 1) : ℝ) * x ^ (2 * (k - i) + 1) * y ^ (2 * i + 1)) =
      ((k : ℝ) + 1) * (x - y) ^ 2 *
        ((∑ j ∈ range (k + 1), ((k.choose j : ℝ) * x ^ (k - j) * y ^ j) ^ 2) -
          ∑ j ∈ range k, ((k.choose j : ℝ) * x ^ (k - j) * y ^ j) *
            ((k.choose (j + 1) : ℝ) * x ^ (k - (j + 1)) * y ^ (j + 1))) := by
  rw [pascal_even k x y, pascal_odd k x y]
  ring

private theorem quad_chain_ge (a : ℕ → ℝ) :
    ∀ k : ℕ, (a k) ^ 2 ≤ 2 * (∑ j ∈ range (k + 1), (a j) ^ 2) -
      2 * (∑ j ∈ range k, a j * a (j + 1))
  | 0 => by
      simp only [zero_add, range_one, sum_singleton, range_zero, sum_empty, mul_zero, sub_zero]
      nlinarith [sq_nonneg (a 0)]
  | k + 1 => by
      have ih := quad_chain_ge a k
      rw [sum_range_succ (fun j ↦ (a j) ^ 2) (k + 1), sum_range_succ (fun j ↦ a j * a (j + 1)) k]
      nlinarith [ih, sq_nonneg (a k - a (k + 1))]

private theorem sum_choose_sq (s : ℕ) :
    ∑ i ∈ range (s + 1), ((s.choose i : ℝ) ^ 2) = ((2 * s).choose s : ℝ) := by
  have hexp (j : Grid s) :
      ((‖ζ j + 1‖ ^ (2 * s) : ℝ) : ℂ) =
        ∑ i ∈ range (s + 1), ∑ k ∈ range (s + 1),
          ((s.choose i : ℂ) * (s.choose k : ℂ)) * (ζ j ^ i * conj (ζ j ^ k)) := by
    have hnorm : ((‖ζ j + 1‖ ^ (2 * s) : ℝ) : ℂ) = (ζ j + 1) ^ s * conj ((ζ j + 1) ^ s) := by
      rw [conj_pair, norm_pow, Nat.mul_comm 2 s, pow_mul, Complex.ofReal_pow, Complex.ofReal_pow]
    rw [hnorm, add_pow, map_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [one_pow, mul_one, map_mul, Complex.conj_natCast]
    ring
  have hsum : (∑ j : Grid s, ((‖ζ j + 1‖ ^ (2 * s) : ℝ) : ℂ)) =
      ((2 * s + 1 : ℕ) : ℂ) * ∑ i ∈ range (s + 1), ((s.choose i : ℂ) ^ 2) := by
    simp_rw [hexp]
    rw [sum_comm]
    simp_rw [sum_comm (s := univ), ← mul_sum]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ 2 * s := by
      have := mem_range.mp hi
      omega
    rw [sum_eq_single i]
    · rw [orthogonal hi' hi']
      simp only [↓reduceIte]
      ring
    · intro k hk hne
      have hk' : k ≤ 2 * s := by
        have := mem_range.mp hk
        omega
      have hne' : i ≠ k := hne.symm
      rw [orthogonal hi' hk']
      simp [hne']
    · intro hnot
      exact False.elim (hnot hi)
  have hcent := congrArg (fun x : ℝ ↦ (x : ℂ)) (central s)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] at hcent
  rw [hcent] at hsum
  have hne : ((2 * s + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * s + 1 ≠ 0 by omega)
  have heq := mul_left_cancel₀ hne hsum.symm
  exact Complex.ofReal_inj.mp (by simpa using heq)

theorem unit_moment {s : ℕ} (hs : 1 ≤ s) :
    ∑ m : Mode s, prob s m * ‖rotor s m + 1‖ ^ (2 * s) = (4 : ℝ) ^ s * gammaCos s := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hloc := local_moment (k + 1) 1 1
  simp only [mul_one, add_comm (1 : ℂ)] at hloc
  rw [hloc]
  have hpasc := pascal_identity k 1 1
  simp only [one_pow, mul_one, sub_self, zero_pow (by norm_num : 2 ≠ 0)] at hpasc
  have hsq := sum_choose_sq (k + 1)
  have hw0 : W0 (k + 1) 1 1 = ((2 * (k + 1)).choose (k + 1) : ℝ) := by
    unfold W0
    simpa [norm_one] using hsq
  have hsum1 :
      (∑ i ∈ range (k + 1), ((k + 1).choose i : ℝ) * ((k + 1).choose (i + 1) : ℝ)) =
        (((k : ℝ) + 1) / ((k : ℝ) + 2)) * ((2 * (k + 1)).choose (k + 1) : ℝ) := by
    have hden : ((k : ℝ) + 2) ≠ 0 := by positivity
    rw [mul_zero, zero_mul] at hpasc
    change ∑ i ∈ range (k + 2), _ = _ at hsq
    rw [hsq] at hpasc
    field_simp [hden]
    linarith
  have hw1 : W1 (k + 1) 1 1 =
      2 * rCos (k + 1) * ((((k : ℝ) + 1) / ((k : ℝ) + 2)) *
        ((2 * (k + 1)).choose (k + 1) : ℝ)) := by
    unfold W1
    simp only [norm_one, map_one, mul_one, Complex.one_re, one_pow]
    rw [hsum1]
  rw [hw0, hw1]
  unfold gammaCos base LCos
  have hchoose : (((2 * (k + 1)).choose (k + 1) : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have h4 : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (2 * (k + 1)) := by
    rw [pow_mul]
    norm_num
  rw [h4]
  push_cast
  field_simp [hchoose]
  ring

theorem parity_gap {s : ℕ} (hs : 1 ≤ s) (A B : ℂ) :
    ∑ m : Mode s, prob s m *
        (‖A + rotor s m * B‖ ^ (2 * s) - ‖A - rotor s m * B‖ ^ (2 * s)) ≤
      2 * muCos s * ∑ m : Mode s, prob s m * ‖A + rotor s m * B‖ ^ (2 * s) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hplus := local_moment (k + 1) A B
  have hminus : ∑ m : Mode (k + 1), prob (k + 1) m * ‖A - rotor (k + 1) m * B‖ ^ (2 * (k + 1)) =
      W0 (k + 1) A B - W1 (k + 1) A B := by
    have hm := local_moment (k + 1) A (-B)
    have h0 : W0 (k + 1) A (-B) = W0 (k + 1) A B := by
      unfold W0; simp [norm_neg]
    have h1 : W1 (k + 1) A (-B) = -W1 (k + 1) A B := by
      unfold W1
      simp only [norm_neg, map_neg, mul_neg, Complex.neg_re]
      ring
    simpa [sub_eq_add_neg, mul_neg, h0, h1] using hm
  have hlhs :
      (∑ m : Mode (k + 1), prob (k + 1) m *
        (‖A + rotor (k + 1) m * B‖ ^ (2 * (k + 1)) -
          ‖A - rotor (k + 1) m * B‖ ^ (2 * (k + 1)))) =
      2 * W1 (k + 1) A B := by
    simp_rw [mul_sub, sum_sub_distrib, hplus, hminus]
    ring
  rw [hlhs, hplus]
  have hr := rCos_pos hs
  have hpasc := pascal_identity k ‖A‖ ‖B‖
  let a (j : ℕ) : ℝ := (k.choose j : ℝ) * ‖A‖ ^ (k - j) * ‖B‖ ^ j
  have hquad : 0 ≤ (∑ j ∈ range (k + 1), a j ^ 2) - ∑ j ∈ range k, a j * a (j + 1) := by
    have hq := quad_chain_ge a k
    nlinarith [sq_nonneg (a k)]
  have hnonneg : 0 ≤ ((k : ℝ) + 1) * (‖A‖ - ‖B‖) ^ 2 *
      ((∑ j ∈ range (k + 1), a j ^ 2) - ∑ j ∈ range k, a j * a (j + 1)) := by
    have hk1 : 0 ≤ (k : ℝ) + 1 := by positivity
    exact mul_nonneg (mul_nonneg hk1 (sq_nonneg _)) hquad
  have hcs : (A * conj B).re ≤ ‖A‖ * ‖B‖ := by
    calc
      (A * conj B).re ≤ ‖A * conj B‖ := Complex.re_le_norm _
      _ = ‖A‖ * ‖B‖ := by rw [norm_mul, Complex.norm_conj]
  have hsum_nonneg :
      0 ≤ ∑ i ∈ range (k + 1), ((k + 1).choose i : ℝ) * ((k + 1).choose (i + 1) : ℝ) *
        ‖A‖ ^ (2 * (k - i)) * ‖B‖ ^ (2 * i) :=
    sum_nonneg (fun _ _ ↦ by positivity)
  have hw1_le : (((k : ℝ) + 2)) * W1 (k + 1) A B ≤
      2 * ((k : ℝ) + 1) * rCos (k + 1) * W0 (k + 1) A B := by
    have hstep1 :
        W1 (k + 1) A B ≤ 2 * rCos (k + 1) *
          ∑ i ∈ range (k + 1), ((k + 1).choose i : ℝ) * ((k + 1).choose (i + 1) : ℝ) *
            ‖A‖ ^ (2 * (k - i) + 1) * ‖B‖ ^ (2 * i + 1) := by
      unfold W1
      simp only [Nat.add_sub_cancel]
      have hfactor :
          (∑ i ∈ range (k + 1), ((k + 1).choose i : ℝ) * ((k + 1).choose (i + 1) : ℝ) *
            ‖A‖ ^ (2 * (k - i) + 1) * ‖B‖ ^ (2 * i + 1)) =
          (‖A‖ * ‖B‖) * ∑ i ∈ range (k + 1), ((k + 1).choose i : ℝ) *
            ((k + 1).choose (i + 1) : ℝ) * ‖A‖ ^ (2 * (k - i)) * ‖B‖ ^ (2 * i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [pow_succ, pow_succ]
        ring
      rw [hfactor]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcs hsum_nonneg) (by positivity : 0 ≤ 2 * rCos (k + 1))
      linarith
    have hstep2 :
        ((k : ℝ) + 2) * (∑ i ∈ range (k + 1), ((k + 1).choose i : ℝ) *
            ((k + 1).choose (i + 1) : ℝ) * ‖A‖ ^ (2 * (k - i) + 1) * ‖B‖ ^ (2 * i + 1)) ≤
          ((k : ℝ) + 1) * W0 (k + 1) A B := by
      unfold W0
      dsimp [a] at hnonneg
      linarith
    have hk2 : 0 ≤ (k : ℝ) + 2 := by positivity
    nlinarith
  unfold muCos
  have hden : 0 < ((k + 1 : ℕ) : ℝ) + 1 + 2 * ((k + 1 : ℕ) : ℝ) * rCos (k + 1) := by positivity
  rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hden]
  push_cast
  nlinarith

end TruthMines.OddCosine
