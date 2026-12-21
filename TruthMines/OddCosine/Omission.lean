module

public import TruthMines.OddCosine.Lower

/-!
# Slot-omission outer-count identity and weighted suffix frequency bound for all odd orders
-/

@[expose] public section

noncomputable section

namespace TruthMines.OddCosine

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

def outer (s n : ℕ) : ℕ :=
  if n + 2 = s ∨ n = s + 1 then 1 else 0

def kernel (s n : ℕ) : ℝ :=
  if n = s then 1 else if n + 1 = s ∨ n = s + 1 then rCos s else 0

theorem kernel_nonneg {s : ℕ} (hs : 1 ≤ s) (n : ℕ) : 0 ≤ kernel s n := by
  have hr := (rCos_pos hs).le
  unfold kernel
  split_ifs <;> linarith

def parity (d : Bool) : ℝ :=
  if d then -1 else 1

private theorem bit_le_one (d x : Bool) : bit d x ≤ 1 := by
  unfold bit
  split_ifs <;> omega

private theorem sum_bits {s b : ℕ} {A : Type} (g : A → Word b) (u : Tuple s A) (k : Fin b) :
    (∑ i : Slots s, bit i.1 (g (u i) k)) + row g u false k = row g u true k + s := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue : (∑ l : Fin s, bit true (g (u (true, l)) k)) = row g u true k := by
    unfold row bit
    apply sum_congr rfl
    intro l _
    cases g (u (true, l)) k <;> rfl
  have hfalse : (∑ l : Fin s, bit false (g (u (false, l)) k)) + row g u false k = s := by
    unfold row
    rw [← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ ↦ 1) ?_).trans (by simp)
    intro l _
    unfold bit
    cases g (u (false, l)) k <;> decide
  dsimp
  omega

theorem digit_shift {s b : ℕ} {A : Type} (j : Slots s) (g : A → Word b)
    (u : Tuple s A) (k : Fin b) :
    (digit j g u k).val + bit j.1 (g (u j) k) + row g u false k = row g u true k + s := by
  have hadd : (digit j g u k).val + bit j.1 (g (u j) k) =
      ∑ i : Slots s, bit i.1 (g (u i) k) := by
    unfold digit
    exact sum_erase_add univ (fun i ↦ bit i.1 (g (u i) k)) (mem_univ j)
  rw [hadd]
  exact sum_bits g u k

theorem kernel_eq {s b : ℕ} {A : Type} (j : Slots s) (g : A → Word b)
    (u : Tuple s A) (k : Fin b) :
    K s (row g u true k) (row g u false k) =
      kernel s ((digit j g u k).val + bit j.1 (g (u j) k)) := by
  have he := digit_shift j g u k
  have h1 := row_le g u true k
  have h2 := row_le g u false k
  unfold K kernel
  split_ifs <;> first | rfl | omega

theorem prod_parity {s b : ℕ} {A : Type} (g : A → Word b) (u : Tuple s A) (k : Fin b) :
    ∏ i : Slots s, parity (g (u i) k) = (-1 : ℝ) ^ (row g u true k + row g u false k) := by
  have he (d : Bool) : parity d = (-1 : ℝ) ^ d.toNat := by
    cases d <;> norm_num [parity]
  simp_rw [he, prod_pow_eq_pow_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem outer_sum {s b : ℕ} {A : Type} (hs : 2 ≤ s) (g : A → Word b)
    (u : Tuple s A) (k : Fin b) (hv : value s g u ≠ 0) :
    2 * ∑ j : Slots s, (outer s (digit j g u k).val : ℝ) =
      ((s : ℝ) - 1) * (1 - ∏ i : Slots s, parity (g (u i) k)) := by
  have hk : K s (row g u true k) (row g u false k) ≠ 0 := by
    intro he
    exact hv (prod_eq_zero (mem_univ k) he)
  have hcases : row g u true k = row g u false k ∨
      row g u true k + 1 = row g u false k ∨ row g u false k + 1 = row g u true k := by
    unfold K at hk
    split_ifs at hk <;> tauto
  have hsbits := sum_bits g u k
  rw [← Nat.cast_sum, prod_parity]
  rcases hcases with h0 | h1 | h2
  · have hout (j : Slots s) : outer s (digit j g u k).val = 0 := by
      have hd := digit_shift j g u k
      have hb := bit_le_one j.1 (g (u j) k)
      unfold outer
      split_ifs <;> omega
    simp_rw [hout, sum_const_zero, Nat.cast_zero, mul_zero]
    have hpow : (-1 : ℝ) ^ (row g u true k + row g u false k) = 1 := by
      rw [h0, ← two_mul, pow_mul]
      norm_num
    rw [hpow]
    ring
  · have hout (j : Slots s) : outer s (digit j g u k).val = bit j.1 (g (u j) k) := by
      have hd := digit_shift j g u k
      have hb := bit_le_one j.1 (g (u j) k)
      unfold outer
      split_ifs <;> omega
    simp_rw [hout]
    have hsum : (∑ j : Slots s, bit j.1 (g (u j) k)) = s - 1 := by omega
    have hpow : (-1 : ℝ) ^ (row g u true k + row g u false k) = -1 := by
      rw [← h1, show row g u true k + (row g u true k + 1) = 2 * row g u true k + 1 by omega,
        pow_add, pow_mul]
      norm_num
    rw [hsum, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one, hpow]
    ring
  · have hout (j : Slots s) : outer s (digit j g u k).val + bit j.1 (g (u j) k) = 1 := by
      have hd := digit_shift j g u k
      have hb := bit_le_one j.1 (g (u j) k)
      unfold outer
      split_ifs <;> omega
    have hsum : (∑ j : Slots s, outer s (digit j g u k).val) = s - 1 := by
      have htot : (∑ j : Slots s, (outer s (digit j g u k).val + bit j.1 (g (u j) k))) = 2 * s := by
        simp_rw [hout]
        rw [sum_const, card_univ, card_slots, smul_eq_mul, mul_one]
      rw [sum_add_distrib] at htot
      omega
    have hpow : (-1 : ℝ) ^ (row g u true k + row g u false k) = -1 := by
      rw [← h2, show row g u false k + 1 + row g u false k = 2 * row g u false k + 1 by omega,
        pow_add, pow_mul]
      norm_num
    rw [hsum, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one, hpow]
    ring

private def setMode {s a b : ℕ} (k : Fin b) (m : Mode s) (p : Probe s a b) : Probe s a b :=
  (p.1, Function.update p.2 k m)

private def swapAt {s a b : ℕ} (k : Fin b) (pm : Probe s a b × Mode s) :
    Probe s a b × Mode s :=
  (setMode k pm.2 pm.1, pm.1.2 k)

private theorem swapAt_involutive {s a b : ℕ} (k : Fin b) :
    Involutive (swapAt (s := s) (a := a) k) := by
  rintro ⟨⟨t1, t2⟩, m⟩
  unfold swapAt setMode
  dsimp
  refine Prod.ext (Prod.ext rfl ?_) (Function.update_self k m t2)
  funext l
  by_cases h : l = k
  · subst l
    simp
  · simp [h]

private theorem probeWeight_swap {s a b : ℕ} (k : Fin b) (p : Probe s a b) (m : Mode s) :
    probeWeight s (setMode k m p) * prob s (p.2 k) = probeWeight s p * prob s m := by
  unfold probeWeight setMode
  dsimp
  rw [← mul_prod_erase univ (fun l ↦ prob s (Function.update p.2 k m l)) (mem_univ k),
    ← mul_prod_erase univ (fun l ↦ prob s (p.2 l)) (mem_univ k)]
  have herase :
      (∏ l ∈ univ.erase k, prob s (Function.update p.2 k m l)) =
        ∏ l ∈ univ.erase k, prob s (p.2 l) := by
    apply prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (mem_erase.mp hl).1]
  rw [herase, Function.update_self]
  ring

private theorem sum_setMode {s a b : ℕ} (k : Fin b) (F : Probe s a b → ℝ) :
    ∑ p : Probe s a b, probeWeight s p * F p =
      ∑ p : Probe s a b, probeWeight s p *
        ∑ m : Mode s, prob s m * F (setMode k m p) := by
  let G (pm : Probe s a b × Mode s) : ℝ := probeWeight s pm.1 * prob s pm.2 * F pm.1
  have h1 : (∑ pm : Probe s a b × Mode s, G pm) =
      ∑ p : Probe s a b, probeWeight s p * F p := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro p _
    dsimp [G]
    have hrew : (∑ m : Mode s, probeWeight s p * prob s m * F p) =
        (probeWeight s p * F p) * ∑ m : Mode s, prob s m := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      ring
    rw [hrew, prob_sum, mul_one]
  have h2 : (∑ pm : Probe s a b × Mode s, G pm) =
      ∑ pm : Probe s a b × Mode s, G (swapAt k pm) :=
    (Equiv.sum_comp (swapAt_involutive k).toPerm G).symm
  rw [← h1, h2, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  dsimp [G, swapAt]
  rw [probeWeight_swap]
  ring

private def waveErase (s : ℕ) {A : Type} {a b : ℕ}
    (f : A → Word a) (g : A → Word b) (k : Fin b) (p : Probe s a b) (x : A) : ℂ :=
  char (f x) p.1 * ∏ l ∈ univ.erase k, rotor s (p.2 l) ^ (g x l).toNat

private theorem wave_setMode (s : ℕ) {A : Type} {a b : ℕ}
    (f : A → Word a) (g : A → Word b) (k : Fin b) (m : Mode s) (p : Probe s a b) (x : A) :
    wave s f g (setMode k m p) x =
      if g x k then rotor s m * waveErase s f g k p x else waveErase s f g k p x := by
  unfold wave spinChar waveErase setMode
  dsimp
  rw [← mul_prod_erase univ (fun l ↦ rotor s (Function.update p.2 k m l) ^ (g x l).toNat)
    (mem_univ k)]
  have herase :
      (∏ l ∈ univ.erase k, rotor s (Function.update p.2 k m l) ^ (g x l).toNat) =
        ∏ l ∈ univ.erase k, rotor s (p.2 l) ^ (g x l).toNat := by
    apply prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (mem_erase.mp hl).1]
  rw [herase, Function.update_self]
  cases g x k <;> simp [mul_left_comm]

section FintypeSection

variable {A : Type} [Fintype A] {a b : ℕ}

theorem parity_gap_Q {s : ℕ} (hs : 1 ≤ s) (f : A → Word a) (g : A → Word b) (k : Fin b) :
    Q s f g - (∑ u ∈ hits s f, (∏ i : Slots s, parity (g (u i) k)) * value s g u) ≤
      2 * muCos s * Q s f g := by
  let shifted (q : Probe s a b) : ℂ := ∑ x : A, (parity (g x k) : ℂ) * wave s f g q x
  apply le_of_mul_le_mul_left _ (volume_pos s a)
  rw [mul_sub, moment_Q, marked_sum s f g (fun x ↦ parity (g x k)),
    mul_left_comm (volume s a), moment_Q]
  change (∑ p, probeWeight s p * ‖signal s f g p‖ ^ (2 * s)) -
      (∑ p, probeWeight s p * ‖shifted p‖ ^ (2 * s)) ≤ _
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [sum_setMode k (fun q ↦ ‖signal s f g q‖ ^ (2 * s) - ‖shifted q‖ ^ (2 * s)),
    sum_setMode k (fun q ↦ ‖signal s f g q‖ ^ (2 * s)), mul_sum]
  apply sum_le_sum
  intro p _
  rw [← mul_left_comm (probeWeight s p)]
  apply mul_le_mul_of_nonneg_left _ (probeWeight_nonneg hs p)
  let A0 : ℂ := ∑ x : A, if g x k then 0 else waveErase s f g k p x
  let B0 : ℂ := ∑ x : A, if g x k then waveErase s f g k p x else 0
  have hsig (m : Mode s) : signal s f g (setMode k m p) = A0 + rotor s m * B0 := by
    dsimp [signal, A0, B0]
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [wave_setMode]
    cases g x k <;> simp
  have hshf (m : Mode s) : shifted (setMode k m p) = A0 - rotor s m * B0 := by
    dsimp [shifted, A0, B0]
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [wave_setMode]
    cases g x k <;> simp [parity]
  simp_rw [hsig, hshf]
  exact parity_gap hs A0 B0

def betaCos (s : ℕ) : ℝ :=
  ((s : ℝ) - 1) * rCos s / ((s : ℝ) + 1 + 2 * (s : ℝ) * rCos s)

theorem betaCos_pos {s : ℕ} (hs : 2 ≤ s) : 0 < betaCos s := by
  have hr := rCos_pos (by omega : 1 ≤ s)
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : 0 < (s : ℝ) - 1 := by linarith
  unfold betaCos
  positivity

theorem outer_bound {s : ℕ} (hs : 2 ≤ s) (f : A → Word a) (g : A → Word b) (k : Fin b) :
    ∑ j : Slots s, ∑ u ∈ hits s f, (outer s (digit j g u k).val : ℝ) * value s g u ≤
      ((2 * s : ℕ) : ℝ) * (betaCos s * Q s f g) := by
  let T (u : Tuple s A) : ℝ := ∏ i : Slots s, parity (g (u i) k)
  have he (u : Tuple s A) :
      2 * ∑ j : Slots s, (outer s (digit j g u k).val : ℝ) * value s g u =
        ((s : ℝ) - 1) * (value s g u - T u * value s g u) := by
    by_cases hv : value s g u = 0
    · simp [hv]
    · rw [← sum_mul, ← mul_assoc, outer_sum hs g u k hv]
      dsimp [T]
      ring
  have hsum :
      2 * (∑ j : Slots s, ∑ u ∈ hits s f, (outer s (digit j g u k).val : ℝ) * value s g u) =
        ((s : ℝ) - 1) *
          (Q s f g - ∑ u ∈ hits s f, (∏ i : Slots s, parity (g (u i) k)) * value s g u) := by
    rw [sum_comm, mul_sum]
    simp_rw [he]
    rw [← mul_sum, sum_sub_distrib]
    rfl
  have hgap := parity_gap_Q (by omega : 1 ≤ s) f g k
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hmul := mul_le_mul_of_nonneg_left hgap (by linarith : 0 ≤ (s : ℝ) - 1)
  rw [← hsum] at hmul
  have hbeta : ((s : ℝ) - 1) * (2 * muCos s * Q s f g) =
      2 * (((2 * s : ℕ) : ℝ) * (betaCos s * Q s f g)) := by
    have hr := rCos_pos (by omega : 1 ≤ s)
    have hden : ((s : ℝ) + 1 + 2 * (s : ℝ) * rCos s) ≠ 0 := by positivity
    unfold muCos betaCos
    push_cast
    field_simp [hden]
  linarith

def countOuter (s : ℕ) {b : ℕ} (z : Fin b → Count s) : ℝ :=
  ∑ k : Fin b, (outer s (z k).val : ℝ)

theorem omission {s : ℕ} (hs : 2 ≤ s) (f : A → Word a) (g : A → Word b) :
    ∃ j : Slots s, ∑ u ∈ hits s f, countOuter s (digit j g u) * value s g u ≤
      (b : ℝ) * betaCos s * Q s f g := by
  have : Nonempty (Slots s) := ⟨(true, ⟨0, by omega⟩)⟩
  by_contra! h
  have hi := sum_lt_sum_of_nonempty (univ_nonempty (α := Slots s)) (fun j _ ↦ h j)
  have he (j : Slots s) :
      ∑ u ∈ hits s f, countOuter s (digit j g u) * value s g u =
        ∑ k : Fin b, ∑ u ∈ hits s f, (outer s (digit j g u k).val : ℝ) * value s g u := by
    simp only [countOuter, sum_mul]
    rw [sum_comm]
  simp_rw [he] at hi
  rw [sum_comm, sum_const, card_univ, card_slots, nsmul_eq_mul] at hi
  have hh := sum_le_sum (s := (univ : Finset (Fin b))) (fun k _ ↦ outer_bound hs f g k)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  linarith

end FintypeSection

end TruthMines.OddCosine
