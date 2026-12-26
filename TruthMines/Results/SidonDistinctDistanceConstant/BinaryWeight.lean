module

public import Mathlib.Data.Nat.BitIndices
public import TruthMines.Results.SidonDistinctDistanceConstant.SidonDefs

/-!
# Certifying distinct powers of two by binary weight

A sum of `n` powers of two has at most `n` set bits. A repeated exponent would
let us combine two summands and improve this to `n - 1`. We certify a lower bound
on the weight by counting bits in residue classes with a geometric mask and
modular arithmetic. No bound on the size of the input or its weight is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SidonDistinctDistanceConstant.BinaryWeight

private theorem add_one (x : ℕ) :
    (x + 1).bitIndices.length ≤ x.bitIndices.length + 1 := by
  induction x using Nat.binaryRec with
  | zero => simp
  | bit b x ih =>
    cases b
    · simp
    · rw [Nat.bit_true, show 2 * x + 1 + 1 = 2 * (x + 1) by omega]
      simp only [Nat.bitIndices_two_mul, Nat.bitIndices_two_mul_add_one,
        List.length_map, List.length_cons]
      omega

private theorem add_power (x i : ℕ) :
    (2 ^ i + x).bitIndices.length ≤ x.bitIndices.length + 1 := by
  induction i generalizing x with
  | zero => simpa [add_comm 1] using add_one x
  | succ i ih =>
    obtain ⟨y, rfl | rfl⟩ := Nat.even_or_odd' x
    · rw [pow_succ', ← mul_add]
      simpa using ih y
    · rw [pow_succ', ← add_assoc, ← mul_add]
      simp only [Nat.bitIndices_two_mul_add_one, List.length_map, List.length_cons]
      exact Nat.succ_le_succ (ih y)

private theorem weight_le {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ a ∈ s, 2 ^ f a : ℕ).bitIndices.length ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    exact (add_power _ _).trans (Nat.succ_le_succ ih)

/-- Any collision among the exponents would force at least one binary carry. -/
theorem injOn_of_weight {α : Type*} {s : Finset α} {f : α → ℕ}
    (h : s.card ≤ (∑ a ∈ s, 2 ^ f a : ℕ).bitIndices.length) :
    Set.InjOn f s := by
  classical
  intro a ha b hb he
  by_contra hab
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  let t := (s.erase a).erase b
  have hc : s.card = t.card + 1 + 1 := by
    unfold t
    rw [Finset.card_erase_add_one hb', Finset.card_erase_add_one ha]
  have hs : (∑ x ∈ s, 2 ^ f x : ℕ) = 2 ^ (f b + 1) + ∑ x ∈ t, 2 ^ f x := by
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb', ← add_assoc,
      he, pow_succ', two_mul]
  rw [hs, hc] at h
  exact (Nat.not_succ_le_self _) (h.trans ((add_power _ _).trans (Nat.succ_le_succ (weight_le t f))))

/-- Bits at the positions `0, k, 2*k, ..., (blocks - 1)*k`. -/
def mask (k blocks : ℕ) : ℕ :=
  (Nat.shiftLeft 1 (k * blocks) - 1) / (Nat.shiftLeft 1 k - 1)

private theorem mask_mul {k : ℕ} (hk : 0 < k) (blocks : ℕ) :
    (2 ^ k - 1) * mask k blocks + 1 = 2 ^ (k * blocks) := by
  have h : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  have he : ∃ t : ℕ, 2 ^ (k * blocks) = (2 ^ k - 1) * t + 1 := by
    induction blocks with
    | zero => exact ⟨0, by simp⟩
    | succ b ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨2 ^ k * t + 1, ?_⟩
      rw [Nat.mul_succ, pow_add, ht, add_mul, one_mul, mul_add, mul_one,
        ← mul_assoc, mul_right_comm (2 ^ k - 1) (2 ^ k) t]
      omega
  obtain ⟨t, ht⟩ := he
  simp only [mask, Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul, ht, Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (show 0 < 2 ^ k - 1 by omega)]

private theorem mask_step {k : ℕ} (hk : 0 < k) (b : ℕ) :
    mask k (b + 1) = 2 ^ k * mask k b + 1 := by
  have h : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ k - 1 by omega)
  apply Nat.add_right_cancel (m := 1)
  rw [mask_mul hk, Nat.mul_succ, pow_add, ← mask_mul hk b, add_mul, one_mul, mul_add,
    mul_one, ← mul_assoc, mul_right_comm (2 ^ k - 1) (2 ^ k) (mask k b)]
  omega

private theorem mask_dvd {k : ℕ} (hk : 0 < k) {b j : ℕ}
    (h : (mask k b).testBit j = true) : k ∣ j := by
  induction b generalizing j with
  | zero => simp [mask] at h
  | succ b ih =>
    rw [mask_step hk, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega))] at h
    split at h
    · have : j = 0 := by simpa using (Nat.mem_bitIndices.mpr h)
      simp [this]
    · have := ih h
      rw [← Nat.sub_add_cancel (show k ≤ j by omega)]
      exact dvd_add this dvd_rfl

private theorem masked_mod_le {k z : ℕ}
    (hz : ∀ j ∈ z.bitIndices, k ∣ j) :
    z % (2 ^ k - 1) ≤ z.bitIndices.length := by
  have aux (l : List ℕ) (hl : ∀ j ∈ l, k ∣ j) :
      (l.map (fun j => 2 ^ j)).sum ≡ l.length [MOD 2 ^ k - 1] := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      obtain ⟨u, rfl⟩ := hl j List.mem_cons_self
      have hp := (Nat.modEq_sub (show 1 ≤ 2 ^ k from Nat.two_pow_pos k)).pow u
      rw [one_pow, ← pow_mul] at hp
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_comm l.length]
      exact hp.add (ih fun a ha => hl a (List.mem_cons_of_mem _ ha))
  have h := aux _ hz
  rw [Nat.sum_map_two_pow_bitIndices] at h
  exact le_trans (le_of_eq h) (Nat.mod_le _ _)

/-- Count a residue class by shifting it to multiples of `k` and reducing
modulo `2^k - 1`. Every surviving power of two contributes one modulo this number. -/
def countClass (x m p i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight x i) m % p

private theorem countClass_le {k i : ℕ} (hi : i < k) (x b : ℕ) :
    countClass x (mask k b) (2 ^ k - 1) i ≤
      (x.bitIndices.toFinset.filter fun j => j % k = i).card := by
  let z := (x >>> i) &&& mask k b
  have hk : 0 < k := by omega
  have bits (j : ℕ) (hj : j ∈ z.bitIndices) :
      i + j ∈ x.bitIndices ∧ k ∣ j := by
    simp only [z, Nat.mem_bitIndices, Nat.testBit_and, Nat.testBit_shiftRight,
      Bool.and_eq_true] at hj
    exact ⟨Nat.mem_bitIndices.mpr hj.1, mask_dvd hk hj.2⟩
  refine (masked_mod_le (z := z) (k := k) (fun j hj => (bits j hj).2)).trans ?_
  rw [← List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := z))]
  refine Finset.card_le_card_of_injOn (fun j => i + j) ?_ ?_
  · intro j hj
    obtain ⟨h, hd⟩ := bits j (List.mem_toFinset.mp hj)
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h, ?_⟩
    obtain ⟨u, rfl⟩ := hd
    exact (Nat.add_mul_mod_self_left i k u).trans (Nat.mod_eq_of_lt hi)
  · exact fun _ _ _ _ he => Nat.add_left_cancel he

/-- The mask and modulus are shared between the passes. -/
def count (x m p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => count x m p i + countClass x m p i

/-- A lower bound even when the mask is too short or a residue count wraps around. -/
def lower (x k blocks : ℕ) : ℕ :=
  count x (mask k blocks) (Nat.shiftLeft 1 k - 1) k

theorem lower_le (x k blocks : ℕ) (hk : 0 < k) :
    lower x k blocks ≤ x.bitIndices.length := by
  have he (m p n : ℕ) :
      count x m p n = ∑ i ∈ Finset.range n, countClass x m p i := by
    induction n with
    | zero => simp [count]
    | succ n ih => rw [count, ih, Finset.sum_range_succ]
  have hmap : Set.MapsTo (· % k) (x.bitIndices.toFinset : Set ℕ) (Finset.range k) :=
    fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hk)
  rw [lower, he, Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul,
    ← List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := x)),
    Finset.card_eq_sum_card_fiberwise hmap]
  exact Finset.sum_le_sum fun _ hi => countClass_le (Finset.mem_range.mp hi) x blocks

end TruthMines.Results.SidonDistinctDistanceConstant.BinaryWeight
