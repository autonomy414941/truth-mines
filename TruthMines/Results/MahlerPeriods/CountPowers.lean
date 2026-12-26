module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat

/-!
# Multiplicities of sums of powers

There is a bound depending only on the number of summands, uniform
in both the base and the target. For a representation of a positive
integer u by d powers of q, the largest exponent is one of at most
d integers just below or equal to ⌊log_q u⌋. Delete one occurrence
of that exponent and use induction.
-/

@[expose] public section

namespace TruthMines.MahlerPeriods.Gaps

open Finset

def exponent (q : ℕ) {J : Type} [Fintype J] (f : J → ℕ) : ℕ :=
  ∑ j, q ^ f j

def bound : ℕ → ℕ
  | 0 => 1
  | d + 1 => (d + 1) * (d + 1) * bound d

variable {q : ℕ} {J : Type} [Fintype J]

private theorem max_window (hq : 1 < q) (f : J → ℕ) (i : J)
    (hi : ∀ j, f j ≤ f i) :
    f i ∈ Ico (Nat.log q (exponent q f) + 1 - Fintype.card J)
      (Nat.log q (exponent q f) + 1) := by
  have hp : 0 < q := by omega
  have hlo : q ^ f i ≤ exponent q f :=
    single_le_sum (f := fun j => q ^ f j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have he : exponent q f < q ^ (Fintype.card J + f i) := by
    rw [pow_add]
    refine lt_of_le_of_lt ?_
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self hq) (Nat.pow_pos hp))
    simpa [exponent] using univ.sum_le_card_nsmul (fun j => q ^ f j)
      (q ^ f i) (fun j _ => Nat.pow_le_pow_right hp (hi j))
  have h₁ := Nat.le_log_of_pow_le hq hlo
  have h₂ := Nat.log_lt_of_lt_pow (ne_of_gt ((Nat.pow_pos hp).trans_le hlo)) he
  rw [mem_Ico]
  omega

theorem delete [DecidableEq J] (i : J) (f : J → ℕ) :
    exponent q (fun j : {j // j ≠ i} => f j) + q ^ f i = exponent q f := by
  classical
  unfold exponent
  rw [← sum_subtype (univ.erase i) (p := fun j => j ≠ i) (by simp)
    (fun j => q ^ f j)]
  exact sum_erase_add _ _ (mem_univ i)

theorem count (hq : 1 < q) (s : Finset (J → ℕ)) (u : ℕ)
    (hs : ∀ f ∈ s, exponent q f = u) : s.card ≤ bound (Fintype.card J) := by
  classical
  generalize he : Fintype.card J = d
  induction d generalizing J u with
  | zero =>
    have : IsEmpty J := Fintype.card_eq_zero_iff.mp he
    exact s.card_le_one_of_subsingleton
  | succ d ih =>
    have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    let w := Ico (Nat.log q u + 1 - (d + 1)) (Nat.log q u + 1)
    let t := (univ : Finset J) ×ˢ w
    let r (a : J × ℕ) := s.filter fun f => f a.1 = a.2
    have hc : s ⊆ t.biUnion r := by
      intro f hf
      obtain ⟨i, _, hi⟩ := univ.exists_max_image f univ_nonempty
      have hw := max_window hq f i fun j => hi j (mem_univ j)
      rw [hs f hf, he] at hw
      exact mem_biUnion.mpr ⟨(i, f i), mem_product.mpr ⟨mem_univ i, hw⟩,
        mem_filter.mpr ⟨hf, rfl⟩⟩
    have hr (a : J × ℕ) : (r a).card ≤ bound d := by
      let g (f : J → ℕ) := fun j : {j // j ≠ a.1} => f j
      have hg : Set.InjOn g ↑(r a) := by
        intro f hf k hk h
        funext j
        by_cases hj : j = a.1
        · rw [hj, (mem_filter.mp hf).2, (mem_filter.mp hk).2]
        · exact congrFun h ⟨j, hj⟩
      rw [← card_image_iff.mpr hg]
      apply ih _ (u - q ^ a.2)
      · intro f hf
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hf
        obtain ⟨hs', heq⟩ := mem_filter.mp hk
        have h := delete (q := q) a.1 k
        rw [heq, hs k hs'] at h
        exact (Nat.eq_sub_of_add_eq h)
      · change Fintype.card {j // ¬ j = a.1} = d
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, he, Nat.add_sub_cancel]
    have ht : t.card ≤ (d + 1) * (d + 1) := by
      simp only [t, card_product, card_univ, he, w, Nat.card_Ico]
      exact Nat.mul_le_mul_left _ (by omega)
    refine (card_le_card hc).trans (card_biUnion_le.trans ?_)
    apply (sum_le_card_nsmul _ _ _ (fun a _ => hr a)).trans
    exact Nat.mul_le_mul_right _ ht

end TruthMines.MahlerPeriods.Gaps
