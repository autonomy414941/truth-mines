module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

/-!
# Ordered sum representations in arithmetic blocks

For a fixed sum each coordinate determines the other. When the first block
has step two, even a one-unit change to an endpoint can affect the count.
We keep both endpoint inequalities without rounding them.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.GeneralizedSidon
open Finset

/-- Ordered representations of `s` by one member of each set. -/
def reps (A B : Finset ℕ) (s : ℕ) : ℕ :=
  ((A ×ˢ B).filter fun z => z.1 + z.2 = s).card

theorem reps_comm (A B : Finset ℕ) (s : ℕ) : reps A B s = reps B A s := by
  apply card_bij (fun z _ => z.swap)
  · simp [and_comm, add_comm]
  · intro a _ b _ heq
    simpa using congrArg Prod.swap heq
  · intro b hb
    exact ⟨b.swap, by simpa [add_comm, and_comm, and_left_comm] using hb, rfl⟩

theorem reps_le (A B : Finset ℕ) (s : ℕ) : reps A B s ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    have hab : a + b = s := (mem_filter.mp hp).2
    have hcd : c + d = s := (mem_filter.mp hq).2
    change a = c at he
    exact Prod.ext he (show b = d by omega)

theorem reps_union (A B C : Finset ℕ) (s : ℕ) :
    reps (A ∪ B) C s ≤ reps A C s + reps B C s := by
  unfold reps
  rw [union_product, filter_union]
  apply card_union_le

/-- The arithmetic progression with start `x`, step `d` and length `m`. -/
def block (x d m : ℕ) : Finset ℕ := (range m).image fun i => x + d * i

theorem card_block (x d m : ℕ) (hd : 0 < d) : (block x d m).card = m := by
  unfold block
  rw [card_image_iff.mpr, card_range]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)

theorem block_bounds {a x d m : ℕ} (ha : a ∈ block x d m) :
    x ≤ a ∧ a + d ≤ x + d * m := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  have := Nat.mul_le_mul_left d (mem_range.mp hi)
  rw [Nat.mul_succ] at this
  omega

/-- For a nonempty fibre of size `r`, the first coordinates span at least
`d * (r - 1)` units. Measure the available space from either end. -/
theorem reps_bounds (x d m y e n s : ℕ) (hd : 0 < d) :
    let r := reps (block x d m) (block y e n) s
    r ≤ m ∧ (0 < r →
      x + y + d * r ≤ s + d ∧ s + d * r + e ≤ x + d * m + y + e * n) := by
  let R := reps (block x d m) (block y e n) s
  have hm : R ≤ m := (reps_le _ _ _).trans_eq (card_block x d m hd)
  refine ⟨hm, fun hr => ?_⟩
  have pivot (f : ℕ → ℕ)
      (hf : ∀ i, i < m → f (f i) = i) :
      ∃ i, i < m ∧ s - (x + d * i) ∈ block y e n ∧ x + d * i ≤ s ∧ R ≤ f i + 1 := by
    by_contra! h
    have bad : R ≤ (range (R - 1)).card := by
      apply card_le_card_of_surjOn (fun i => (x + d * f i, s - (x + d * f i)))
      rintro ⟨a,b⟩ hab
      obtain ⟨⟨ha,hb⟩,hs⟩ : (a ∈ block x d m ∧ b ∈ block y e n) ∧ a + b = s := by
        simpa [mem_filter, mem_product] using hab
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have hi' := mem_range.mp hi
      have small := h i hi' (by rwa [show s - (x + d * i) = b by omega]) (by omega)
      refine ⟨f i, mem_range.mpr (by omega), ?_⟩
      have eq := hf i hi'
      simp [eq, show s - (x + d * i) = b by omega]
    rw [card_range] at bad
    change 0 < R at hr
    omega
  constructor
  · obtain ⟨i, _, hb, hsi, hi⟩ := pivot id (by simp)
    have h := (block_bounds hb).1
    have mul := Nat.mul_le_mul_left d hi
    change d * R ≤ d * (i + 1) at mul
    rw [Nat.mul_succ] at mul
    change x + y + d * R ≤ s + d
    omega
  · obtain ⟨i, him, hb, hsi, hi⟩ := pivot (fun i => m - 1 - i) (by intros; omega)
    have h := (block_bounds hb).2
    have mul := Nat.mul_le_mul_left d (show R + i ≤ m by omega)
    rw [Nat.mul_add] at mul
    change s + d * R + e ≤ x + d * m + y + e * n
    omega

end TruthMines.GeneralizedSidon
