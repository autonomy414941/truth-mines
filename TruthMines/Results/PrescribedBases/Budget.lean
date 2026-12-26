module

public import TruthMines.Results.PrescribedBases.Exceptions
public import TruthMines.Results.PrescribedBases.Distinct

/-! # Charging both repairs to one extra unit in the label count -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

def allowance (k g : ℕ) := (shifts (k+1) + 2) ^ (k+1) * expense k * g

variable {k g q n L J a v X u z m : ℕ}

private lemma extra_small (hL : J * (2*a+1) ≤ L+1) (hx : L+1 ≤ X)
    (hu : (u+z) * (L+1) ≤ 2*a*X) : J * (u+z+1) ≤ X := by
  apply le_of_mul_le_mul_right _ (show 0 < L+1 from Nat.succ_pos L)
  calc
    _ = J * ((u+z)*(L+1) + (L+1)) := by ring
    _ ≤ J * (2*a*X + X) := Nat.mul_le_mul_left _ (Nat.add_le_add hu hx)
    _ = J * (2*a+1) * X := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ hL).trans_eq (Nat.mul_comm _ _)

private lemma total_bound (hA : a ≤ m * X) (hH : u ≤ v * X)
    (hZ : J * (z+1) ≤ X) :
    a + u + J * (z + u + 1) ≤ (m + (J+2) * max 1 v) * X := by
  let w := max 1 v
  have hh : u ≤ w * X := hH.trans (Nat.mul_le_mul_right _ (le_max_right ..))
  have hz : J * (z+1) ≤ w * X := hZ.trans (Nat.le_mul_of_pos_left _ (le_max_left 1 v))
  calc
    _ = a + u + J*u + J*(z+1) := by ring
    _ ≤ m*X + w*X + J*(w*X) + w*X :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hh) (Nat.mul_le_mul_left _ hh)) hz
    _ = _ := by unfold w; ring

private lemma allowed_cost (hg : 0 < g) (hm : 0 < m)
    (hv : v ^ (k+1) ≤ expense k * (m*g)) (hq : allowance k g * m ≤ q) :
    ((shifts (k+1)+2) * max 1 v) ^ (k+1) ≤ q := by
  have hh : (max 1 v) ^ (k+1) ≤ expense k * (m*g) := by
    rcases le_total 1 v with h | h
    · rwa [max_eq_right h]
    · rw [max_eq_left h, one_pow]
      exact Nat.mul_pos (expense_pos _) (Nat.mul_pos hm hg)
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ hh).trans
  unfold allowance at hq
  exact le_trans (le_of_eq (by ring)) hq

theorem finish [NeZero n] {A H U Z : Finset (ZMod n)} {t r : ℕ} (ht : 0 < t)
    (hn : 2 * shifts (k+1) ≤ n) (hg : 0 < g) (hr : 0 < r)
    (hv : v ^ (k+1) ≤ expense k * (r*g)) (hq : allowance k g * r ≤ q)
    (hL : shifts (k+1) * (2*m+1) ≤ L+1) (hx : L+1 ≤ X)
    (hu : m ^ (k+1) ≤ t ^ (k+1) * q) (hA : A.card ≤ m * X)
    (hH : H.card ≤ v * X) (hZ : (U.card + Z.card) * (L+1) ≤ 2*m*X)
    (hs : Split A U Z) (hb : IsBasis (k+1) (A ∪ H)) :
    ∃ B : Finset (ZMod n), Restricted (k+1) B ∧
      B.card ^ (k+1) ≤ (t+1) ^ (k+1) * q * X ^ (k+1) := by
  obtain ⟨B,hsub,hcard,hrep⟩ := enrich (split_union (H := H) hs) hn
  refine ⟨B, make_distinct hsub hrep hb, ?_⟩
  have hsum : (U ∪ H).card + (insert 0 Z).card ≤ U.card + Z.card + H.card + 1 := by
    have := card_union_le U H
    have := card_insert_le 0 Z
    omega
  have hsize := hcard.trans (Nat.add_le_add (card_union_le _ _)
    (Nat.mul_le_mul_left (shifts (k+1)) hsum))
  have hfinal := total_bound hA hH (extra_small hL hx hZ)
  apply (Nat.pow_le_pow_left (hsize.trans hfinal) (k+1)).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (add_budget ht hu (allowed_cost hg hr hv hq))

end TruthMines.Results.PrescribedBases
