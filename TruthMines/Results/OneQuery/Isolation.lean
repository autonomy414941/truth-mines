-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Sample

/-!
# Isolating a member of a large subset

The range size is chosen only in the analysis. The uniform procedure
tries every output length.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical Finset

namespace Sampling

variable {α β : Type} [Fintype β]

def alone (S : Finset α) (p : α → β → Prop) (x : α) (r : β) :=
  p x r ∧ ∀ y ∈ S, p y r → y = x

private theorem isolate_one (S : Finset α) (p : α → β → Prop) (d : ℕ)
    (pos : 0 < d) (big : 2*S.card ≤ d)
    (single : ∀ x, d * Count (p x) = Fintype.card β)
    (pair : ∀ x y, x ≠ y → d^2 * Count (fun r => p x r ∧ p y r) = Fintype.card β)
    (x : α) : Fintype.card β ≤ 2*d * Count (alone S p x) := by
  let U := S.erase x
  let bad := fun r => ∃ y ∈ U, p x r ∧ p y r
  let N := Fintype.card β
  have col : d^2 * Count bad ≤ S.card * N := by
    calc
      _ ≤ d^2 * ∑ y ∈ U, Count (fun r => p x r ∧ p y r) :=
        Nat.mul_le_mul_left _ (Count.union U (fun y r => p x r ∧ p y r))
      _ = ∑ y ∈ U, d^2 * Count (fun r => p x r ∧ p y r) := mul_sum _ _ _
      _ = ∑ _ ∈ U, N := sum_congr rfl fun y hy => pair x y (mem_erase.mp hy).1.symm
      _ = U.card * N := by simp
      _ ≤ S.card * N := Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
  have u : Count (p x) ≤ Count (alone S p x) + Count bad := by
    refine le_trans (Count.mono ?_) (Count.or_le (alone S p x) bad)
    intro r hr
    by_cases h : ∀ y ∈ S, p y r → y = x
    · exact .inl ⟨hr,h⟩
    · push Not at h
      obtain ⟨y,hy,g,k⟩ := h
      exact .inr ⟨y,mem_erase.mpr ⟨k,hy⟩,hr,g⟩
  have a := Nat.mul_le_mul_left (d^2) u
  have b : d^2 * Count (p x) = d*N := by rw [sq,mul_assoc,single]
  rw [b,mul_add] at a
  have w := Nat.mul_le_mul_right N big
  rw [mul_assoc] at w
  apply Nat.le_of_mul_le_mul_left _ pos
  change d*N ≤ _
  rw [← mul_assoc d (2*d),show d*(2*d) = 2*d^2 by ring,mul_assoc]
  omega

theorem isolate_many (S T : Finset α) (sub : T ⊆ S)
    (pos : 0 < S.card) (large : S.card ≤ 2*T.card)
    (p : α → β → Prop) (d : ℕ) (big : 2*S.card ≤ d) (small : d ≤ 4*S.card)
    (single : ∀ x, d * Count (p x) = Fintype.card β)
    (pair : ∀ x y, x ≠ y → d^2 * Count (fun r => p x r ∧ p y r) = Fintype.card β) :
    Fintype.card β ≤ 16 * Count (fun r => ∃ x ∈ T, alone S p x r) := by
  have eq := Count.disjoint T (alone S p) (by
    intro i hi j hj h r a b
    exact h (b.2 i (sub hi) a.1))
  have good := isolate_one S p d (by omega) big single pair
  apply Nat.le_of_mul_le_mul_left _ (show 0 < T.card by omega)
  rw [eq]
  calc
    _ = ∑ _ ∈ T, Fintype.card β := by simp
    _ ≤ ∑ x ∈ T, 2*d * Count (alone S p x) := sum_le_sum (fun x _ => good x)
    _ = 2*d * ∑ x ∈ T, Count (alone S p x) := (mul_sum _ _ _).symm
    _ ≤ T.card * 16 * ∑ x ∈ T, Count (alone S p x) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = _ := mul_assoc _ _ _

abbrev Matrix (m : ℕ) := Fin (m+2) → Coins m

def isolated {m} (code : α → Word m) (S T : Finset α) (r : Matrix m) :=
  ∃ i : Fin (m+2), ∃ x ∈ T, alone S (fun y => pass (code y) i) x r

theorem isolate {m} (hm : 0 < m) (code : α → Word m) (inj : Function.Injective code)
    {S T : Finset α} (sub : T ⊆ S) (pos : 0 < S.card) (bound : S.card ≤ 2^m)
    (large : S.card ≤ 2*T.card) :
    Fintype.card (Matrix m) ≤ 16 * Count (isolated code S T) := by
  have h : Nat.log 2 S.card ≤ m := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) bound
  let i : Fin (m+2) := ⟨Nat.log 2 S.card + 1,by omega⟩
  let d := 2^(i.val+1)
  have eq : d = 2^Nat.log 2 S.card * 2 * 2 := by simp only [d,i,pow_succ]
  have l : 2*S.card ≤ d := by
    have g := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S.card
    rw [pow_succ] at g
    omega
  have r : d ≤ 4*S.card := by
    have g := Nat.pow_log_le_self 2 pos.ne'
    omega
  have u := isolate_many S T sub pos large (fun y => pass (code y) i) d l r
    (fun x => pass_single hm i (code x)) (fun _ _ ne => pass_pair i (inj.ne ne))
  exact u.trans (Nat.mul_le_mul_left _ (Count.mono (fun _ g => ⟨i,g⟩)))

end Sampling

end
end TruthMines.Results.OneQuery
