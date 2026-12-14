module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases

/-!
# Exceptional orbits in a two-fixed-point action

Suppose each nonidentity element of a finite group fixes precisely two
points on a finite set and there is no orbit of size one or two.
Counting incident pairs gives three exceptional orbits and forces the
group order to be 12, 24 or 60.
-/

@[expose] public noncomputable section

open Finset MulAction
open scoped Classical

namespace TruthMines.ZetaMultiplicity

private lemma options {m a : ℕ} (h : a ∣ m) (hl : a < m) :
    2*a = m ∨ 3*a = m ∨ 4*a = m ∨ 5*a = m ∨ 6*a ≤ m := by
  obtain ⟨k, rfl⟩ := h
  by_cases hk : k < 6
  · interval_cases k <;> omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)))))

private theorem three_sizes {m a b c : ℕ} (ha : 3 ≤ a ∧ a ∣ m ∧ a < m)
    (hb : 3 ≤ b ∧ b ∣ m ∧ b < m) (hc : 3 ≤ c ∧ c ∣ m ∧ c < m)
    (he : a + b + c = m + 2) : m = 12 ∨ m = 24 ∨ m = 60 := by
  have ha' := options ha.2.1 ha.2.2
  have hb' := options hb.2.1 hb.2.2
  have hc' := options hc.2.1 hc.2.2
  omega

private theorem exceptional {ι : Type*} (S : Finset ι) (s : ι → ℕ) {m : ℕ} (hm : 3 ≤ m)
    (hs : ∀ i ∈ S, 3 ≤ s i ∧ s i ∣ m ∧ s i < m)
    (ht : ∑ i ∈ S, (m - s i) = (m-1)*2) :
    m = 12 ∨ m = 24 ∨ m = 60 := by
  have h₁ : S.card ≤ 3 := by
    have hh : ∑ _i ∈ S, m ≤ ∑ i ∈ S, 2 * (m - s i) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨_, h, hl⟩ := hs i hi
      have := options h hl
      omega
    rw [sum_const, smul_eq_mul, ← mul_sum, ht] at hh
    by_contra! h
    have := Nat.mul_le_mul_right m (show 4 ≤ S.card by omega)
    omega
  have h₂ : 3 ≤ S.card := by
    have hh := sum_le_card_nsmul S (fun i => m - s i) (m-3) (fun i hi =>
      Nat.sub_le_sub_left (hs i hi).1 m)
    rw [ht, smul_eq_mul] at hh
    by_contra! h
    have := Nat.mul_le_mul_right (m-3) (show S.card ≤ 2 by omega)
    omega
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp (h₁.antisymm h₂)
  have ha := hs a (by simp)
  have hb := hs b (by simp)
  have hc := hs c (by simp)
  simp [hab, hac, hbc] at ht
  exact three_sizes ha hb hc (by omega)

theorem two_fixed_orders (G X : Type*) [Group G] [Finite G] [Finite X] [MulAction G X]
    (hm : 3 ≤ Nat.card G) (hf : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (ho : ∀ x : X, 3 ≤ Nat.card (orbit G x)) :
    Nat.card G = 12 ∨ Nat.card G = 24 ∨ Nat.card G = 60 := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype X := Fintype.ofFinite X
  let Ω := orbitRel.Quotient G X
  let m := Fintype.card G
  let s : Ω → ℕ := fun w => Fintype.card (orbit G w.out)
  have hm' : 3 ≤ m := by rwa [Nat.card_eq_fintype_card] at hm
  have hc : ∀ w : Ω, 3 ≤ s w ∧ s w ∣ m := by
    intro w
    refine ⟨?_, Fintype.card (stabilizer G w.out), ?_⟩
    · simpa only [s, Nat.card_eq_fintype_card] using ho w.out
    · exact (card_orbit_mul_card_stabilizer_eq_card_group G w.out).symm
  have hh : ∑ w : Ω, s w = Fintype.card X := by
    rw [Fintype.card_congr (selfEquivSigmaOrbits G X), Fintype.card_sigma]
  have hb : Fintype.card X + (m-1)*2 = Fintype.card Ω * m := by
    have he := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
    rw [← add_sum_erase _ _ (mem_univ (1 : G))] at he
    have ht : fixedBy X (1 : G) = Set.univ := by ext; simp [mem_fixedBy]
    have hs : ∑ g ∈ univ.erase (1 : G), Fintype.card (fixedBy X g) = (m-1)*2 := by
      rw [sum_congr rfl (g := fun _ => 2) (fun g hg => by
        simpa only [Nat.card_eq_fintype_card] using hf g (mem_erase.mp hg).1),
        sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ]
    rw [hs] at he
    have ht' : Fintype.card (fixedBy X (1 : G)) = Fintype.card X := by
      rw [← Nat.card_eq_fintype_card, ht, Nat.card_univ, Nat.card_eq_fintype_card]
    rwa [ht'] at he
  rw [Nat.card_eq_fintype_card]
  apply exceptional (univ.filter (fun w : Ω => s w < m)) s hm'
  · intro w hw
    exact ⟨(hc w).1, (hc w).2, (mem_filter.mp hw).2⟩
  rw [sum_filter]
  have he : ∑ w : Ω, (if s w < m then m - s w else 0) = ∑ w : Ω, (m - s w) := by
    refine sum_congr rfl fun w _ => ?_
    split <;> omega
  rw [he]
  have hd : (∑ w : Ω, (m - s w)) + (∑ w : Ω, s w) = Fintype.card Ω * m := by
    rw [← sum_add_distrib, sum_congr rfl (g := fun _ => m) (fun w _ =>
      Nat.sub_add_cancel (Nat.le_of_dvd (by omega) (hc w).2)), sum_const, card_univ, smul_eq_mul]
  rw [hh] at hd
  omega

end TruthMines.ZetaMultiplicity
