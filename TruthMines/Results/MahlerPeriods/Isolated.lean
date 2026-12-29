module

public import TruthMines.Results.MahlerPeriods.CountPowers
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Isolating a sum of powers

If the target powers are far apart, every other sum of at most as
many powers lies far from the target. For each marked exponent a we
read the residue modulo q^(a+1). This forces a summand close to a.
The windows are disjoint, so they account for every summand.
-/

@[expose] public section

namespace TruthMines.MahlerPeriods.Gaps

open Finset

variable {q N D : ℕ} {J K : Type} [Fintype J] [Fintype K]

structure Spaced (N D : ℕ) (n : J → ℕ) : Prop where
  large : ∀ j, N + D ≤ n j
  apart : ∀ i j, i ≠ j → n i + D < n j ∨ n j + D < n i

private theorem residue (hq : 1 < q) (hc : Fintype.card K < D)
    {a : ℕ} (ha : N + D ≤ a) (f : K → ℕ)
    (hf : ∀ k, f k ≤ a → f k + D < a)
    {u : ℕ} (hu : u < q ^ N) :
    ∃ r < q ^ a, exponent q f + u ≡ r [MOD q ^ (a + 1)] := by
  let g (k : K) := if f k ≤ a then q ^ f k else 0
  have hp : 0 < q := by omega
  refine ⟨(∑ k, g k) + u, ?_, ?_⟩
  · have hg : (∑ k, g k) ≤ Fintype.card K * q ^ (a - D) := by
      rw [← card_univ, ← smul_eq_mul]
      apply sum_le_card_nsmul
      intro k _
      dsimp [g]
      split
      · next h =>
          have := hf k h
          exact Nat.pow_le_pow_right hp (by omega)
      · exact Nat.zero_le _
    have hD : D ≤ q ^ D := (Nat.lt_pow_self hq).le
    calc
      _ < Fintype.card K * q ^ (a - D) + q ^ (a - D) :=
        Nat.add_lt_add_of_le_of_lt hg (hu.trans_le (Nat.pow_le_pow_right hp (by omega)))
      _ = (Fintype.card K + 1) * q ^ (a - D) := (Nat.succ_mul _ _).symm
      _ ≤ q ^ D * q ^ (a - D) := Nat.mul_le_mul_right _ (by omega)
      _ = q ^ a := by rw [← pow_add, Nat.add_sub_of_le (by omega : D ≤ a)]
  · apply Nat.ModEq.add_right
    apply Nat.ModEq.sum
    intro k _
    dsimp [g]
    split
    · exact Nat.ModEq.rfl
    · exact (Nat.pow_dvd_pow q (by omega : a + 1 ≤ f k)).modEq_zero_nat

private theorem window (hq : 1 < q) (hc : Fintype.card J < D)
    (hk : Fintype.card K ≤ Fintype.card J)
    {n : J → ℕ} (hn : Spaced N D n) (f : K → ℕ)
    {u v : ℕ} (hu : u < q ^ N) (hv : v < q ^ N)
    (he : exponent q f + u = exponent q n + v) (j : J) :
    ∃ k, f k ≤ n j ∧ n j ≤ f k + D := by
  classical
  by_contra! h
  obtain ⟨r, hr, hm⟩ := residue hq (hk.trans_lt hc) (hn.large j) f h hu
  obtain ⟨s, hs, hl⟩ := residue hq ((Fintype.card_subtype_le (fun i => i ≠ j)).trans_lt hc)
    (hn.large j) (fun i => n i.val) (by
      intro i hi
      have := hn.apart i j i.property
      dsimp at hi ⊢
      omega) hv
  rw [← delete (q := q) j n, Nat.add_right_comm] at he
  rw [he] at hm
  have hx := hm.symm.trans (hl.add_right (q ^ n j))
  have hq' : 2 * q ^ n j ≤ q ^ (n j + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hq
  have := hx.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem isolate (hq : 1 < q) (hc : Fintype.card J < D)
    (hk : Fintype.card K ≤ Fintype.card J) {n : J → ℕ} (hn : Spaced N D n) (f : K → ℕ)
    (h₁ : exponent q f < exponent q n + q ^ N)
    (h₂ : exponent q n < exponent q f + q ^ N) :
    exponent q f = exponent q n ∧ ∃ e : J ≃ K, ∀ j, f (e j) = n j := by
  let u := exponent q n - exponent q f
  let v := exponent q f - exponent q n
  have hu : u < q ^ N := by unfold u; omega
  have hv : v < q ^ N := by unfold v; omega
  have he : exponent q f + u = exponent q n + v := by unfold u v; omega
  choose g hle hge using window hq hc hk hn f hu hv he
  have hi : Function.Injective g := by
    intro i j hij
    by_contra h
    have := hn.apart i j h
    have h₃ := hle i
    have h₄ := hge i
    rw [hij] at h₃ h₄
    have := hle j
    have := hge j
    omega
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi, le_antisymm (Fintype.card_le_of_injective g hi) hk⟩)
  have heq : exponent q f = exponent q n := by
    have hf : exponent q f ≡ 0 [MOD q ^ N] := by
      apply Nat.ModEq.sum_zero
      intro k _
      obtain ⟨j, rfl⟩ := e.surjective k
      have h := hge j
      have := hn.large j
      exact (Nat.pow_dvd_pow q (by omega : N ≤ f (g j))).modEq_zero_nat
    have ht : exponent q n ≡ 0 [MOD q ^ N] := by
      apply Nat.ModEq.sum_zero
      intro j _
      have := hn.large j
      exact (Nat.pow_dvd_pow q (by omega : N ≤ n j)).modEq_zero_nat
    have hm := hf.trans ht.symm
    exact le_antisymm (hm.le_of_lt_add h₁) (hm.symm.le_of_lt_add h₂)
  refine ⟨heq, e, ?_⟩
  have hh : (∑ j, q ^ f (e j)) = ∑ j, q ^ n j :=
    (e.sum_comp fun k => q ^ f k).trans heq
  have hall := (sum_eq_sum_iff_of_le (fun j _ =>
    Nat.pow_le_pow_right (by omega : 0 < q) (show f (e j) ≤ n j from hle j))).mp hh
  intro j
  exact le_antisymm (hle j) ((Nat.pow_le_pow_iff_right hq).mp (hall j (mem_univ j)).ge)

theorem exists_spaced (A : J → Set ℕ) (hA : ∀ i, (A i).Infinite) (N D : ℕ) :
    ∃ n : J → ℕ, (∀ i, n i ∈ A i) ∧ Spaced N D n := by
  classical
  have aux (s : Finset J) : ∃ n : J → ℕ,
      (∀ i ∈ s, n i ∈ A i ∧ N + D ≤ n i) ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → n i + D < n j ∨ n j + D < n i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert k s hk ih =>
      obtain ⟨n, hn, hsep⟩ := ih
      obtain ⟨m, hm, hmax⟩ := (hA k).exists_gt (N + D + s.sup n)
      refine ⟨Function.update n k m, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · rw [Function.update_self]
          exact ⟨hm, by omega⟩
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hk)]
          exact hn i hi
      · intro i hi j hj hij
        rcases mem_insert.mp hi with rfl | hi'
        · rw [Function.update_self, Function.update_of_ne hij.symm]
          have := le_sup (f := n) (mem_of_mem_insert_of_ne hj hij.symm)
          omega
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi' hk)]
          rcases mem_insert.mp hj with rfl | hj
          · rw [Function.update_self]
            have := le_sup (f := n) hi'
            omega
          · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hk)]
            exact hsep i hi' j hj hij
  obtain ⟨n, hn, hs⟩ := aux univ
  exact ⟨n, fun i => (hn i (mem_univ i)).1, fun i => (hn i (mem_univ i)).2,
    fun i j => hs i (mem_univ i) j (mem_univ j)⟩

end TruthMines.MahlerPeriods.Gaps
