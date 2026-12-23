module

public import TruthMines.HodgeChernLifting.Main
import Mathlib.Tactic.Ring

/-!
# Finite detection on orthogonal obstruction summands

Only the first N pure moments are needed for N orthogonal directions.
The directions need not be idempotents. For example a positive-degree
class can have nonzero powers only up to a prescribed degree. The
multiplicities need not be equal, as long as no nonempty group of them
has zero sum.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

variable {ι K : Type*} [Fintype ι] [Field K]

open Finset

private theorem separate [DecidableEq K] (v : ι → K) (a : K)
    (s : Finset K) (w : ι → K) (ha : a ∉ s)
    (hs : ∀ i, w i ≠ 0 → v i ≠ a → v i ∈ s)
    (h : ∀ j : ℕ, j ≤ s.card → ∑ i, w i * v i ^ j = 0) :
    ∑ i with v i = a, w i = 0 := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    have hx : ∑ i, w i = 0 := by simpa using h 0 (Nat.zero_le _)
    refine (Finset.sum_subset (filter_subset _ univ) ?_).trans hx
    intro i hi hnot
    by_contra hw
    exact notMem_empty _ (hs i hw fun he => hnot (mem_filter.mpr ⟨hi, he⟩))
  | @insert b s hb ih =>
    rw [mem_insert, not_or] at ha
    have hsep := ih (fun i => w i * (v i - b)) ha.2
      (by
        intro i hi hia
        obtain ⟨hw, hv⟩ := mul_ne_zero_iff.mp hi
        exact (mem_insert.mp (hs i hw hia)).resolve_left (sub_ne_zero.mp hv))
      (by
        intro j hj
        have hcard : j+1 ≤ (insert b s).card := by
          rw [card_insert_of_notMem hb]
          omega
        calc
          _ = (∑ i, w i * v i ^ (j+1)) - (∑ i, w i * v i ^ j) * b := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            apply sum_congr rfl
            intro i _
            rw [pow_succ]
            ring
          _ = 0 := by rw [h _ hcard, h j (by omega), zero_mul, sub_zero])
    apply (mul_eq_zero.mp (show (∑ i with v i = a, w i) * (a-b) = 0 from ?_)).resolve_right
      (sub_ne_zero.mpr ha.1)
    rw [sum_mul]
    refine Eq.trans ?_ hsep
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]

/-- A weighted Vandermonde test, allowing repeated eigenvalues. -/
theorem weighted_powers_zero (v w : ι → K)
    (hw : ∀ s : Finset ι, s.Nonempty → ∑ i ∈ s, w i ≠ 0)
    (h : ∀ j : ℕ, 0 < j → j ≤ Fintype.card ι → ∑ i, w i * v i ^ j = 0) :
    ∀ i, v i = 0 := by
  classical
  intro i
  let s := (univ.image v).erase (v i)
  have hcard : s.card < Fintype.card ι := lt_of_lt_of_le
    (card_erase_lt_of_mem (mem_image_of_mem v (mem_univ i))) card_image_le
  have he := separate v (v i) s (fun k => w k * v k) (notMem_erase _ _)
    (fun k _ hk => mem_erase.mpr ⟨hk, mem_image_of_mem v (mem_univ k)⟩)
    (by
      intro j hj
      simpa only [pow_succ', mul_assoc] using h (j+1) (by omega) (by omega))
  have hmul : (∑ k with v k = v i, w k) * v i = 0 := by
    rw [sum_mul]
    refine Eq.trans ?_ he
    apply sum_congr rfl
    intro k hk
    rw [(mem_filter.mp hk).2]
  exact (mul_eq_zero.mp hmul).resolve_left (hw _ ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩)

variable {R S : Type*} [Ring R] [Ring S]

theorem orthogonal_sum_pow (p : ι → R) (hp : ∀ i j, i ≠ j → p i * p j = 0)
    {n : ℕ} (hn : 0 < n) : (∑ i, p i) ^ n = ∑ i, p i ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [pow_succ, ih, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, sum_eq_single_of_mem i (mem_univ i), pow_succ]
    intro j _ hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ, mul_assoc, hp _ _ (Ne.symm hj), mul_zero]

namespace PeriodTrace

variable {L : Family R} (T : PeriodTrace L S)

def specialAdd : R →+ S :=
  PowerSeries.constantCoeff.toAddMonoidHom.comp
    (T.tr.comp PowerSeries.C.toAddMonoidHom)

theorem Vanishing.pure {T : PeriodTrace L S} {z : R} (h : T.Vanishing z)
    {j : ℕ} (hj : 0 < j) : T.special (z^j) = 0 := by
  have he := h j 0 hj
  change T.special (Polynomial.constantCoeff
    ((Polynomial.C z + Polynomial.X * Polynomial.C (PowerSeries.constantCoeff L.b)) ^ j)) = 0 at he
  rwa [map_pow, map_add, origin_C, map_mul, origin_X, zero_mul, add_zero] at he

variable [Algebra K R] [Module K S]

/-- A test in terms of multiplication and the trace on representatives
of the obstruction space. No injectivity or smoothness assumption. -/
theorem orthogonal_detection {r : ℕ} (hf : PowerSeries.X^(2*r+1) ∣ L.f)
    (q : ι → R) (w : ι → K) (c : ℕ → S)
    (hlin : ∀ (a : K) (x : R), T.special (a • x) = a • T.special x)
    (hw : ∀ s : Finset ι, s.Nonempty → ∑ i ∈ s, w i ≠ 0)
    (hc : ∀ j : ℕ, 0 < j → j ≤ Fintype.card ι → c j ≠ 0)
    (htr : ∀ i j, 0 < j → j ≤ Fintype.card ι → T.special (q i ^ j) = w i • c j)
    (hq : ∀ i k, i ≠ k → q i * q k = 0)
    (hspan : ∀ z, L.Survives r z → ∃ v : ι → K, L.Boundary r (z - ∑ i, v i • q i)) :
    T.Detects r := by
  intro z hz h
  obtain ⟨v, hv⟩ := hspan z hz
  have hm := (T.vanishing_congr hf hz hv).mp h
  have H : ∀ i, v i = 0 := by
    apply weighted_powers_zero v w hw
    intro j hj hN
    have hd := hm.pure hj
    rw [orthogonal_sum_pow _ (by
      intro i k hik
      rw [smul_mul_assoc, mul_smul_comm, hq i k hik, smul_zero, smul_zero]) hj] at hd
    have hh : (∑ i, w i * v i ^ j) • c j = 0 := by
      rw [Finset.sum_smul]
      refine Eq.trans ?_ hd
      change _ = T.specialAdd _
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      change _ = T.special _
      rw [smul_pow, hlin, htr i j hj hN, smul_smul, mul_comm]
    by_contra hne
    apply hc j hj hN
    simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] using
      congrArg (fun z => (∑ i, w i * v i ^ j)⁻¹ • z) hh
  simpa only [H, zero_smul, sum_const_zero, sub_zero] using hv

end PeriodTrace

end TruthMines.HodgeChernLifting
