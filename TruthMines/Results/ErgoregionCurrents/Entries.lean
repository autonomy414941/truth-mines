module

public import TruthMines.Results.ErgoregionCurrents.Tensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Independent entries of a five-dimensional Weyl tensor. There are five
sectional entries, two entries per off-diagonal Ricci equation and two
per four-element set. -/
@[expose] public noncomputable section
open Finset
namespace TruthMines.Results.ErgoregionCurrents

abbrev Key := I × I × I × I

def entry (n : Fin 35) : Key :=
  #[(1,2,1,2), (1,3,1,3), (1,4,1,4), (2,3,2,3), (2,4,2,4),
    (2,0,2,1), (3,0,3,1), (1,0,1,2), (3,0,3,2), (1,0,1,3),
    (2,0,2,3), (1,0,1,4), (2,0,2,4), (0,1,0,2), (3,1,3,2),
    (0,1,0,3), (2,1,2,3), (0,1,0,4), (2,1,2,4), (0,2,0,3),
    (1,2,1,3), (0,2,0,4), (1,2,1,4), (0,3,0,4), (1,3,1,4),
    (0,1,2,3), (0,2,1,3), (0,1,2,4), (0,2,1,4), (0,1,3,4),
    (0,3,1,4), (0,2,3,4), (0,3,2,4), (1,2,3,4), (1,3,2,4)][n.val]'n.isLt

def atKey (C : Four) (k : Key) : ℝ := C k.1 k.2.1 k.2.2.1 k.2.2.2

variable {C : Four}

private theorem probe {i j k l : I} (hz : ∀ n, atKey C (entry n) = 0)
    (hx : ∃ n, entry n = (i,j,k,l)) : C i j k l = 0 := by
  obtain ⟨n, hn⟩ := hx
  simpa only [hn, atKey] using hz n

private theorem mixed_cover : ∀ j k : I, j < k →
    ∃ a : I, a ≠ j ∧ a ≠ k ∧ ∀ i : I, i ≠ a → i ≠ j → i ≠ k →
      ∃ n, entry n = (i,j,i,k) := by decide +kernel

private theorem distinct_cover : ∀ i j k l : I, i < j → j < k → k < l →
    (∃ n, entry n = (i,j,k,l)) ∧ (∃ n, entry n = (i,k,j,l)) := by decide +kernel

theorem Weyl.zeroLeft (h : Weyl C) (i j k : I) : C i i j k = 0 := by
  linarith only [h.alt i i j k]

theorem Weyl.zeroRight (h : Weyl C) (i j k : I) : C i j k k = 0 := by
  rw [h.pair, h.zeroLeft]

private theorem no_mixed (h : Weyl C) (hz : ∀ n, atKey C (entry n) = 0)
    (i j k : I) (hj : j < k) : C i j i k = 0 := by
  obtain ⟨a, _, _, hcover⟩ := mixed_cover j k hj
  have ho (x : I) (ha : x ≠ a) : C x j x k = 0 := by
    by_cases h₁ : x = j
    · subst x
      exact h.zeroLeft _ _ _
    by_cases h₂ : x = k
    · subst x
      exact h.zeroRight _ _ _
    exact probe hz (hcover x ha h₁ h₂)
  by_cases hi : i = a
  · subst i
    have ht := h.trace j k
    rw [sum_eq_single a (fun x _ hx => by rw [ho x hx, mul_zero])
      (by simp)] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by unfold sign; split <;> norm_num)
  exact ho i hi

private theorem trace_row (h : Weyl C) (j : I) :
    -C 0 j 0 j + C 1 j 1 j + C 2 j 2 j + C 3 j 3 j + C 4 j 4 j = 0 := by
  have ht := h.trace j j
  norm_num [Fin.sum_univ_succ, sign] at ht
  linarith only [ht]

private theorem diag_sym (h : Weyl C) (i j : I) : C i j i j = C j i j i := by
  rw [h.alt i j, h.altRight j i i j, neg_neg]

private theorem no_diagonal (h : Weyl C) (hz : ∀ n, atKey C (entry n) = 0)
    (i j : I) : C i j i j = 0 := by
  have a : C 1 2 1 2 = 0 := hz 0
  have b : C 1 3 1 3 = 0 := hz 1
  have c : C 1 4 1 4 = 0 := hz 2
  have d : C 2 3 2 3 = 0 := hz 3
  have e : C 2 4 2 4 = 0 := hz 4
  have t0 := trace_row h 0
  have t1 := trace_row h 1
  have t2 := trace_row h 2
  have t3 := trace_row h 3
  have t4 := trace_row h 4
  simp only [h.zeroLeft, diag_sym h 1 0, diag_sym h 2 0, diag_sym h 3 0, diag_sym h 4 0,
    diag_sym h 2 1, diag_sym h 3 1, diag_sym h 4 1, diag_sym h 3 2, diag_sym h 4 2,
    diag_sym h 4 3, a, b, c, d, e] at t0 t1 t2 t3 t4
  have d0 : C 0 1 0 1 = 0 := by linarith only [t0,t1,t2,t3,t4]
  have d1 : C 0 2 0 2 = 0 := by linarith only [t0,t1,t2,t3,t4]
  have d2 : C 0 3 0 3 = 0 := by linarith only [t0,t1,t2,t3,t4]
  have d3 : C 0 4 0 4 = 0 := by linarith only [t0,t1,t2,t3,t4]
  have d4 : C 3 4 3 4 = 0 := by linarith only [t0,t1,t2,t3,t4]
  have z (x y : I) (hxy : x < y) : C x y x y = 0 := by
    fin_cases x <;> fin_cases y <;> norm_num at hxy <;> assumption
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact z i j hlt
  · exact h.zeroLeft _ _ _
  · rw [diag_sym h]
    exact z _ _ hgt

private theorem no_ordered (h : Weyl C) (hz : ∀ n, atKey C (entry n) = 0)
    (i j k l : I) (hij : i < j) (hkl : k < l) (hik : i ≤ k) : C i j k l = 0 := by
  rcases hik.eq_or_lt with rfl | hik
  · rcases lt_trichotomy j l with hlt | rfl | hgt
    · exact no_mixed h hz _ _ _ hlt
    · exact no_diagonal h hz i j
    · rw [h.pair]
      exact no_mixed h hz _ _ _ hgt
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact probe hz (distinct_cover _ _ _ _ hij hjk hkl).1
  · rw [h.alt i j, no_mixed h hz j i l (hij.trans hkl), neg_zero]
  rcases lt_trichotomy j l with hjl | rfl | hlj
  · exact probe hz (distinct_cover _ _ _ _ hik hkj hjl).2
  · rw [h.alt i j, h.altRight j i k j, neg_neg]
    exact no_mixed h hz j i k hik
  have e := h.cycle i j k l
  rw [h.pair j k i l, h.altRight i l j k,
    h.alt k i j l, h.altRight i k j l] at e
  have h₁ : C i k l j = 0 := probe hz (distinct_cover _ _ _ _ hik hkl hlj).1
  have h₂ : C i l k j = 0 := probe hz (distinct_cover _ _ _ _ hik hkl hlj).2
  linarith only [e,h₁,h₂]

theorem zero_of_entries (h : Weyl C) (hz : ∀ n, atKey C (entry n) = 0) : C = 0 := by
  have both (i j k l : I) (hi : i < j) (hk : k < l) : C i j k l = 0 := by
    rcases le_total i k with hu | hu
    · exact no_ordered h hz i j k l hi hk hu
    rw [h.pair]
    exact no_ordered h hz k l i j hk hi hu
  have one (i j k l : I) (hi : i < j) : C i j k l = 0 := by
    rcases lt_trichotomy k l with hk | rfl | hk
    · exact both _ _ _ _ hi hk
    · exact h.zeroRight _ _ _
    rw [h.altRight i j k l, both _ _ _ _ hi hk, neg_zero]
  funext i j k l
  change C i j k l = 0
  rcases lt_trichotomy i j with hi | rfl | hi
  · exact one _ _ _ _ hi
  · exact h.zeroLeft _ _ _
  rw [h.alt i j, one _ _ _ _ hi, neg_zero]

end TruthMines.Results.ErgoregionCurrents
