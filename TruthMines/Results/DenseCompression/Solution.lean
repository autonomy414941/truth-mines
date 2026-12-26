module

public import TruthMines.Results.DenseCompression.Statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TruthMines.Results.DenseCompression.Parameters

/-!
# Solutions for avoid-or-compress in terms of missing states
-/

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.DenseCompression

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

private lemma first_compression (hsync : A.IsSynchronizing) {S : Finset Q} (hs : 1 < S.card) :
    ∃ (T : ℕ) (w : List α), A.IsMergeIndependent T S ∧
      #(A.image S w) < S.card ∧ w.length ≤ T+1 := by
  classical
  have hex : ∃ t, ¬ A.IsMergeIndependent t S := by
    obtain ⟨w, _, he⟩ := hsync
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp hs
    exact ⟨w.length, fun h => h x hx y hy
      (A.mem_mergeNeighbors.mpr ⟨hne, w, le_rfl, (he x).trans (he y).symm⟩)⟩
  let s := Nat.find hex
  have hprev (j : ℕ) (hj : j < s) : A.IsMergeIndependent j S := not_not.mp (Nat.find_min hex hj)
  have h : ¬ A.IsMergeIndependent s S := Nat.find_spec hex
  unfold Automaton.IsMergeIndependent at h
  push Not at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  obtain ⟨hne, w, hw, he⟩ := A.mem_mergeNeighbors.mp hxy
  have hpos : 0 < w.length := by
    by_contra! hz
    rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)] at he
    exact hne he
  refine ⟨s-1, w, hprev _ (by omega), lt_of_le_of_ne (A.card_image_le _ _) ?_, by omega⟩
  intro hc
  exact hne ((card_image_iff.mp hc) hx hy he)

public theorem compress_dense.{u, v} :
    Claim.compress_dense.{u, v} := by
  intro ε hε
  obtain ⟨p, hp⟩ := exists_nat_gt (22/ε)
  have hp' : 0 < (p : ℝ) := lt_trans (by positivity) hp
  obtain ⟨C, _, hc⟩ := time_bound p (Nat.cast_pos.mp hp')
  refine ⟨C, ?_⟩
  intro Q α _ _ A hsc hsync S m hs hm hcm hn
  obtain ⟨T, w, hi, hlt, hw⟩ := first_compression hsync hs
  have hu := (Nat.mul_le_mul_left (3*p) hw).trans (hc A hsc hsync S m T hm hcm hn hi)
  have hu' : 3*(p : ℝ)*w.length ≤ (p+66)*(m : ℝ)^2 := by exact_mod_cast hu
  refine ⟨w, hlt, ?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*(p : ℝ))
  rw [← mul_assoc]
  exact hu'.trans (mul_le_mul_of_nonneg_right
    (by linarith only [(div_lt_iff₀ hε).mp hp]) (sq_nonneg _))

public theorem avoid_or_compress.{u, v} :
    Claim.avoid_or_compress.{u, v} := by
  intro ε hε
  obtain ⟨C, hc⟩ := compress_dense.{u, v} ε hε
  refine ⟨3*C, ?_⟩
  intro Q α _ _ A hsc hsync S B m hm hcm hb hsub
  obtain ⟨u, hu, he⟩ := A.exists_avoiding_or_compressing_word hsync hb hsub
  by_cases hn : C*m ≤ Fintype.card Q
  · have hs : 1 < S.card := lt_of_le_of_lt (card_pos.mpr hb) (card_lt_card hsub)
    obtain ⟨w, hw, hw'⟩ := hc A hsc hsync S m hs hm (by omega) hn
    rcases le_total u.length w.length with h | h
    · exact ⟨u, hu, (Nat.cast_le.mpr h).trans hw', he⟩
    · exact ⟨w, h.trans hu, hw', .inr hw⟩
  · have h : 3*u.length ≤ m^2 := by
      rw [sq]
      exact (Nat.mul_le_mul_left 3 (show u.length ≤ C*m by omega)).trans
        (by rw [← mul_assoc]; exact Nat.mul_le_mul_right m hcm)
    have h' : 3*(u.length : ℝ) ≤ (m : ℝ)^2 := by exact_mod_cast h
    exact ⟨u, hu, by linarith only [h', mul_nonneg hε.le (sq_nonneg (m : ℝ))], he⟩

end TruthMines.Results.DenseCompression
