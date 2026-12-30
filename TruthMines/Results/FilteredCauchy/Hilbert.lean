module

public import TruthMines.Results.FilteredCauchy.Statement
import TruthMines.Results.FilteredCauchy.Triangular
import TruthMines.Results.FilteredCauchy.Rows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scaled shifted Hilbert pairings with nested coefficient spaces. -/

public section

namespace TruthMines.Results.FilteredCauchy

open Finset


variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem rational_nodes (n s : ℕ) (q : ℚ) (hq : q ≠ 0) :
    Data n (fun i => (↑(s+i) : ℚ)) (fun j => (j : ℚ)+1) (fun j => q ^ j) where
  left := by
    intro a _ b _ h
    exact Nat.add_left_cancel (Nat.cast_injective (R := ℚ) h)
  right := by
    intro a _ b _ h
    exact Nat.cast_injective (R := ℚ) (add_right_cancel h)
  weight := fun j _ => pow_ne_zero j hq
  denominator := by
    intro i _ j _
    dsimp
    positivity

theorem hilbert_system (n s : ℕ) (q : ℚ) (hq : q ≠ 0) (S : ℕ → Submodule ℚ V)
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (v : ℕ → V) :
    (∀ i < n, ∀ z ∈ S i, ∑ j ∈ range n,
      q^(s+i+j) / (↑(s+i+j) + 1) * B (v j) z = 0) ↔
    System n (fun i => (↑(s+i) : ℚ)) (fun j => (j : ℚ)+1) (fun j => q ^ j) S B v := by
  unfold System
  refine forall_congr' fun i => forall_congr' fun _ =>
    forall_congr' fun z => forall_congr' fun _ => ?_
  have he : (∑ j ∈ range n, q^(s+i+j) / (↑(s+i+j) + 1) * B (v j) z) =
      q^(s+i) * ∑ j ∈ range n, q^j / (↑(s+i) + ((j:ℚ)+1)) * B (v j) z := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_add, Nat.cast_add (s+i) j, add_assoc, mul_div_assoc, mul_assoc]
  rw [he, mul_eq_zero, or_iff_right (pow_ne_zero (s+i) hq)]

theorem zero_tail {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    {n : ℕ} {x y w : ℕ → K} (h : Data n x y w) (v : ℕ → W)
    (hv : ∀ i, 0 < i → i < n → transform n x y w v i = 0) :
    ∀ i, 0 < i → i < n → v i = 0 := by
  have he := flag_tail h (fun _ => (⊥ : Submodule K W)) antitone_const v 1
  have hz := he.mpr (fun i hi hin => (Submodule.mem_bot K).mpr (hv i hi hin))
  exact fun i hi hin => (Submodule.mem_bot K).mp (hz i hi hin)

theorem first_slot {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    {n : ℕ} {x y w : ℕ → K} (hn : 0 < n) (S : ℕ → Submodule K W)
    (B : W →ₗ[K] W →ₗ[K] K) (v : ℕ → W) (h : Data n x y w)
    (hs : System n x y w S B v) (hv : ∀ i, 0 < i → i < n → v i = 0) :
    ∀ z ∈ S 0, B (v 0) z = 0 := by
  intro z hz
  have he := hs 0 hn z hz
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)] at he
  · exact (mul_eq_zero.mp he).resolve_left
      (div_ne_zero (h.weight 0 hn) (h.denominator 0 hn 0 hn))
  · intro j hj hj0
    simp [hv j (Nat.pos_of_ne_zero hj0) (mem_range.mp hj)]

theorem only_first {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    {n : ℕ} {x y w : ℕ → K} (hn : 0 < n) (S : ℕ → Submodule K W) (hS : Antitone S)
    (B : W →ₗ[K] W →ₗ[K] K) (v : ℕ → W) (h : Data n x y w)
    (hr : ∀ i, 0 < i → i < n → ∀ u ∈ S i, (∀ z ∈ S i, B u z = 0) → u = 0)
    (hm : ∀ i < n, v i ∈ S i) :
    System n x y w S B v ↔
      (∀ z ∈ S 0, B (v 0) z = 0) ∧ (∀ i, 0 < i → i < n → v i = 0) := by
  constructor
  · intro hs
    have ht := (system_split h S hS v B).mp hs
    have hz := zero_tail h v fun i hi hin =>
      hr i hi hin _ ((flag_iff h S hS v).mp hm i hin) (ht i hin)
    exact ⟨first_slot hn S B v h hs hz, hz⟩
  · rintro ⟨hh, ht⟩ i hi z hz
    apply sum_eq_zero
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [hh z (hS (Nat.zero_le i) hz), mul_zero]
    · simp [ht j hpos (mem_range.mp hj)]

end TruthMines.Results.FilteredCauchy
