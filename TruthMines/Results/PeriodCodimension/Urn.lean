module

public import TruthMines.Results.PeriodCodimension.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! A size-biased one-letter extension of a uniform exponent vector. -/

@[expose] public section

namespace TruthMines.Results.PeriodCodimension

open MvPolynomial Finset Function


variable {σ : Type*} [Fintype σ]

noncomputable section

/-- All exponent vectors of total degree n. -/
def layer (σ : Type*) [Fintype σ] (n : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_eq n).toFinset

@[simp] theorem mem_layer {x : σ →₀ ℕ} {n : ℕ} :
    x ∈ layer σ n ↔ x.degree = n := Set.Finite.mem_toFinset _

theorem layer_pos [Nonempty σ] (n : ℕ) : 0 < ((layer σ n).card : ℚ) := by
  obtain ⟨i⟩ := ‹Nonempty σ›
  have h : 0 < (layer σ n).card :=
    Finset.card_pos.mpr ⟨Finsupp.single i n, mem_layer.mpr (Finsupp.degree_single i n)⟩
  exact_mod_cast h

/-- Add one to a coordinate, for drawing uniformly by degree. -/
def chance (x : σ →₀ ℕ) (i : σ) : ℚ :=
  ((x i : ℚ) + 1) / (x.degree + (Fintype.card σ : ℚ))

theorem chance_nn (x : σ →₀ ℕ) (i : σ) : 0 ≤ chance x i := by
  unfold chance
  positivity

theorem denom_pos [Nonempty σ] (n : ℕ) : 0 < (n : ℚ) + (Fintype.card σ : ℚ) := by
  have h : 0 < Fintype.card σ := Fintype.card_pos
  positivity

theorem chance_sum [Nonempty σ] (x : σ →₀ ℕ) : ∑ i, chance x i = 1 := by
  unfold chance
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, Finset.sum_add_distrib]
  have h := (denom_pos (σ := σ) x.degree).ne'
  simp [Finsupp.degree_eq_sum] at h ⊢
  exact h

/-- Expectation after adjoining one letter. -/
def draw (f : (σ →₀ ℕ) → ℚ) (x : σ →₀ ℕ) : ℚ :=
  ∑ i, chance x i * f (x + Finsupp.single i 1)

private theorem split_coord (f : (σ →₀ ℕ) → ℚ) (n : ℕ) (i : σ) :
    ∑ x ∈ layer σ n, ((x i : ℚ) + 1) * f (x + Finsupp.single i 1) =
      ∑ y ∈ layer σ (n+1), (y i : ℚ) * f y := by
  classical
  let B := (layer σ (n+1)).filter (fun y => 1 ≤ y i)
  have he : (∑ y ∈ B, (y i : ℚ) * f y) =
      ∑ y ∈ layer σ (n+1), (y i : ℚ) * f y := by
    refine sum_subset (filter_subset _ _) ?_
    intro y hy hn
    have hl : ¬ 1 ≤ y i := fun h => hn (mem_filter.mpr ⟨hy,h⟩)
    simp [show y i = 0 by omega]
  rw [← he]
  apply Finset.sum_bij (fun x _ => x + Finsupp.single i 1)
  · intro x hx
    have := mem_layer.mp hx
    simp [B, this]
  · exact fun _ _ _ _ h => add_right_cancel h
  · intro y hy
    obtain ⟨hy,hi⟩ := mem_filter.mp hy
    have heq := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    refine ⟨_, mem_layer.mpr ?_, heq⟩
    have h := congrArg Finsupp.degree heq
    rw [map_add, Finsupp.degree_single, mem_layer.mp hy] at h
    exact Nat.add_right_cancel h
  · intro x _
    simp

private theorem balance [Nonempty σ] (n : ℕ) (f : (σ →₀ ℕ) → ℚ) :
    ((n : ℚ) + Fintype.card σ) * (∑ x ∈ layer σ n, draw f x) =
      ((n : ℚ) + 1) * (∑ y ∈ layer σ (n+1), f y) := by
  have h := (denom_pos (σ := σ) n).ne'
  calc
    _ = ∑ x ∈ layer σ n, ∑ i, ((x i : ℚ) + 1) * f (x + Finsupp.single i 1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      unfold draw chance
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mem_layer.mp hx, ← mul_assoc, mul_div_cancel₀ _ h]
    _ = ∑ i, ∑ y ∈ layer σ (n+1), (y i : ℚ) * f y := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => split_coord f n i
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun y hy => ?_
      rw [← sum_mul, ← Nat.cast_sum, ← Finsupp.degree_eq_sum, mem_layer.mp hy]
      simp

/-- Starting with the empty monomial, weighted draws give uniform
expectation in each degree. -/
theorem draw_uniform [Nonempty σ] (n : ℕ) (f : (σ →₀ ℕ) → ℚ) :
    draw^[n] f 0 = (∑ x ∈ layer σ n, f x) / (layer σ n).card := by
  induction n generalizing f with
  | zero =>
    have he : layer σ 0 = {0} := by ext; simp [Finsupp.degree_eq_zero_iff]
    simp [he]
  | succ n ih =>
    rw [iterate_succ_apply, ih]
    have hc := balance n (fun _ : σ →₀ ℕ => (1:ℚ))
    simp [draw, chance_sum] at hc
    have hb := balance n f
    apply (div_eq_div_iff (layer_pos (σ := σ) n).ne' (layer_pos (σ := σ) (n+1)).ne').mpr
    apply mul_left_cancel₀ (denom_pos (σ := σ) n).ne'
    linear_combination (↑(layer σ (n+1)).card : ℚ) * hb - (∑ y ∈ layer σ (n+1), f y) * hc

end

end TruthMines.Results.PeriodCodimension
