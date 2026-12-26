module

public import TruthMines.Results.NegativeSimplex.Reflection

/-!
# Computing the entire degree-two weight of plurality
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Quantization Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "G" => stdGaussian V
local notation "q" => (Fintype.card ι : ℝ)
local notation "e" => EuclideanSpace.basisFun ι ℝ

omit [Nonempty ι] in
private theorem one_out (u : ι → ℝ) (i : ι) (c : ℝ) (h : ∀ j, j ≠ i → u j = c) :
    ∑ j, u j = u i + (q-1)*c := by
  have he (j : ι) : u j = c + if i=j then u i - c else 0 := by
    by_cases hj : j = i
    · simp [hj]
    simp [Ne.symm hj, h _ hj]
  rw [sum_congr rfl fun j _ => he j, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  simp
  ring

omit [Nonempty ι] in
private theorem two_out (u : ι → ℝ) {i j : ι} (hij : i ≠ j) (c : ℝ)
    (h : ∀ k, k ≠ i → k ≠ j → u k = c) :
    ∑ k, u k = u i + u j + (q-2)*c := by
  have he (k : ι) : u k = c + (if i=k then u i - c else 0) +
      (if j=k then u j - c else 0) := by
    by_cases hi : k = i
    · simp [hi, hij.symm]
    by_cases hj : k = j
    · simp [hj, hij]
    simp [Ne.symm hj, Ne.symm hi, h _ hi hj]
  rw [sum_congr rfl fun k _ => he k, sum_add_distrib, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul]
  simp
  ring

local notation "d₀" => ((topSquare ι - 1) / q)
local notation "d₁" => (-d₀/(q-1))
local notation "d₂" => ((-2)*d₁/(q-2))

variable (hq : 2 < (Fintype.card ι : ℝ))
include hq

private theorem other_diag {i k : ι} (hk : k ≠ i) : H i k k = d₁ := by
  have hw (j : ι) (hj : j ≠ k) : H j k k = H i k k := by
    have hh := H_perm (Equiv.swap i j) i k k
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hk hj.symm] at hh
  have hh := one_out (fun j => H j k k) k (H i k k) hw
  rw [H_sum, H_diag] at hh
  exact (eq_div_iff (by linarith : q-1 ≠ 0)).mpr (by linarith)

private theorem next_entry {i l : ι} (hl : l ≠ i) : H i i l = d₁ := by
  have hw (j : ι) (hj : j ≠ i) : H i i j = H i i l := by
    have hh := H_perm (Equiv.swap l j) i i l
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hl.symm hj.symm] at hh
  have hh := one_out (H i i) i (H i i l) hw
  rw [row_zero, H_diag] at hh
  exact (eq_div_iff (by linarith : q-1 ≠ 0)).mpr (by linarith)

private theorem last_entry {i k l : ι} (hk : k ≠ i) (hl : l ≠ i) (hlk : l ≠ k) :
    H i k l = d₂ := by
  have hw (j : ι) (hj : j ≠ i) (hjk : j ≠ k) : H i k j = H i k l := by
    have hh := H_perm (Equiv.swap l j) i k l
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hl.symm hj.symm,
      Equiv.swap_apply_of_ne_of_ne hlk.symm hjk.symm] at hh
  have hh := two_out (H i k) hk.symm (H i k l) hw
  rw [row_zero, other_diag hq hk, H_symm i k i, next_entry hq hk] at hh
  exact (eq_div_iff (by linarith : q-2 ≠ 0)).mpr (by linarith)

theorem second_weight (i : ι) :
    (∑ k, ∑ l, H i k l ^ 2) = (topSquare ι - 1)^2/((q-1)*(q-2)) := by
  have ha : (∑ l, H i i l ^ 2) = d₀^2 + (q-1)*d₁^2 := by
    rw [one_out (fun l => H i i l ^ 2) i (d₁^2) (fun l h => by rw [next_entry hq h]),
      H_diag]
  have hb (k : ι) (hk : k ≠ i) : (∑ l, H i k l ^ 2) = d₁^2 + d₁^2 + (q-2)*d₂^2 := by
    rw [two_out (fun l => H i k l ^ 2) hk.symm (d₂^2) (fun l hl hlk => by
      rw [last_entry hq hk hl hlk]), other_diag hq hk, H_symm i k i, next_entry hq hk]
  rw [one_out _ i _ hb, ha]
  have h1 : 0 < q-1 := by linarith
  have h2 : 0 < q-2 := by linarith
  field_simp
  ring

/-- Explicit second-order upper estimate for the actual simplex agreement. -/
theorem simplex_upper [Nontrivial ι] {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    agreement (-t) (simplex (ι := ι)) ≤ (1-t*radiusSq ι +
      t^2/2*(q^2*(topSquare ι - 1)^2/((q-1)*(q-2))))/q + t^4 := by
  let c := (1/q)^2 - t*(radiusSq ι/q^2) +
      t^2/2 * ((topSquare ι-1)^2 / ((q-1)*(q-2))) + t^4 * (1/q)
  have hc (i : ι) : cross (-t) (simplex i) (simplex i) ≤ c := by
    have hh := (simplex_cell i).noise_bound ht ht' e
    have hd := second_weight hq i
    unfold H at hd
    rw [hd, simplex_mass] at hh
    unfold c
    linarith [mul_le_mul_of_nonneg_left (winner_norm i) ht]
  refine le_trans (sum_le_sum (s := univ) (fun i _ => hc i)) ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  apply le_of_eq
  unfold c
  field_simp
