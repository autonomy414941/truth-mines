module

public import TruthMines.Results.SparseSeries.Carries

/-!
# A uniform height budget

The number of shifts may depend on the precision. For each fixed
multiplicity the total cost of their coefficients is sublinear. The
budget below therefore depends only on the field, bases and modulus.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along along_le)
open scoped Classical Topology

variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [Fintype J] [Sampling]
    {c : ℕ → J → K} {L : ℕ}

def Light (c : ℕ → J → K) : Prop :=
  ∀ j, Tendsto (fun n : ℕ => height (c n j) / n) along (𝓝 0)

omit [Fintype J] in
theorem Light.cost_limit (hc : Light c) (j : J) :
    Tendsto (fun n : ℕ => cost (c n j) / n) along (𝓝 0) := by
  obtain ⟨A,hA,h⟩ := cost_bound K
  have ht := ((tendsto_one_div_atTop_nhds_zero_nat.mono_left along_le).add (hc j)).const_mul A
  rw [zero_add, mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => div_nonneg (cost_nonneg _) (Nat.cast_nonneg _)) (fun n => ?_)
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h _) (Nat.cast_nonneg _)

theorem Light.budget (hc : Light c) (m : ℕ) :
    ∀ᶠ n : ℕ in along, ∑ j, (m : ℝ) * cost (c n j) ≤ n := by
  have ht := tendsto_finsetSum univ (fun j _ => (hc.cost_limit j).const_mul (m : ℝ))
  simp only [mul_zero, sum_const_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    (eventually_gt_atTop 0).filter_mono along_le] with n hn hn'
  simp only [← mul_div_assoc, ← sum_div] at hn
  exact ((div_lt_one (by exact_mod_cast hn' : 0 < (n : ℝ))).mp hn).le

variable (α : I → K) (L : ℕ)

def charge : ℝ := Fintype.card (Sym K) * (1 + L * ∑ i, cost (α i))

omit [Sampling] in
theorem charge_nonneg : 0 ≤ charge α L := by
  have := sum_nonneg (s := univ) (fun i _ => cost_nonneg (α i))
  unfold charge
  positivity

def residues (c : ℕ → J → K) (u : ℕ → J → I → ℕ) (a : Sym K × J → ℕ) (n : ℕ) :=
  bundle α (c n) (u n) (L*n) a

theorem covered (hL : 0 < L) (hc : Light c) (u : ℕ → J → I → ℕ) :
    Covered (H := charge α L) (residues α L c u) := by
  intro m
  filter_upwards [hc.budget m, (eventually_gt_atTop 0).filter_mono along_le] with n hn hn'
  let d := (∏ j, clear (c n j) ^ m) * ∏ i, clear (α i) ^ (L*n)
  refine ⟨∏ _τ : Sym K, d, fun a => ?_⟩
  have bound (τ : Sym K) : Covers d ((1 + L * ∑ i, cost (α i)) * n)
      (τ (part α (c n) (u n) (L*n) (fun k => counts a (τ,k)))) := by
    refine Covers.conjugate (Covers.mono (Covers.mul
      (H := ∑ j, (m : ℝ) * cost (c n j))
      (G := ∑ i, ((L*n : ℕ) : ℝ) * cost (α i)) ?_ ?_) ?_) τ
    · exact Covers.product (fun j => Covers.power (c n j) (Nat.le_of_lt_succ (a (τ,j)).isLt))
    · exact Covers.product (fun i => Covers.power (α i) (Nat.mod_lt _ (Nat.mul_pos hL hn')).le)
    · rw [← Finset.mul_sum (a := ((L*n : ℕ) : ℝ)), Nat.cast_mul]
      linarith
  have hh := Covers.product bound
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at hh
  exact hh

end TruthMines.SparseSeries
