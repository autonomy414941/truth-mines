-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Fintype.Option

/-! # Absolute convergence of products of finitely many series

Shared between the all-rank averaged monogenic ideal zeta function and
its fixed-order conductor Euler numerator. -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Analysis

open Function Filter
open scoped BigOperators Classical Topology

/-- The product of finitely many absolutely convergent series equals the
absolutely convergent series indexed by all tuples of their indices. -/
theorem hasSum_finitePi {R : Type*} [NormedField R] [CompleteSpace R]
    (ι : Type) [Fintype ι] (f : ι → ℕ → R)
    (h : ∀ i, Summable fun k => ‖f i k‖) :
    HasSum (fun a : ι → ℕ => ∏ i, f i (a i)) (∏ i, ∑' k, f i k) ∧
      Summable (fun a : ι → ℕ => ‖∏ i, f i (a i)‖) := by
  let box (N : ℕ) := Fintype.piFinset (fun _ : ι => Finset.range N)
  have hc : ∀ t : Finset (ι → ℕ), ∃ N : ℕ, ∀ M ≥ N, t ⊆ box M := by
    intro t
    let u := t.biUnion fun a => (Finset.univ : Finset ι).image a
    refine ⟨u.sup id + 1, fun M hM a ha => Fintype.mem_piFinset.mpr ?_⟩
    intro i
    have hi : a i ∈ u := Finset.mem_biUnion.mpr
      ⟨a, ha, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
    have hb : a i ≤ u.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_range.mpr (by omega)
  have hnorm : Summable (fun a : ι → ℕ => ‖∏ i, f i (a i)‖) := by
    refine summable_of_sum_le (fun a => norm_nonneg _) (c := ∏ i, ∑' k, ‖f i k‖) fun t => ?_
    obtain ⟨N, hN⟩ := hc t
    simp_rw [norm_prod]
    calc
      _ ≤ ∑ a ∈ box N, ∏ i, ‖f i (a i)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (hN N le_rfl) (fun a _ _ =>
          Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = ∏ i, ∑ k ∈ Finset.range N, ‖f i k‖ :=
        Finset.sum_prod_piFinset (Finset.range N) (fun (i : ι) (k : ℕ) => ‖f i k‖)
      _ ≤ _ := Finset.prod_le_prod₀
        (fun i _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (fun i _ => (h i).sum_le_tsum _ (fun _ _ => norm_nonneg _))
  refine ⟨?_, hnorm⟩
  have hb : Tendsto box atTop atTop := tendsto_atTop_atTop.mpr hc
  have hlim₁ := hnorm.of_norm.hasSum.comp hb
  have hlim₂ : Tendsto (fun N : ℕ => ∑ a ∈ box N, ∏ i, f i (a i)) atTop
      (𝓝 (∏ i, ∑' k, f i k)) := by
    simp_rw [box, Finset.sum_prod_piFinset]
    exact tendsto_finsetProd Finset.univ (fun i _ => (h i).of_norm.hasSum.tendsto_sum_nat)
  exact (tendsto_nhds_unique hlim₁ hlim₂) ▸ hnorm.of_norm.hasSum

end TruthMines.Core.Analysis
