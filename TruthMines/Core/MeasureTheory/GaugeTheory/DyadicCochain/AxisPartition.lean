/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.RationalChains

/-! # Independently checkable physical-link shards

Every link term belongs to exactly one axis shard. Vanishing of the
four checked integer numerator shards therefore proves a single
identity against every test field on the full lattice. -/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

def axisSlice (t : Terms LinkZ4) (i : Fin 4) : Terms LinkZ4 :=
  t.filter fun p => decide (p.1.2=i)

theorem pair_axisSlice_sum (t : Terms LinkZ4) (a : LinkField ℚ) :
    (∑ i,pair (axisSlice t i) a) = pair t a := by
  induction t with
  | nil => simp [axisSlice]
  | cons p t ih =>
    have he (i : Fin 4) : pair (axisSlice (p::t) i) a =
        (if p.1.2=i then (p.2 : ℚ)*a p.1 else 0) + pair (axisSlice t i) a := by
      by_cases h : p.1.2=i <;> simp [axisSlice,h]
    simp only [he,Finset.sum_add_distrib,ih,pair_cons]
    rw [Finset.sum_eq_single p.1.2]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

/-- Checking disjoint axis shards is an exact kernel reduction of the
unsharded physical identity, not an assumption of a finite volume. -/
theorem pair_eq_zero_of_axis_shards (t : Terms LinkZ4)
    (h : ∀ i,normalizeLinkTerms (axisSlice t i) = [])
    (a : LinkField ℚ) : pair t a = 0 := by
  rw [← pair_axisSlice_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact pair_eq_zero_of_normalizeLink _ (h i) a

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
