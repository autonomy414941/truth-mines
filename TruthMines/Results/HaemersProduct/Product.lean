module

public import TruthMines.Results.HaemersProduct.Estimate

/-! Hedetniemi's identity for the complementary fractional Haemers
bound when a clique in one factor reaches the smaller bound. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.HaemersProduct

open TruthMines.Core.Combinatorics.FractionalHaemers Filter

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}

theorem mono (K : Type*) [Field K] [Fintype W]
    (f : V → W) (h : ∀ {u v}, G.Adj u v → H.Adj (f u) (f v)) :
    bound G K ≤ bound H K := by
  apply le_csInf (costs_nonempty H K)
  rintro _ ⟨A, B, _, _, _, ha, ⟨R⟩, rfl⟩
  let P : Rep G K A B := {
    X := R.X ∘ f
    Y := R.Y ∘ f
    self := fun v => R.self (f v)
    edge := fun e => R.edge (h e) }
  exact P.bound_le ha

variable [Fintype V] [Nonempty V]

/-- Every representation of a product with K_m costs at least the
smaller of m and the cost of the other factor, including over finite
fields and without assuming the infimum is attained. -/
theorem complete_lower (G : SimpleGraph V) (K : Type*) [Field K] (hm : 0 < m) :
    min (bound G K) m ≤ bound (withClique G m) K := by
  refine le_csInf (costs_nonempty _ _) ?_
  rintro _ ⟨D, N, _, _, _, hd, ⟨P⟩, rfl⟩
  have ht := lt_of_lt_of_le zero_lt_one (one_le_bound G K)
  apply (mul_le_mul_iff_right₀ ht).mp
  obtain ⟨u, hu, hc⟩ := bound_approx G K
  refine le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.mul (hu.min tendsto_const_nhds))
    (hu.mul tendsto_const_nhds) fun n => ?_
  obtain ⟨A, B, _, _, _, ha, ⟨R⟩, h⟩ := hc n
  rw [h]
  exact finite_estimate hm R ha P hd

end TruthMines.Results.HaemersProduct
