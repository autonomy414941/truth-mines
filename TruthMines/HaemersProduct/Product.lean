module

public import TruthMines.HaemersProduct.Estimate

/-! Hedetniemi's identity for the complementary fractional Haemers
bound when a clique in one factor reaches the smaller bound. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.HaemersProduct

open MycielskiHaemers Filter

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

theorem complete_factor (G : SimpleGraph V) (K : Type*) [Field K] (hm : 0 < m) :
    bound (withClique G m) K = min (bound G K) m := by
  refine le_antisymm (le_min ?_ ?_) (complete_lower G K hm)
  · exact mono K Prod.fst fun e => e.1
  · let Q : Rep (withClique G m) K Unit (Fin m) := {
      X := fun s => Matrix.of fun j _ => if j = s.2 then 1 else 0
      Y := fun s => Matrix.of fun _ j => if j = s.2 then 1 else 0
      self := by
        intro s
        ext i j
        simp [Matrix.mul_apply]
      edge := by
        intro s t e
        ext i j
        simp [Matrix.mul_apply, e.2.symm] }
    simpa using Q.bound_le Fintype.card_pos

def categorical (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

/-- The categorical product identity whenever the second factor has
a clique reaching the smaller of the two bounds. -/
theorem clique_threshold [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (K : Type*) [Field K] (hm : 0 < m) (f : Fin m → W)
    (hf : ∀ i j, i ≠ j → H.Adj (f i) (f j))
    (hc : min (bound G K) (bound H K) ≤ m) :
    bound (categorical G H) K = min (bound G K) (bound H K) := by
  refine le_antisymm (le_min (mono K Prod.fst fun e => e.1) (mono K Prod.snd fun e => e.2)) ?_
  calc
    _ ≤ min (bound G K) m := le_min (min_le_left _ _) hc
    _ = bound (withClique G m) K := (complete_factor G K hm).symm
    _ ≤ _ := mono (G := withClique G m) (H := categorical G H) K
      (fun s => (s.1, f s.2)) fun e => ⟨e.1, hf _ _ e.2⟩

end TruthMines.HaemersProduct
