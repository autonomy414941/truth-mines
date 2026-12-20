import TruthMines.UndirectedCirculants.Squeeze

/-! # A common fixed-diameter limit for exact and approximate undirected circulants -/

open Finset CirculantBases TruthMines.FixedOrderBases TruthMines.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.UndirectedCirculants

/-- The order normalized by the degree to the power h has a positive limit
through all degrees, even with a fixed divisibility requirement on the order.
Allowing o(d^h) missing targets and only a degree budget gives the same limit. -/
theorem undirected_limit (h : ℕ) (hh : 2 ≤ h) :
    0 < coefficient h ∧ coefficient h ≤ 1 / (h.factorial : ℝ) ∧
    (∀ L : ℕ, 0 < L →
      Tendsto (fun d : ℕ => (extremum h L d : ℝ) / (d : ℝ) ^ h) atTop (nhds (coefficient h))) ∧
    (∀ E : ℕ → ℕ, Tendsto (fun d => (E d : ℝ) / (d : ℝ) ^ h) atTop (nhds 0) →
      Tendsto (fun d => (relaxed h d (E d) : ℝ) / (d : ℝ) ^ h) atTop (nhds (coefficient h))) := by
  obtain _ | k := h
  · omega
  have hk : 0 < k := by omega
  obtain ⟨hl,hu⟩ := bounds (Nat.succ_pos k)
  refine ⟨hl,hu,?_,?_⟩
  · intro L hL
    have hz : Tendsto (fun d : ℕ => (((fun _ => 0 : ℕ → ℕ) d : ℕ) : ℝ) / (d : ℝ)^(k+1))
        atTop (nhds 0) := by simp
    exact converge hk hL hz (fun d => {n | 0 < n ∧ L ∣ n ∧ Circulant (k+1) 2 d n})
      (fun _ _ hn hd hg => ⟨hn,hd,hg⟩) (fun _ _ h => ⟨h.1, graph_almost _ h.2.2⟩)
  · intro E hE
    exact converge hk (L := 1) one_pos hE (fun d => {n | 0 < n ∧ Almost (k+1) d (E d) n})
      (fun _ _ hn _ hg => ⟨hn, graph_almost _ hg⟩) (fun _ _ h => h)

end TruthMines.UndirectedCirculants
