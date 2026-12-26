module

public import TruthMines.Results.UndirectedCirculants.Statement
import TruthMines.Results.UndirectedCirculants.Squeeze

/-! # A common fixed-diameter limit for exact and approximate undirected circulants -/

open Filter

namespace TruthMines.Results.UndirectedCirculants

/-- The order normalized by the degree to the power h has a positive limit
through all degrees, even with a fixed divisibility requirement on the order.
Allowing o(d^h) missing targets and only a degree budget gives the same limit. -/
public theorem undirected_limit : Claim.undirected_limit := by
  intro h hh
  obtain _ | k := h
  · omega
  have hk : 0 < k := by omega
  obtain ⟨hl,hu⟩ := bounds (Nat.succ_pos k)
  refine ⟨hl,hu,?_,?_⟩
  · intro L hL
    have hz : Tendsto (fun d : ℕ => (((fun _ => 0 : ℕ → ℕ) d : ℕ) : ℝ) / (d : ℝ)^(k+1))
        atTop (nhds 0) := by simp
    exact converge hk hL hz (fun d => {n | 0 < n ∧ L ∣ n ∧ CirculantBases.Circulant (k+1) 2 d n})
      (fun _ _ hn hd hg => ⟨hn,hd,hg⟩) (fun _ _ h => ⟨h.1, graph_almost _ h.2.2⟩)
  · intro E hE
    exact converge hk (L := 1) one_pos hE (fun d => {n | 0 < n ∧ Almost (k+1) d (E d) n})
      (fun _ _ hn _ hg => ⟨hn, graph_almost _ hg⟩) (fun _ _ h => h)

end TruthMines.Results.UndirectedCirculants
