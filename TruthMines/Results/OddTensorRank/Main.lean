module

public import TruthMines.Results.OddTensorRank.Pairwise
public import TruthMines.Results.OddTensorRank.Transfer

/-!
# An inverse-linear bound on the odd tensor exponent

For arbitrary order `2m+1` tensors over any field, the universal exponent
is at most `m + 27/m`. The rank in this statement uses ordinary sums of
products in the ground field. See `Format` for the coordinate definition.
-/

@[expose] public noncomputable section

namespace TruthMines.OddTensorRank

/-- The order bound for arbitrary odd tensors. There is no assumption on
characteristic, on symmetry of the tensor, or on its support. -/
theorem asymptoticRank_le {K S : Type} [Field K] [Fintype S] {A : S → Type}
    [∀ i, Fintype (A i)] {m d : ℕ} (hm : 0 < m) (hcard : Fintype.card S = 2 * m + 1)
    (T : (∀ i, A i) → K) (hd : 0 < d) (size : ∀ i, Fintype.card (A i) ≤ d) :
    asymptoticRank T ≤ (d : ℝ) ^ ((m : ℝ) + 27 / m) :=
  of_pair_bound (fun p => pair_bound p) hm hcard T hd size

/-- Equal-dimensional version of the universal upper bound. -/
theorem uniform {K : Type} [Field K] {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (T : (Fin (2 * m + 1) → Fin d) → K) :
    asymptoticRank (A := fun _ => Fin d) T ≤ (d : ℝ) ^ ((m : ℝ) + 27 / m) :=
  asymptoticRank_le hm (Fintype.card_fin _) T hd (fun _ => (Fintype.card_fin _).le)

end TruthMines.OddTensorRank
