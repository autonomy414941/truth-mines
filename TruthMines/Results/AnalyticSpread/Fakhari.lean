module

public import TruthMines.Results.AnalyticSpread.Decomposition

/-!
# Seyed Fakhari's Conjecture 2.6 on Stanley depth and analytic spread

For every nonempty finite family of monomial generators, take the
lattice points of the Newton polyhedron (integral closure). The depths
of the resulting Stanley decompositions for the ideal and its quotient
are at least n - ℓ + 1 and n - ℓ respectively, with ℓ computed by
the compact face formula.
-/

@[expose] public section

namespace TruthMines.Results.AnalyticSpread

/-- Both bounds simultaneously, in the fine multigrading. -/
theorem fakhari_proof {W : Type} [Fintype W] (G : Finset (W → ℕ)) (hG : G.Nonempty) :
    (∃ P, Decomposes (integralClosure G) P ∧
      ∀ p ∈ P, Fintype.card W + 1 ≤ p.free.card + spread G) ∧
    (∃ Q, Decomposes (integralClosure G)ᶜ Q ∧
      ∀ q ∈ Q, Fintype.card W ≤ q.free.card + spread G) := by
  obtain ⟨δ, hd⟩ := perturb G
  have hn (x : W → ℕ) : 0 ≤ point x + δ :=
    fun i => add_nonneg (Nat.cast_nonneg _) (hd.positive i).le
  choose p hp using fun x => exists_best hG (hn x)
  have he (x) : (p x).1 = 0 ↔ x ∈ integralClosure G :=
    (hp x).zero_iff.trans (hd.stable x)
  constructor
  · exact decompose hd hp (integralClosure G)
      (fun x hx y h => (he y).mp (h.symm.trans ((he x).mpr hx))) false
      (fun x hx _ => (he x).mpr hx)
  obtain ⟨Q, hQ, hh⟩ := decompose hd hp (integralClosure G)ᶜ
    (fun x hx y h hy => hx ((he x).mp (h.trans ((he y).mpr hy)))) true
    (fun _ _ h => Bool.noConfusion h)
  exact ⟨Q, hQ, fun q h => Nat.le_of_succ_le_succ (hh q h)⟩

end TruthMines.Results.AnalyticSpread
