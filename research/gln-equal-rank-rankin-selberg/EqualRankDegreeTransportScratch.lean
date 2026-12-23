import EqualRankCellSeriesScratch

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open scoped BigOperators

private abbrev chamberWeights (n : ℕ) :=
  Subtype (fun ell : Fin n → ℤ => Antitone ell ∧ ∀ i, 0 ≤ ell i)

/-- Transfer the two square-radius estimates through a degree-preserving
partition parametrization of the actual nonnegative Iwasawa chamber.
Both absolute summability and degreewise summation are supplied. -/
theorem equalRank_chamberSeries_by_degree
    (n : ℕ) {D : ℕ → Type*} [∀ d, Fintype (D d)]
    (e : (Σ d : ℕ, D d) ≃ chamberWeights n)
    (hdegree : ∀ p, (∑ i, (e p).val i) = (p.1 : ℤ))
    (A B : chamberWeights n → ℂ) (t : ℂ) {rx ry : ℝ}
    (hrx : 0 ≤ rx) (hry : 0 ≤ ry) (hrs : rx * ry = ‖t‖ ^ 2)
    (hA : Summable (fun d : ℕ => (∑ i : D d, ‖A (e ⟨d, i⟩)‖ ^ 2) * rx ^ d))
    (hB : Summable (fun d : ℕ => (∑ i : D d, ‖B (e ⟨d, i⟩)‖ ^ 2) * ry ^ d)) :
    (Summable fun ell : chamberWeights n => ‖A ell * B ell * t ^ (∑ i, ell.val i)‖) ∧
      (∑' ell : chamberWeights n, A ell * B ell * t ^ (∑ i, ell.val i)) =
        ∑' d : ℕ, ∑ i : D d, A (e ⟨d, i⟩) * B (e ⟨d, i⟩) * t ^ d := by
  have hDeg := summable_pairDegree_of_squareRadii
    (fun d i => A (e ⟨d, i⟩)) (fun d i => B (e ⟨d, i⟩))
    t hrx hry hrs hA hB
  have hSigma : Summable (fun p : Σ d, D d => ‖A (e p) * B (e p) * t ^ p.1‖) := by
    refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype] using hDeg
  constructor
  · apply e.summable_iff.mp
    change Summable (fun p : Σ d, D d => ‖A (e p) * B (e p) * t ^ (∑ i, (e p).val i)‖)
    simpa only [hdegree, zpow_natCast] using hSigma
  · rw [← e.tsum_eq (fun ell : chamberWeights n => A ell * B ell * t ^ (∑ i, ell.val i))]
    simp_rw [hdegree, zpow_natCast]
    rw [hSigma.of_norm.tsum_sigma]
    simp only [tsum_fintype]

#print axioms equalRank_chamberSeries_by_degree

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
