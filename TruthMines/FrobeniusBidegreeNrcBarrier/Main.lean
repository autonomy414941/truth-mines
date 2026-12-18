import TruthMines.FrobeniusBidegreeNrcBarrier.SqFree
import TruthMines.FrobeniusBidegreeNrcBarrier.TruncatedDerivation
import TruthMines.FrobeniusBidegreeNrcBarrier.DeterminantIdentity
import TruthMines.FrobeniusBidegreeNrcBarrier.RootBounds
import TruthMines.FrobeniusBidegreeNrcBarrier.ChowdhuryBarrier

/-!
# Frobenius-Bidegree Determinant Identity and Odd-Characteristic NRC Barrier

Root entry point for the `TruthMines.FrobeniusBidegreeNrcBarrier` package.

Headline results:
- `det_frobeniusBidegree_hom` (`DeterminantIdentity.lean`):
  universal homogeneous Frobenius-bidegree determinant identity over any commutative ring of odd
  prime characteristic `p`.
- `exists_nonzero_cauchyCoeff_of_card_ge_general` (`RootBounds.lean`):
  general-field root bound `|D| ≥ (p - 1)(e + 1) + e`.
- `exists_nonzero_cauchyCoeff_of_card_ge_frobeniusTwist` (`RootBounds.lean`):
  finite-field Frobenius-twist root bound `|D| ≥ (p - 2) * p^(h - 1) + e + 1` for `e < p^(h - 1)`.
- `cauchyCoeff_eq_zero_of_ge_q_div_p` (`RootBounds.lean`):
  degenerate-regime vanishing for `e ≥ p^(h - 1)`.
- `exists_trace_product_zero_locus`, `trace_product_zero_locus_F125`, and
  `trace_product_zero_locus_F343` (`RootBounds.lean`):
  sharp `p ≥ 5` trace-product rank drop (`r * p^(h - 1) + 1` projectively distinct points on which
  every `(p - 1)(e + 1)`-subset has `cauchyCoeff = 0`).
- `no_unit_in_colSpace_general`, `no_unit_in_colSpace_frobeniusTwist`, and
  `no_unit_in_colSpace_char_three_all_open` (`ChowdhuryBarrier.lean`):
  unconditional elimination of Chowdhury's weight-one subarc criterion `W(G)` on normal rational
  curve arcs, including ALL open dimensions `k ≥ 3^(h - 1) + 3` over EVERY field `𝔽_{3^h}` (`h ≥ 2`).
-/

namespace TruthMines.FrobeniusBidegreeNrcBarrier

open scoped Matrix

/-- Headline entry point: universal homogeneous Frobenius-bidegree determinant identity over any
commutative ring of odd prime characteristic `p`. -/
theorem frobenius_bidegree_determinant_identity {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hp2 : p ≠ 2) (e : ℕ)
    (x y : Fin ((p - 1) * (e + 1)) → R) :
    (frobeniusBidegreeMatrix p e x y).det =
      (-1 : R) ^ (e + 1) *
        (∏ i : Fin ((p - 1) * (e + 1)), ∏ j ∈ Finset.Ioi i, (x j * y i - x i * y j)) *
        cauchyCoeffFull p e x y :=
  det_frobeniusBidegree_hom p hp2 e x y

/-- Headline entry point: complete characteristic-3 elimination of Chowdhury's weight-one subarc
criterion `W(G)` across every open dimension `k ≥ 3^(h - 1) + 3` over every field `𝔽_{3^h}`
(`h ≥ 2`). -/
theorem frobenius_bidegree_char_three_all_open_barrier {F : Type*} [Field F] [Fintype F]
    [CharP F 3] {m : ℕ} (h k e : ℕ) (hq : Fintype.card F = 3 ^ h) (hh : 2 ≤ h)
    (hk : 3 ^ (h - 1) + 3 ≤ k) (hm : m = 2 * k - 3 + e)
    (x y : Fin m → F) (hPD : ProjDistinct x y Finset.univ)
    (C₀ : ChowdhuryRow m (k - 1)) :
    ¬ ∃ α : ChowdhuryCol m (k - 1) e → F,
      chowdhuryMatrix (k - 1) e x y *ᵥ α = Pi.single C₀ 1 :=
  no_unit_in_colSpace_char_three_all_open h k e hq hh hk hm x y hPD C₀

end TruthMines.FrobeniusBidegreeNrcBarrier
