import TruthMines.Frontier
import TruthMines.RotasBasisConjecture.CommonFlagCirculantBands
import TruthMines.RotasBasisConjecture.Rank5HyperplaneAndChar3

/-!
# Open Frontier Questions for Rota's Basis Conjecture

This module registers the remaining open frontier questions around Rota's Basis Conjecture
(Rota 1989; Huang-Rota 1994), narrowed by the results proved in this package:

* `chan_rank3_rotas_basis` and `circulant_rank3_rectangular_rota` (`Rank3Splice.lean`):
  settles rank-3 matroid Rota's Basis Conjecture and establishes an all-length circulant rank-3
  rectangular Rota decomposition via a pure-kernel verified `2 × 2` local splice.
* `common_flag_rank_increment_le3_rotas_basis` (`CommonFlagCirculantBands.lean`):
  proves Rota's Basis Conjecture for arbitrary matroids equipped with a common flag whose
  successive minor quotients have rank increments `r_s ∈ {1, 2, 3}`, advancing past Ercan's
  rank-increment `≤ 2` barrier (2026, Theorem 28) to cover odd-rank flag types such as `(3, 2)`
  and `(3, 3, 3)`.
* `odd_dim_alternating_coset_annihilator`, `rank3_det_prod_in_colDet_span_iff_char3`, and
  `hyperplane_coatom_zappa_identity` (`HyperplaneCoatomZappa.lean`), together with
  `zat5_eq_neg_576` and `rank5_hyperplane_coatom_unconstrained_5th_basis`
  (`Rank5HyperplaneAndChar3.lean`):
  establishes the universal odd-dimension `((n! / 2)^n)` determinant-product annihilator, the
  exact `ringChar F = 3` rank-3 column-determinant span dichotomy, and the rank-5 hyperplane-coatom
  Rota theorem (`ZAT(5) = -576 ≠ 0`) with an arbitrary 5th basis over every field of
  characteristic `∉ {2, 3}`.
-/

set_option autoImplicit false

namespace TruthMines.RotasBasisConjecture

open Matroid

/-- **General Matroid Rota's Basis Conjecture for Rank `n ≥ 4`**:
Does every matroid `M` and every rank `n ≥ 4` satisfy `MatroidRotasBasisProp M n` (rearranging any
`n` disjoint-indexed bases of size `n` into an `n × n` grid whose columns are also `n` bases)? -/
@[open_question, search_keys "Rota's basis conjecture" "Huang Rota 1994" "disjoint bases matroid" "MatroidRotasBasisProp"]
def GeneralMatroidRotasBasisConjecture : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (M : Matroid ℕ), MatroidRotasBasisProp M n

/-- **Rank-5 Linear Rota's Basis Conjecture Across All Fields**:
Does `LinearRotasBasisProp F 5` hold over every field `F` (in particular in characteristics `0`,
`2`, and `3`, where `5` is not of Glynn's form `p - 1` and `|A_5| = 60` is divisible by both `2`
and `3`)? -/
@[open_question, search_keys "Rota's basis conjecture rank 5" "LinearRotasBasisProp" "Alon Tarsi rank 5" "Glynn 2010 Rota"]
def Rank5LinearRotasBasisConjecture : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)], LinearRotasBasisProp (ZMod p) 5 ∧ LinearRotasBasisProp ℚ 5

/-- **Common-Flag Matroid Rota's Basis Conjecture for Rank Increments `≥ 4`**:
Does the all-length circulant rectangular Rota decomposition `HasCirculantBandDecomposition Q 4 n`
hold for every rank-4 matroid `Q` and every `n : ℕ` (which would extend
`common_flag_rank_increment_le3_rotas_basis` to rank increments `≤ 4`)? -/
@[open_question, search_keys "Rota's basis conjecture common flag" "circulant rectangular Rota" "Ercan 2026 Theorem 28" "arXiv:2612.11136"]
def CirculantRank4BandConjecture : Prop :=
  ∀ (Q : Matroid ℕ) (n : ℕ), HasCirculantBandDecomposition Q 4 n

/-- Specializing `CirculantRank4BandConjecture` to cyclic length `n + 1 = 4` (`n = 3`) yields
rank-4 Matroid Rota's Basis Conjecture for every `M : Matroid ℕ`. -/
theorem circulantRank4BandConjecture_implies_rank4_rotas_basis
    (h4 : CirculantRank4BandConjecture) (M : Matroid ℕ) :
    MatroidRotasBasisProp M 4 := by
  intro B hB
  obtain ⟨π, hπ⟩ := h4 M 3 B hB
  refine ⟨fun i => (cycDiffEquiv i).trans (π i), fun j => ?_⟩
  let e : Equiv.Perm (Fin 4) :=
    { toFun := fun s => cycSub j s.1
      invFun := fun i => cycDiffEquiv i j
      left_inv := fun s => cycDiffEquiv_cycSub j s
      right_inv := fun i => cycSub_of_cycDiffEquiv i j }
  have hfun : (fun i : Fin 4 => B i (((cycDiffEquiv i).trans (π i)) j)) =
      (fun s : Fin 4 => B (cycSub j s.1) (π (cycSub j s.1) s)) ∘ e.symm := by
    funext i
    change B i (π i (cycDiffEquiv i j)) =
      B (cycSub j (cycDiffEquiv i j).1) (π (cycSub j (cycDiffEquiv i j).1) (cycDiffEquiv i j))
    rw [cycSub_of_cycDiffEquiv i j]
  have hrange : Set.range (fun i : Fin 4 => B i (((cycDiffEquiv i).trans (π i)) j)) =
      Set.range (fun s : Fin 4 => B (cycSub j s.1) (π (cycSub j s.1) s)) := by
    rw [hfun]; ext x; simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩, fun ⟨s, hs⟩ => ⟨e s, by simpa using hs⟩⟩
  rw [hrange]
  exact ⟨by rw [hfun]; exact (hπ j).1.comp e.symm.injective, (hπ j).2⟩

end TruthMines.RotasBasisConjecture
