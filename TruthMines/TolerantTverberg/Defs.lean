import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Definitions for Tolerant Tverberg Numbers

This module defines the `tol`-tolerant `parts`-part Tverberg partition property for finite point
configurations in `ℝ^dim`, together with the exact threshold `tolerantTverbergThreshold dim parts tol`
as an `ENat`, and establishes subset monotonicity and the witness-to-threshold lower-bound bridge.
-/

set_option autoImplicit false

namespace TruthMines.TolerantTverberg

/-- A finite point configuration `pts` in `ℝ^dim` admits a `tol`-tolerant `parts`-part Tverberg
partition if there is a `parts`-coloring of `pts` such that after deleting any subset of at most
`tol` points from `pts`, the convex hulls of the surviving color classes still share a common point. -/
def HasTolerantTverbergPartition (dim parts tol : ℕ) (pts : Finset (Fin dim → ℝ)) : Prop :=
  ∃ color : (Fin dim → ℝ) → Fin parts,
    ∀ deleted : Finset (Fin dim → ℝ), deleted ⊆ pts → deleted.card ≤ tol →
      (⋂ part : Fin parts,
        convexHull ℝ
          ((pts.filter fun pt => pt ∉ deleted ∧ color pt = part : Finset (Fin dim → ℝ)) :
            Set (Fin dim → ℝ))).Nonempty

/-- The exact tolerant Tverberg number `N(dim, parts, tol)` as an `ENat`: the least cardinality `n`
such that every `n`-point finite subset of `ℝ^dim` admits a `tol`-tolerant `parts`-part Tverberg
partition. -/
noncomputable def tolerantTverbergThreshold (dim parts tol : ℕ) : ENat :=
  sInf {bound : ENat |
    ∃ cardBound : ℕ, bound = (cardBound : ENat) ∧
      ∀ pts : Finset (Fin dim → ℝ), pts.card = cardBound →
        HasTolerantTverbergPartition dim parts tol pts}

/-- Tolerant Tverberg partitionability is upward-monotone under inclusion of point sets. -/
theorem hasTolerantTverbergPartition_mono {dim parts tol : ℕ}
    {sub pts : Finset (Fin dim → ℝ)} (hSub : sub ⊆ pts)
    (hPart : HasTolerantTverbergPartition dim parts tol sub) :
    HasTolerantTverbergPartition dim parts tol pts := by
  rcases hPart with ⟨color, hColor⟩
  refine ⟨color, fun deleted _ hDelCard => ?_⟩
  let deletedSub : Finset (Fin dim → ℝ) := deleted ∩ sub
  have hDelSub : deletedSub ⊆ sub := Finset.inter_subset_right
  have hDelSubCard : deletedSub.card ≤ tol :=
    (Finset.card_le_card Finset.inter_subset_left).trans hDelCard
  rcases hColor deletedSub hDelSub hDelSubCard with ⟨commonPt, hCommon⟩
  refine ⟨commonPt, Set.mem_iInter.mpr fun part => ?_⟩
  have hMemSub :
      commonPt ∈ convexHull ℝ
        ((sub.filter fun pt => pt ∉ deletedSub ∧ color pt = part : Finset (Fin dim → ℝ)) :
          Set (Fin dim → ℝ)) :=
    Set.mem_iInter.mp hCommon part
  refine convexHull_mono (𝕜 := ℝ) ?_ hMemSub
  intro pt hPt
  simp only [Finset.mem_coe, Finset.mem_filter] at hPt ⊢
  refine ⟨hSub hPt.left, fun hDel => hPt.right.left ?_, hPt.right.right⟩
  exact Finset.mem_inter.mpr ⟨hDel, hPt.left⟩

/-- A single `witnessCard`-point configuration failing `HasTolerantTverbergPartition` forces any
universal partition threshold `targetCard` to satisfy `witnessCard + 1 ≤ targetCard`. -/
theorem card_gt_of_no_tolerant_tverberg_partition {dim parts tol witnessCard targetCard : ℕ}
    (hWitness : ∃ pts : Finset (Fin dim → ℝ),
      pts.card = witnessCard ∧ ¬ HasTolerantTverbergPartition dim parts tol pts)
    (hAll : ∀ pts : Finset (Fin dim → ℝ),
      pts.card = targetCard → HasTolerantTverbergPartition dim parts tol pts) :
    witnessCard + 1 ≤ targetCard := by
  rcases hWitness with ⟨pts, hCard, hNoPart⟩
  by_contra hLt
  have hLe : targetCard ≤ pts.card := by omega
  rcases Finset.exists_subset_card_eq hLe with ⟨sub, hSub, hSubCard⟩
  exact hNoPart (hasTolerantTverbergPartition_mono hSub (hAll sub hSubCard))

/-- A `witnessCard`-point counterexample certifies `witnessCard + 1 ≤ tolerantTverbergThreshold`. -/
theorem tolerantTverbergThreshold_ge_of_witness {dim parts tol witnessCard : ℕ}
    (hWitness : ∃ pts : Finset (Fin dim → ℝ),
      pts.card = witnessCard ∧ ¬ HasTolerantTverbergPartition dim parts tol pts) :
    ((witnessCard + 1 : ℕ) : ENat) ≤ tolerantTverbergThreshold dim parts tol := by
  refine le_sInf fun bound hBound => ?_
  rcases hBound with ⟨cardBound, rfl, hAll⟩
  exact Nat.cast_le.mpr (card_gt_of_no_tolerant_tverberg_partition hWitness hAll)

end TruthMines.TolerantTverberg
