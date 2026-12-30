module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

/-! # Tolerant partitions of finite point sets and their exact thresholds -/

@[expose] public section

namespace TruthMines.Core.Geometry.TolerantTverberg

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

/-- A partition theorem for every configuration of size `n` bounds the threshold above. -/
theorem tolerantTverbergThreshold_le_of_forall {dim parts tol n : ℕ}
    (h : ∀ pts : Finset (Fin dim → ℝ), pts.card = n →
      HasTolerantTverbergPartition dim parts tol pts) :
    tolerantTverbergThreshold dim parts tol ≤ (n : ENat) :=
  sInf_le ⟨n, rfl, h⟩

end TruthMines.Core.Geometry.TolerantTverberg
