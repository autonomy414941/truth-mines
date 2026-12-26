module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Lattice.Nat

/-!
# Statement: Optimal unlabeled compression after joining with a full cube

Specification for `ucs_cubeJoin` and `exists_cube_exact`, answering the last
open question of Pálvölgyi and Tardos, *Unlabeled Compression Schemes Exceeding
the VC-dimension* (arXiv:1811.12471, p. 8).
-/

@[expose] public section

namespace TruthMines.Results.CubeJoin

open Finset

/-- At every sample domain S the encoder sees just S and the observed
positives. The decoder sees only the retained subset of S. It can output
any binary function and must agree throughout S. -/
def Compressible {X : Type*} [DecidableEq X] (F : Finset (Finset X)) (n : ℕ) : Prop :=
  ∃ (encode : Finset X → Finset X → Finset X) (decode : Finset X → Finset X),
    ∀ (S : Finset X), ∀ f ∈ F,
      let t := encode S (S ∩ f)
      t ⊆ S ∧ t.card ≤ n ∧ S ∩ decode t = S ∩ f

/-- Least possible worst-case number of retained sites, without labels
or auxiliary information. -/
noncomputable def ucs {X : Type*} [DecidableEq X] (F : Finset (Finset X)) : ℕ :=
  sInf {n | Compressible F n}

/-- Disjoint join with all binary functions on Y. Only the left
restriction of a row is constrained. -/
def cubeJoin {X : Type*} [Fintype X] [DecidableEq X] (F : Finset (Finset X))
    (Y : Type*) [Fintype Y] [DecidableEq Y] :
    Finset (Finset (X ⊕ Y)) :=
  univ.filter (fun f => f.toLeft ∈ F)

/-- Every nonempty binary class on m sites admits an optimal unlabeled
compression scheme after joining with a full k-cube, for every k ≥ 5m. -/
def Claim.ucs_cubeJoin.{u, v} : Prop :=
  ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Finset (Finset X)}, F.Nonempty → 5 * Fintype.card X ≤ Fintype.card Y →
      ucs (cubeJoin F Y) = F.vcDim + Fintype.card Y

/-- The existential form asked by Pálvölgyi and Tardos. This includes
the empty class with the convention that its VC dimension is zero. -/
def Claim.exists_cube_exact.{u} : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X] (F : Finset (Finset X)),
    ∃ k : ℕ, ucs (cubeJoin F (Fin k)) = F.vcDim + k

end TruthMines.Results.CubeJoin
