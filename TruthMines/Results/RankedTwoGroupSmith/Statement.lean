module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Ranked elementary divisors over elementary abelian two-groups

A recursive binary quotient of an actual weighted Cayley multigraph
gives every two-primary elementary divisor of its Laplacian. Competing
minimum weight valuations are allowed to cancel after projection, under
an explicit parity condition and divisibility of the merged weights.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical BigOperators

/-- The elementary abelian group of rank `g`, with its natural binary
vector-space structure. -/
abbrev Group (g : ℕ) := Fin g → ZMod 2

/-- The coefficient group ring modulo `2^(n+1)`. -/
abbrev RingAt (n : ℕ) (G : Type*) [AddMonoid G] :=
  AddMonoidAlgebra (ZMod (2 ^ (n + 1))) G

/-- The group-ring augmentation, followed by reduction modulo two. -/
def residualAugmentation (n : ℕ) (G : Type*) [AddMonoid G] :
    RingAt n G →+* ZMod 2 :=
  (ZMod.castHom (by exact dvd_pow_self 2 (Nat.succ_ne_zero n)) (ZMod 2)).comp
    (AddMonoidAlgebra.lift (ZMod (2 ^ (n + 1))) (ZMod (2 ^ (n + 1))) G
      (1 : Multiplicative G →* ZMod (2 ^ (n + 1)))).toRingHom

/-- Difference of a group element and the identity in the group ring. -/
def difference (n : ℕ) {G : Type*} [AddMonoid G] (v : G) : RingAt n G :=
  AddMonoidAlgebra.single v 1 - 1

/-- The actual additive cokernel cardinality of a square matrix. -/
def matrixCokernelCard {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) : ℕ :=
  Nat.card ((ι → R) ⧸ A.mulVecLin.toAddMonoidHom.range)

/-- Weight on a quotient direction after the two preimages are merged.
The zero direction is discarded, since its loops cancel in the Laplacian. -/
def aggregateWeights {g : ℕ} (w : Group (g+1) → ℕ) (y : Group g) : ℕ :=
  if y = 0 then 0 else w (Fin.cons 0 y) + w (Fin.cons 1 y)

/-- A recursive quotient flag with a genuine binary pivot. Before
reduction modulo any power of two the weights factor as 2^a times
nonnegative integer weights b. The odd first-coordinate sum gives
an invertible second outer coordinate. The projected aggregate is
twice a nonnegative integer weight function. In particular several
directions of the same lowest valuation are permitted. -/
def PivotChain : (g : ℕ) → (Group g → ℕ) → (Fin g → ℕ) → Prop
  | 0, _, _ => True
  | g+1, w, a =>
      ∃ (b : Group (g+1) → ℕ) (d : Group g → ℕ),
        (∀ v, w v = 2^a 0 * b v) ∧
        Odd (∑ y : Group g, b (Fin.cons 1 y)) ∧
        (∀ y, aggregateWeights b y = 2*d y) ∧
        PivotChain g (aggregateWeights w) (Fin.tail a)

/-- The actual vertex-indexed Cayley Laplacian with parallel edges.
The direction zero contributes a loop to both terms, hence cancels. -/
def aggregateCayleyLaplacian (g n : ℕ) (w : Group g → ℕ) :
    Matrix (Group g) (Group g) (ZMod (2 ^ (n+1))) :=
  fun x y => (if x = y then ∑ v : Group g, (w v : ZMod (2^(n+1))) else 0) -
    ∑ v : Group g, if x + v = y then (w v : ZMod (2^(n+1))) else 0

/-- Complete truncated two-primary Smith profile. One free factor
contributes n+1. At stage i the new elementary divisors all have
exponent a_i+i, and there are 2^(g-i-1) of them. -/
def aggregateProfile (g n k : ℕ) (a : Fin g → ℕ) : ℕ :=
  n+1 + ∑ i : Fin g, 2^(g-i.val-1)*min (n+1) (k+a i+i.val)

/-- The Smith profile holds for every positive precision and every
linear quotient flag satisfying the explicit aggregate-pivot condition.
The flag is supplied as an arbitrary ordered binary change of coordinates. -/
def Claim.ranked_cayley_laplacian : Prop :=
  ∀ (g n : ℕ) (w : Group g → ℕ) (a : Fin g → ℕ)
    (e : Group g ≃ₗ[ZMod 2] Group g),
    PivotChain g (w ∘ e.symm) a →
    matrixCokernelCard (aggregateCayleyLaplacian g n w) =
      2^aggregateProfile g n 0 a

end TruthMines.Results.RankedTwoGroupSmith
