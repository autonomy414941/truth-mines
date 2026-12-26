module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Statements for Partial Petrial Counterexamples and Schur-Complement Corank Preservation

Defines rooted binary trees, path extensions, the two-state GF(2) corank recurrence `corankCoeff`,
and the explicit subcubic counterexample families `witness` (order `33 + n`) and
`symmetricWitness` (order `31 + n`), together with the non-log-concavity and Schur-complement
corank-preservation claims.
-/

@[expose] public section

open Matrix

namespace TruthMines.Results.PartialPetrial

inductive BinaryTree where
  | leaf
  | unary (child : BinaryTree)
  | fork (left right : BinaryTree)

namespace BinaryTree

def order : BinaryTree → ℕ
  | .leaf => 1
  | .unary t => t.order + 1
  | .fork t u => t.order + u.order + 1

def extend : ℕ → BinaryTree → BinaryTree
  | 0, t => t
  | n + 1, t => extend n (.unary t)

end BinaryTree

open TruthMines.Results.PartialPetrial.BinaryTree

def coeff (p : List ℕ) (k : ℕ) : ℕ := p[k]?.getD 0

def add : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def scale (a : ℕ) (p : List ℕ) : List ℕ := p.map (a * ·)

def mul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

/-- The first polynomial counts perturbations whose kernel vanishes at the root.
The second counts the other perturbations with one fewer power of the variable. -/
def states : BinaryTree → List ℕ × List ℕ
  | .leaf => ([1], [1])
  | .unary t =>
    let (n, h) := states t
    (add n (scale 2 h), n)
  | .fork t u =>
    let (n, h) := states t
    let (m, j) := states u
    let inactive := mul n m
    let active := add (add (mul n j) (mul h m)) (0 :: mul h j)
    (add inactive (scale 2 active), inactive)

/-- Coefficient of corank `k` as computed by the two-state recurrence. -/
def corankCoeff (t : BinaryTree) (k : ℕ) : ℕ :=
  let (n, h) := states t
  coeff (add n (0 :: h)) k

def edge : BinaryTree := .unary .leaf

/-- AFTD's tree after deleting vertices 26, 27, and 33, then rooting at 19.
The root is attached by a single edge to this 32-vertex tree. -/
def witnessWithoutLeaf : BinaryTree :=
  let at0 := fork (fork (fork edge edge) leaf) edge
  let at4 := fork edge (fork (fork edge edge) leaf)
  let at6 := fork leaf (fork edge leaf)
  let at2 := fork (fork at0 at4) at6
  fork (fork at2 leaf) leaf

def witness : BinaryTree := .unary witnessWithoutLeaf

def symmetricBranch : BinaryTree := fork edge (fork leaf (fork edge edge))

def symmetricWitnessWithoutLeaf : BinaryTree :=
  unary (fork edge (fork leaf (fork edge (fork symmetricBranch symmetricBranch))))

/-- Three identical ten-vertex branches joined at a center, rooted at a terminal leaf. -/
def symmetricWitness : BinaryTree := unary symmetricWitnessWithoutLeaf

/-! ## Claims -/

def Claim.witness_extension_order : Prop :=
  ∀ n : ℕ, (extend n witness).order = 33 + n

def Claim.witness_extension_not_log_concave : Prop :=
  ∀ n : ℕ,
    corankCoeff (extend n witness) 7 ^ 2 <
      corankCoeff (extend n witness) 6 * corankCoeff (extend n witness) 8

def Claim.symmetric_witness_extension_order : Prop :=
  ∀ n : ℕ, (extend n symmetricWitness).order = 31 + n

def Claim.symmetric_witness_extension_not_log_concave : Prop :=
  ∀ n : ℕ,
    corankCoeff (extend n symmetricWitness) 6 ^ 2 <
      corankCoeff (extend n symmetricWitness) 5 * corankCoeff (extend n symmetricWitness) 7

/-- The corank of a square block matrix equals that of its Schur complement. -/
def Claim.corank_fromBlocks.{u_1, u_2, u_3} : Prop :=
  ∀ {K : Type u_1} {m : Type u_2} {n : Type u_3} [Field K] [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) [Invertible A],
    Fintype.card (m ⊕ n) - (fromBlocks A B C D).rank =
      Fintype.card n - (D - C * ⅟ A * B).rank

/-- A subdivision vertex with diagonal one can be eliminated, toggling diagonals and the edge
between its two neighbors. -/
def Claim.corank_subdivision_1.{u} : Prop :=
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (D : Matrix n n (ZMod 2)) (u b : n),
    let e (v : n) : n → ZMod 2 := Pi.single v 1
    let B : Matrix (Fin 1) n (ZMod 2) := Matrix.of ![e u + e b]
    Fintype.card (Fin 1 ⊕ n) - (fromBlocks 1 B Bᵀ D).rank =
      Fintype.card n - (D + Matrix.of (fun i j =>
        (e u i + e b i) * (e u j + e b j))).rank

/-- With diagonal zero at the first of two subdivision vertices, eliminating both toggles the edge
between the outer neighbors and adds the second removed diagonal to the first outer neighbor. -/
def Claim.corank_subdivision_2.{u} : Prop :=
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (D : Matrix n n (ZMod 2))
    (u c : n) (d : ZMod 2),
    let e (v : n) : n → ZMod 2 := Pi.single v 1
    let B : Matrix (Fin 2) n (ZMod 2) := Matrix.of ![e u, e c]
    Fintype.card (Fin 2 ⊕ n) - (fromBlocks !![0, 1; 1, d] B Bᵀ D).rank =
      Fintype.card n - (D + Matrix.of (fun i j =>
        d * e u i * e u j + e c i * e u j + e u i * e c j)).rank

end TruthMines.Results.PartialPetrial
