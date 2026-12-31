module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TruthMines.Core.LinearAlgebra.PauliOperators
public import TruthMines.Core.LinearAlgebra.Unitary

/-!
# Statements for Superdiffusive Spin Transport in the Infinite XXX Heisenberg Chain

Declares the finite-chain Pauli operators (`Axis`, `pauli`, `Chain`, `word`, `spin`),
the open-chain XXX Heisenberg generator (`bond`, `generator`) and Heisenberg time evolution
(`flow`), the infinite-temperature two-point function (`corr`, `bulk`, `shell`), the positive
second moment (`positiveMoment`), and `Claim.superdiffusive_moment`.
-/

@[expose] public noncomputable section

open Matrix Finset Complex Filter NormedSpace TruthMines.Core
open TruthMines.Core.LinearAlgebra

namespace TruthMines.Results.SpinTransport

abbrev Op (ι : Type*) := Matrix ι ι ℂ

def pair {ι : Type*} [Fintype ι] (A B : Op ι) : ℝ :=
  (hsInner A B).re / Fintype.card ι

inductive Axis where
  | x | y | z
  deriving DecidableEq

def pauli : Axis → Op (Fin 2)
  | .x => Core.LinearAlgebra.pauliMatrix 1
  | .y => Core.LinearAlgebra.pauliMatrix 2
  | .z => Core.LinearAlgebra.pauliMatrix 3

abbrev Chain (n : ℕ) := Op (Fin n → Fin 2)

def word (n : ℕ) (f : ℕ → Op (Fin 2)) : Chain n :=
  Matrix.of fun s t => ∏ i : Fin n, f i (s i) (t i)

def letter (a : Axis) (i j : ℕ) : Op (Fin 2) := if j = i then pauli a else 1

def spin (n : ℕ) (a : Axis) (i : ℕ) : Chain n := word n (letter a i)

def flow {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Op ι) (t : ℝ) (A : Op ι) :=
  exp (t • G) * A * exp (t • -G)

def bond (n i : ℕ) : Chain n :=
  (I / 2) • (spin n .x i * spin n .x (i + 1) + spin n .y i * spin n .y (i + 1) +
    spin n .z i * spin n .z (i + 1))

/-- The skew-adjoint generator `iH` for the open chain. -/
def generator (n : ℕ) := ∑ i ∈ range (n - 1), bond n i

/-- Two-point function of the finite open chain with Pauli normalization. -/
def corr (n : ℕ) (a : Axis) (t : ℝ) (i j : ℕ) :=
  pair (flow (generator n) t (spin n a i)) (spin n a j)

/-- Infinite-chain two-point function in the thermodynamic limit. -/
def bulk (t : ℝ) (i j : ℕ) :=
  limUnder atTop (fun N : ℕ => corr (3 * N) .z t (N + i) (N + j))

/-- Sum of the correlations at opposite displacements, counting zero once. -/
def shell (t : ℝ) (d : ℕ) :=
  if d = 0 then bulk t 0 0 else bulk t d 0 + bulk t 0 d

/-- The symmetrized correlation is summed over nonnegative distances.
Take its positive part after combining the two directions. -/
def positiveMoment (t : ℝ) :=
  ∑' d : ℕ, (d : ℝ) ^ 2 * max (shell t d) 0

/-- At every large scale `r`, a dyadic time `t = 2^j` in `(2^r, 2^(10r)]` has
positive second moment at least `t * 2^(2r) / (2^50 r²)`. -/
def Claim.superdiffusive_moment : Prop :=
  ∀ {r : ℕ}, 100 ≤ r →
    ∃ j : ℕ, r < j ∧ j ≤ 10 * r ∧
      (2 ^ r : ℝ) ^ 2 * 2 ^ j ≤ 2 ^ 50 * (r : ℝ) ^ 2 * positiveMoment (2 ^ j)

end TruthMines.Results.SpinTransport
