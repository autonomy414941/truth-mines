module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Statement Definitions: Valiant's Matrix Rigidity and Ternary Walsh–Hadamard Rigidity

Self-contained public definitions for matrix rigidity, acyclic linear circuits, the Boolean
hypercube Walsh–Hadamard transform, Hermitian inner products, and ternary signed-column phase
probes.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix

namespace TruthMines.Results.ValiantMatrixRigidity

/-- Hamming distance (number of differing entries) between matrices `M` and `L`. -/
def matrixMismatchCard {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq R]
    (M L : Matrix I J R) : ℕ :=
  ((Finset.univ : Finset (I × J)).filter (fun p => M p.1 p.2 ≠ L p.1 p.2)).card

/-- Row-wise sparsity bound: every row of `S` has at most `s` nonzero entries. -/
def HasRowSparsityLe {I J R : Type*} [Fintype J] [Zero R] [DecidableEq R]
    (s : ℕ) (S : Matrix I J R) : Prop :=
  ∀ i : I, ((Finset.univ : Finset J).filter (fun j => S i j ≠ 0)).card ≤ s

/-- Attainable mismatch counts between `M` and matrices of rank at most `r`. -/
def matrixRigiditySet {I J F : Type*} [Fintype I] [Fintype J] [Field F] [DecidableEq F]
    (M : Matrix I J F) (r : ℕ) : Set ℕ :=
  { k : ℕ | ∃ L : Matrix I J F, L.rank ≤ r ∧ matrixMismatchCard M L = k }

/-- Canonical matrix rigidity `R_M^F(r)`: minimum number of entries of `M` that must be modified
to drop its rank over `F` to at most `r`. -/
noncomputable def matrixRigidity {I J F : Type*} [Fintype I] [Fintype J] [Field F]
    [DecidableEq F] (M : Matrix I J F) (r : ℕ) : ℕ :=
  sInf (matrixRigiditySet M r)

/-- A topologically ordered acyclic linear circuit over `F` with `inDim` inputs,
`gateDim` internal linear gates, and `outDim` designated output gates. -/
structure AcyclicLinearCircuit (F : Type*) [Field F] (inDim outDim gateDim : ℕ) where
  inputWeight : Fin gateDim → Fin inDim → F
  gateWeight : Fin gateDim → Fin gateDim → F
  acyclic : ∀ u v : Fin gateDim, u.val ≤ v.val → gateWeight u v = 0
  outputGate : Fin outDim → Fin gateDim

namespace AcyclicLinearCircuit

variable {F : Type*} [Field F] {inDim outDim gateDim : ℕ}

/-- Total fan-in (nonzero input wires plus nonzero gate-to-gate wires) entering gate `u`. -/
def fanInAt [DecidableEq F] (C : AcyclicLinearCircuit F inDim outDim gateDim)
    (u : Fin gateDim) : ℕ :=
  ((Finset.univ : Finset (Fin inDim)).filter (fun j => C.inputWeight u j ≠ 0)).card +
    ((Finset.univ : Finset (Fin gateDim)).filter (fun v => C.gateWeight u v ≠ 0)).card

/-- Uniform fan-in bound `Δ` across all gates of `C`. -/
def HasFanInLe [DecidableEq F] (C : AcyclicLinearCircuit F inDim outDim gateDim) (Δ : ℕ) : Prop :=
  ∀ u : Fin gateDim, C.fanInAt u ≤ Δ

/-- Set of active internal gate-to-gate wires `(u, v)` (`gateWeight u v ≠ 0`). -/
def activeWires [DecidableEq F] (C : AcyclicLinearCircuit F inDim outDim gateDim) :
    Finset (Fin gateDim × Fin gateDim) :=
  (Finset.univ : Finset (Fin gateDim × Fin gateDim)).filter
    (fun e => C.gateWeight e.1 e.2 ≠ 0)

/-- Number of active internal gate-to-gate wires in `C`. -/
def wireCount [DecidableEq F] (C : AcyclicLinearCircuit F inDim outDim gateDim) : ℕ :=
  C.activeWires.card

/-- Step-`t` unfolded gate-to-input matrix of `C`. -/
def evalStep (C : AcyclicLinearCircuit F inDim outDim gateDim) :
    ℕ → Matrix (Fin gateDim) (Fin inDim) F
  | 0 => 0
  | t + 1 => Matrix.of (fun u j =>
      C.inputWeight u j + ∑ v : Fin gateDim, C.gateWeight u v * evalStep C t v j)

/-- Full gate-to-input matrix computed by `C`. -/
def gateMatrix (C : AcyclicLinearCircuit F inDim outDim gateDim) :
    Matrix (Fin gateDim) (Fin inDim) F :=
  C.evalStep gateDim

/-- Output-to-input linear transformation matrix computed by `C`. -/
def circuitMatrix (C : AcyclicLinearCircuit F inDim outDim gateDim) :
    Matrix (Fin outDim) (Fin inDim) F :=
  Matrix.of (fun i j => C.gateMatrix (C.outputGate i) j)

/-- Strict topological depth labeling of range `D`: every active wire `(u, v)` strictly lowers
the depth label (`level v < level u < D`). -/
def HasDepthLabeling (C : AcyclicLinearCircuit F inDim outDim gateDim)
    (D : ℕ) (level : Fin gateDim → ℕ) : Prop :=
  (∀ u : Fin gateDim, level u < D) ∧
    (∀ u v : Fin gateDim, C.gateWeight u v ≠ 0 → level v < level u)

end AcyclicLinearCircuit

/-- The `n`-dimensional Boolean hypercube `{false, true} ^ n` of cardinality `2 ^ n`. -/
abbrev BoolCube (n : ℕ) : Type := Fin n → Bool

/-- Coordinate support `{i : Fin n | x i = true}` of a Boolean vector `x`. -/
def boolSupport {n : ℕ} (x : BoolCube n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => x i = true)

/-- Coordinate intersection count `|x ∧ y| = |{i : Fin n | x i = true ∧ y i = true}|`. -/
def hammingOverlap {n : ℕ} (x y : BoolCube n) : ℕ :=
  (boolSupport x ∩ boolSupport y).card

/-- The `2 ^ n × 2 ^ n` Walsh–Hadamard matrix `H_n[x, y] = (-1) ^ |x ∧ y|` over any ring `R`. -/
def walshHadamard (R : Type*) [Ring R] (n : ℕ) : Matrix (BoolCube n) (BoolCube n) R :=
  Matrix.of (fun x y => (-1 : R) ^ hammingOverlap x y)

/-- Explicit complex conjugation `(x, y) ↦ (x, -y)`. -/
def cConj (z : ℂ) : ℂ :=
  ⟨z.re, -z.im⟩

/-- Squared Euclidean modulus `|z| ^ 2 = z.re ^ 2 + z.im ^ 2`. -/
def cSq (z : ℂ) : ℝ :=
  z.re * z.re + z.im * z.im

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑ x, conj(u x) * v x` on a finite domain `D`. -/
def cInner {D : Type*} [Fintype D] (u v : D → ℂ) : ℂ :=
  ∑ x : D, cConj (u x) * v x

/-- `𝔽₂`-linear combination `∑_{j : u j = true} ys j` of a `k`-tuple `ys : Fin k → BoolCube n`. -/
def tupleSpanVec {n k : ℕ} (ys : Fin k → BoolCube n) (u : BoolCube k) : BoolCube n :=
  fun i => decide (((Finset.univ : Finset (Fin k)).filter (fun j => u j && ys j i)).card % 2 = 1)

/-- `𝔽₂`-linear span of `ys : Fin k → BoolCube n` inside `BoolCube n`. -/
def tupleSpanFinset {n k : ℕ} (ys : Fin k → BoolCube n) : Finset (BoolCube n) :=
  (Finset.univ : Finset (BoolCube k)).image (tupleSpanVec ys)

/-- Ordered `𝔽₂`-linearly independent `k`-tuples in `BoolCube n` (characterized decidably by
`(tupleSpanFinset ys).card = 2 ^ k`). -/
def indepCubeTuples (n k : ℕ) : Finset (Fin k → BoolCube n) :=
  (Finset.univ : Finset (Fin k → BoolCube n)).filter
    (fun ys => (tupleSpanFinset ys).card = 2 ^ k)

/-- Canonical primitive cube-root-of-unity phase `ω ^ a ∈ ℂ` for `a : ZMod 3`. -/
noncomputable def ternaryPhase (a : ZMod 3) : ℂ :=
  if a = 0 then ⟨1, 0⟩
  else if a = 1 then ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩
  else ⟨-(1 : ℝ) / 2, -Real.sqrt 3 / 2⟩

/-- Sign embedding `Bool → {+1, -1} ⊆ ZMod 3` (`false ↦ +1`, `true ↦ -1`). -/
def ternarySign (b : Bool) : ZMod 3 :=
  if b then -1 else 1

/-- Domain `Ω = indepCubeTuples n k × BoolCube k` of ordered linearly independent `k`-tuples of
columns together with `k` independent `{±1}` signs. -/
def probeDomain (n k : ℕ) : Finset ((Fin k → BoolCube n) × BoolCube k) :=
  indepCubeTuples n k ×ˢ (Finset.univ : Finset (BoolCube k))

/-- Signed `k`-sparse probe vector `a_{(ys, eps)} = ∑_{j < k} ε_j e_{ys j} ∈ (ZMod 3)^{BoolCube n}`. -/
def probeVec {n k : ℕ} (ys : Fin k → BoolCube n) (eps : BoolCube k) : BoolCube n → ZMod 3 :=
  fun y => ∑ j : Fin k, if y = ys j then ternarySign (eps j) else 0

/-- Normalized complex phase encoding `enc(v)_x = 2 ^ (-n / 2) * ω ^ {v x}` in `ℂ^{BoolCube n}`. -/
noncomputable def phaseEncode {n : ℕ} (v : BoolCube n → ZMod 3) : BoolCube n → ℂ :=
  fun x => ⟨1 / Real.sqrt ((2 : ℝ) ^ n), 0⟩ * ternaryPhase (v x)

end TruthMines.Results.ValiantMatrixRigidity
