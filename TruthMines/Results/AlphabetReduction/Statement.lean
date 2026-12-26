module

public import TruthMines.Core.InformationTheory.Quantum.Holevo

/-! Two amplified predicates and a physical alphabet reduction by assignment testing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AlphabetReduction

open Finset Matrix TruthMines.Core TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Quantum
open scoped Classical MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

abbrev Word (N : ℕ) := Fin N → Bool

/-- The endpoints of the marker path are pinned. The other registers
are the active mask and the requested signs. -/
structure Query (N : ℕ) where
  active : Word N
  sign : Word N
  flag : Word (N+1)
  start : flag 0 = true
  stop : flag (Fin.last N) = false

variable {N : ℕ}

/-- One layer. Its accepting projector is diagonal on query and data.
The elementary tests have disjoint supports within each layer. -/
def Pass (x : Query N) (b : Bool) (z : Word N) : Prop :=
  ∀ i, let f := x.flag (if b then i.succ else i.castSucc)
       if x.active i then z i = xor (x.sign i) f else f = false

/-- Zero energy on this one layer, allowing coherent superpositions
on all data strings compatible with the query. -/
def Satisfies (x : Query N) (b : Bool) (ξ : Word N → ℂ) : Prop :=
  (∑ z, ‖ξ z‖ ^ 2) = 1 ∧ ∀ z, ξ z ≠ 0 → Pass x b z

variable {A B Q E R D T : Type}
  [Fintype A] [Fintype B] [Fintype Q] [Fintype E] [Fintype R] [Fintype D] [Fintype T]

/-- Coefficient matrix of a bipartite pure state on A and B. -/
def UnitState (ψ : Matrix A B ℂ) : Prop := (ψᴴ * ψ).trace = 1

/-- Fixed encoding of data D into A, with a local share of an arbitrary
pure resource of Schmidt amplitudes s. A trivial R allows product encoding. -/
structure Code (D A R : Type) [Fintype D] [Fintype A] [Fintype R] where
  V : Matrix A (D × R) ℂ
  iso : Vᴴ * V = 1
  s : R → ℝ
  pos : ∀ r, 0 < s r
  unit : ∑ r, s r ^ 2 = 1

/-- Encoding of a basis vector. W outputs all other registers, including
the query and both private proofs. It may depend on the query and on both
satisfying inputs. -/
def Code.basis (C : Code D A R) (W : Matrix B R ℂ) (x : D) : Matrix A B ℂ :=
  (C.V.submatrix id (fun r => (x,r)) * diagonal (fun r => (C.s r : ℂ))) * Wᵀ

def Code.encode (C : Code D A R) (W : Matrix B R ℂ) (ξ : D → ℂ) : Matrix A B ℂ :=
  ∑ x, ξ x • C.basis W x

/-- An arbitrary weighted sum of binary quantum measurements. A term
may apply an arbitrary fixed isometry to A and inspect Q together with
*all* of B, leaving E untouched. Reading k qubits of A uses |Q| = 2^k.
No constraint on overlaps, degree, encoding length, or commutators. -/
structure Tester (A B Q E T : Type)
    [Fintype A] [Fintype B] [Fintype Q] [Fintype E] [Fintype T] where
  weight : Law T
  read : T → Matrix (Q × E) A ℂ
  iso : ∀ i, (read i)ᴴ * read i = 1
  test : T → FinitePOVM Bool (Q × B)

/-- Rows are measured, columns are discarded. -/
def unfoldState (Y : Matrix (Q × E) B ℂ) : Matrix (Q × B) E ℂ :=
  Matrix.of fun p e => Y (p.1,e) p.2

def Tester.energy (H : Tester A B Q E T) (ψ : Matrix A B ℂ) : ℝ :=
  H.weight.mean fun i =>
    let Y := unfoldState (H.read i * ψ)
    (((H.test i).effect true * (Y * Yᴴ)).trace).re

/-- Local completeness. For independent encoders and private proofs the
same W can hold the encoded query and whichever two proofs are needed.
The two different input assignments are each used only on their own layer. -/
def LocallyComplete (H : Bool → Tester A B Q E T)
    (C : Code (Word N) A R) (a : ℝ) : Prop :=
  ∀ (x : Query N) (ξ : Bool → Word N → ℂ), (∀ b, Satisfies x b (ξ b)) →
    ∃ W : Matrix B R ℂ, Wᴴ * W = 1 ∧
      (∑ b, (H b).energy (C.encode W (ξ b))) / 2 ≤ a

/-- Two orthogonal accepting projectors have mean rejection at least
one half on the entire logical space. Yet on the physical side one common
state nearly attains the cost of separate honest proofs. At zero honest
cost the upper bound is O((1 + log |Q|)/n) for |Q| subexponential in n. -/
def Claim.composition : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ (x : Query (2*n)) (z : Word (2*n)), ¬(Pass x false z ∧ Pass x true z)) ∧
    ∀ (A B Q E R T : Type) [Fintype A] [Fintype B] [Fintype Q]
      [Fintype E] [Fintype R] [Fintype T] [Nonempty Q]
      (H : Bool → Tester A B Q E T) (C : Code (Word (2*n)) A R) (a : ℝ),
      0 ≤ a → LocallyComplete H C a →
      ∃ ψ : Matrix A B ℂ, UnitState ψ ∧
        (∑ b, (H b).energy ψ) / 2 ≤
          (Real.sqrt (a + Real.sqrt 2 * Fintype.card Q / Real.sqrt (2 ^ n)) +
            Real.sqrt (2 * Real.log (Fintype.card Q) / n)) ^ 2

end TruthMines.Results.AlphabetReduction
