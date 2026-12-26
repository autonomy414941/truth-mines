module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# From Clifford orbit overlap to adaptive stabilizer protocols

A target is an arbitrary orthogonal projection Q. We bound the total
acceptance probability for a finite tree of Clifford operations and
adaptive binary Pauli measurements on a fixed input vector. The tree
can reject leaves. The signed family below includes all signed Hermitian
qubit Pauli operators as the main example. Tensoring the target with
identity permits any fixed finite number of ancillary wires.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AdaptiveOverlap

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

abbrev Vec (Ω : Type) [Fintype Ω] := EuclideanSpace ℂ Ω
abbrev Op (Ω : Type) [Fintype Ω] := Module.End ℂ (Vec Ω)

variable {Ω : Type} [Fintype Ω]

/-- A finite family of signed observables. Products of commuting pairs
and Hermitian products of three words belong to the family. No tensor
product structure or generation hypothesis is required. -/
structure Frame (Ω : Type) [Fintype Ω] where
  words : Finset (Op Ω)
  identity : 1 ∈ words
  neg : ∀ P ∈ words, -P ∈ words
  symm : ∀ P ∈ words, P.IsSymmetric
  sq : ∀ P ∈ words, P * P = 1
  signs : ∀ P ∈ words, ∀ R ∈ words, P * R = R * P ∨ P * R = -(R * P)
  pair : ∀ P ∈ words, ∀ R ∈ words, P * R = R * P → P * R ∈ words
  triple : ∀ P ∈ words, ∀ G ∈ words, ∀ R ∈ words,
    P * G * R = R * G * P → P * G * R ∈ words

/-- A unitary normalizing the signed words, in intertwiner form. -/
def Clifford (F : Frame Ω) (U : Op Ω) : Prop :=
  (∀ v, ‖U v‖ = ‖v‖) ∧ ∀ P ∈ F.words, ∃ R ∈ F.words, U * P = R * U

/-- The stabilizer with signs chosen for eigenvalue +1. -/
def fixed (F : Frame Ω) (v : Vec Ω) : Finset (Op Ω) :=
  F.words.filter fun P => P v = v

/-- The maximum number of exceptional words is bounded over commuting
subsets with at most one sign per observable. An exception has
compression norm greater than ε on the target. -/
def FewLarge (F : Frame Ω) (Q : Op Ω) (ε M : ℝ) : Prop :=
  ∀ S : Finset (Op Ω), S ⊆ F.words → (∀ P ∈ S, -P ∉ S) →
    (∀ P ∈ S, ∀ R ∈ S, P * R = R * P) →
    ((S.filter fun P => ∃ y : Vec Ω, Q y = y ∧ ε * ‖y‖ < ‖Q (P y)‖).card : ℝ) ≤ M

/-- Unnormalized positive measurement branch, for either signed word. -/
def project (P : Op Ω) (v : Vec Ω) : Vec Ω := (2 : ℂ)⁻¹ • (v + P v)

/-- Each subtree after a measurement may use an entirely different
finite sequence of operations and further tests. -/
inductive Protocol (F : Frame Ω) where
  | accept
  | reject
  | gate (U : Op Ω) (hU : Clifford F U) (next : Protocol F)
  | measure (P : Op Ω) (hP : P ∈ F.words) (yes no : Protocol F)

/-- Joint probability of reaching an accepting leaf and passing Q,
evaluated on subnormalized inputs by homogeneity. -/
def total {F : Frame Ω} (Q : Op Ω) : Protocol F → Vec Ω → ℝ
  | .accept, v => ‖Q v‖ ^ 2
  | .reject, _ => 0
  | .gate U _ k, v => total Q k (U v)
  | .measure P _ a b, v => total Q a (project P v) + total Q b (project (-P) v)

/-- Adaptive success is controlled by the unmeasured Clifford orbit,
the input stabilizer size and the large target compressions. -/
def Claim.tradeoff : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (F : Frame Ω) (Q : Op Ω) (v : Vec Ω) (ε M b : ℝ),
    Q.IsSymmetric → Q * Q = Q → ‖v‖ = 1 → 0 ≤ ε → ε ≤ 1 → 0 ≤ M → 0 ≤ b →
    FewLarge F Q ε M → (∀ U : Op Ω, Clifford F U → ‖Q (U v)‖ ^ 2 ≤ b) →
    ∀ T : Protocol F,
      total Q T v * (total Q T v - ε) ≤ (1 - ε) * M * b / (fixed F v).card

end TruthMines.Results.AdaptiveOverlap
