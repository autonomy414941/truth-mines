module

public import TruthMines.Results.LiftComposition.Statement.Graphs

/-! Block measurements and local replacement of a relation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

/-- A block for each vertex and a private block for each lifted edge. -/
abbrev Site (R : Type) := Vertex R ⊕ (Bool × Part R × Part R)

abbrev Layout (R X : Type) := Site R → X

variable {R X U T : Type} [Fintype R] [Fintype X] [Fintype U] [Fintype T]

/-- The subspace of a register is its physical Hilbert space written
in rank-one measurement coordinates. An isometry with rows the
measurement bras identifies the space with its range in ℂ^X.
There is no restriction on entanglement between the registers. -/
structure Gadget (R X U T : Type) [Fintype T] where
  vertex : Letter R → Submodule ℂ (X → ℂ)
  auxiliary : Part R → Part R → Submodule ℂ (X → ℂ)
  law : Law T
  first : Part R → T → X → U
  second : Part R → T → X → U
  score : Part R → Part R → T → U → U → X → ℝ

variable (H : Gadget R X U T)

def Gadget.space : Site R → Submodule ℂ (X → ℂ)
  | .inl v => H.vertex v.2
  | .inr e => H.auxiliary e.2.1 e.2.2

/-- The joint vector belongs to the tensor product of the block spaces.
Equivalently each one-block slice lies in the corresponding subspace. -/
def Gadget.state (w : Layout R X → ℂ) : Prop :=
  unit w ∧ ∀ (a : Site R) (ω : Layout R X),
    (fun x => w (Function.update ω a x)) ∈ H.space a

/-- Single term and average cost on one base edge in measurement
coordinates. Scores may have either sign. The quantum operator is
the compression of this diagonal observable to the block spaces. -/
def Gadget.edge (i j : Part R) (x y z : X) : ℝ :=
  H.law.mean fun t => H.score i j t (H.first i t x) (H.second j t y) z

def Gadget.cost (τ : Twist R) (ω : Layout R X) : ℝ :=
  ∑ s, ∑ i, ∑ j, H.edge i j (ω (.inl (left s i))) (ω (.inl (right τ s i j)))
    (ω (.inr (s,i,j)))

def Gadget.energy (τ : Twist R) (w : Layout R X → ℂ) : ℝ :=
  (∑ ω, ‖w ω‖^2 * H.cost τ ω) / mass R

/-- A product assignment supplies one unit physical vector per register. -/
def Gadget.legal (u : Site R → X → ℂ) : Prop :=
  ∀ a, unit (u a) ∧ u a ∈ H.space a

/-- Energy of that assignment, written using only the three
participating factors at each edge. -/
def Gadget.productEnergy (τ : Twist R) (u : Site R → X → ℂ) : ℝ :=
  (∑ s, ∑ i, ∑ j, ∑ x, ‖u (.inl (left s i)) x‖^2 *
    ∑ y, ‖u (.inl (right τ s i j)) y‖^2 *
    ∑ z, ‖u (.inr (s,i,j)) z‖^2 * H.edge i j x y z) / mass R

end TruthMines.Results.LiftComposition
