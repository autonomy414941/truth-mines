module

public import TruthMines.Results.MatchedSpinEnds.Statement.Connection

/-! Frame changes at an oriented Riemannian four-dimensional end. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

/-- The inverse signed permutation on the spatial axes, the two induced
actions on extra inputs and the diagonal entries of a spin lift. -/
structure Rotation (m n : ℕ) where
  back : Ix → Ix
  sign : V
  even : Slots m →L[ℝ] Slots m
  odd : Slots n →L[ℝ] Slots n
  spin : Ix → ℂ
  phase : Bool → ℂ

variable {m n : ℕ}

def Rotation.input (g : Rotation m n) (x : Input m n) : Input m n :=
  (x.1, fun i => g.sign i • x.2.1 (g.back i), g.even x.2.2.1, g.odd x.2.2.2)

/-- Quarter turns in the 01 and 23 planes, up to arbitrary common
scalars in their spin lifts. -/
def first (e : Slots m →L[ℝ] Slots m) (o : Slots n →L[ℝ] Slots n) : Rotation m n :=
  ⟨![1,0,2,3], ![-1,1,1,1], e, o, ![1,1,I,I], fun v => if v then 1 else I⟩

def second (e : Slots m →L[ℝ] Slots m) (o : Slots n →L[ℝ] Slots n) : Rotation m n :=
  ⟨![0,1,3,2], ![1,1,-1,1], e, o, ![1,I,1,I], fun v => if v then I else 1⟩

/-- Simultaneous reversal of the four orthonormal axes. -/
def reversal (m n : ℕ) : Rotation m n :=
  ⟨id, fun _ => -1, .id ℝ _, -ContinuousLinearMap.id ℝ _, ![1,-1,-1,1], fun _ => -1⟩

/-- The tensor transformation law for the two complex components.
Conjugation by the spin lift contributes the ratio of the spin weights. -/
def Covariant (A : Law m n) (g : Rotation m n) : Prop :=
  ∀ v i j x, A v i j (g.input x) =
    g.phase v * g.spin i / g.spin j * A v i j x

/-- Component actions of the two quarter turns on the extra tensor arguments.
They may be chosen separately on either half of spin space. -/
structure Action (m n : ℕ) where
  e₁ : Slots m →L[ℝ] Slots m
  o₁ : Slots n →L[ℝ] Slots n
  e₂ : Slots m →L[ℝ] Slots m
  o₂ : Slots n →L[ℝ] Slots n

/-- A finite subset of the frame identities for a smooth natural connection.
No curvature or field equation is included. -/
structure Natural (A : Law m n) (g : Action m n) : Prop where
  regular : ∀ v i j, ContDiff ℝ 3 (A v i j)
  turn₁ : Covariant A (first g.e₁ g.o₁)
  turn₂ : Covariant A (second g.e₂ g.o₂)
  parity : Covariant A (reversal m n)

end TruthMines.Results.MatchedSpinEnds
