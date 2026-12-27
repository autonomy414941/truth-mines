module

public import TruthMines.Results.RingSpinHolonomy.Statement.Jet

/-! Spin covariance under signed permutations of the spatial orthonormal frame. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

/-- The frame change maps eᵢ to sign(i) times e_{perm(i)}. Its action
on complex endomorphisms is conjugation by the given spin lift. -/
structure Move where
  perm : Ix → Ix
  sign : V
  lift : EndS

def halfFirst : Move := ⟨id, ![-1,-1,1,1], plane₁⟩
def halfSecond : Move := ⟨id, ![1,1,-1,-1], plane₂⟩
def quarterFirst : Move := ⟨![1,0,2,3], ![1,-1,1,1], turn₁⟩
def bothReflections : Move := ⟨id, ![1,-1,1,-1], flipLift⟩
def exchange : Move := ⟨![2,3,0,1], ![1,1,1,1], exchangeLift⟩
def halfMiddle : Move := ⟨id, ![1,-1,-1,1], adjacent⟩
def cycle : Move := ⟨![0,2,3,1], ![1,1,1,1], cycleLift⟩

def rotor (w : Weyl) : Weyl := ![w 2, w 0, w 1]

def swapData (d : Data) : Data := (d.1.swap, -d.2.1, d.2.2)
def flipData (d : Data) : Data := (-d.1, d.2)

variable {n : ℕ}

def bare (n : ℕ) (d : Data) : Test n := (d, 0)

/-- Transformation law for the tensor correction A. The extra columns
range over the span of z. For moves outside the torus these slots
are set to zero, as higher tensor derivatives need only intertwine
the two rotations. -/
def Transforms (A : Law n) (m : Move) (p q : Base n) (z : Extra n) : Prop :=
  ∀ x y : Columns n, (∀ i, ∃ a : ℝ, (x i).2 = a • z) →
    (∀ i, y (m.perm i) = m.sign i • x i) →
    ∀ j, m.lift * A (p,x) j = m.sign j • (A (q,y) (m.perm j) * m.lift)

/-- Regularity and a finite subset of the oriented frame identities.
Only the first three frame motions are needed on nonzero higher jets.
The final four are tests of the tensor response to pure diagonal Weyl
input on the three complementary pairs. No curvature identity enters
the definition. -/
structure Natural (A : Law n) : Prop where
  smooth : ∀ j, ContDiff ℝ 3 (fun z => A z j)
  first : ∀ p : Test n, Transforms A halfFirst (base p) (base p) p.2.2
  second : ∀ p : Test n, Transforms A halfSecond (base p) (base p) p.2.2
  quarter : ∀ p : Test n, Transforms A quarterFirst (base p) (base p) p.2.2
  swap : ∀ d, Transforms A exchange (base (bare n d)) (base (bare n (swapData d))) 0
  flip : ∀ d, Transforms A bothReflections (base (bare n d)) (base (bare n (flipData d))) 0
  wMiddle : ∀ w, Transforms A halfMiddle (pureW n w) (pureW n w) 0
  wSecond : ∀ w, Transforms A halfSecond (pureW n w) (pureW n w) 0
  wFlip : ∀ w, Transforms A bothReflections (pureW n w) (pureW n w) 0
  wCycle : ∀ w, Transforms A cycle (pureW n w) (pureW n (rotor w)) 0

end TruthMines.Results.RingSpinHolonomy
