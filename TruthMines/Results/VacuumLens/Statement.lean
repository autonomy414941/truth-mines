module

public import TruthMines.Results.VacuumLens.Statement.Monodromy
public import Mathlib.Data.Finset.Sort

/-!
# Rod sequences in the asymptotically flat vacuum pole equations

The spectral conditions are necessary boundary data from the reconstruction
of Lucietti and Tomlinson (arXiv:2008.12761v2, Theorem 4). The question
of extra axis rods is explicit in arXiv:2612.22142v1, §S7.1, following
the simplest diagrams studied in arXiv:2012.00381v2.

In each list the direction at a site generates the axis immediately
*outward* from it. Thus the endpoint at distance h carries the axis
adjacent to the horizon. Normalize the sign of each primitive vector by
taking its first nonzero component positive. Read both lists in order
of increasing Weyl height, with the connected horizon between the lists.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.VacuumLens

/-- Absolute determinant of two primitive axis directions. -/
def index (u v : ℤ × ℤ) : ℕ := (u.1*v.2-u.2*v.1).natAbs

/-- The outer direction, primitive signs and smooth torus fixed points.
There is no unimodularity requirement across the horizon. -/
def Side.lattice (A : Side) (out : ℤ × ℤ) : Prop :=
  A.rod A.tip = out ∧
  (∀ i ∈ A.sites, Int.gcd (A.rod i).1 (A.rod i).2 = 1 ∧
    (0 < (A.rod i).1 ∨ (A.rod i).1 = 0 ∧ 0 < (A.rod i).2)) ∧
  ∀ i ∈ A.sites, ∀ j ∈ A.sites, i < j →
    (∀ k ∈ A.sites, k ≤ i ∨ j ≤ k) → index (A.rod i) (A.rod j) = 1

/-- The first and second finite angles on this side, in units of 2π.
An unused fraction may be set to one. -/
structure Angles where
  first : ℝ
  next : ℝ
  first_pos : 0 < first
  first_le : first ≤ 1
  next_pos : 0 < next
  next_le : next ≤ 1

def Angles.smooth : Angles := ⟨1,1,zero_lt_one,le_rfl,zero_lt_one,le_rfl⟩

/-- At a left corner the interior neighbour has direction (1,n) by
unimodularity. Use its second component for the local period equations.
All equations on the asymptotic ends are imposed also in the case of
two axes only. The spin variables are unrestricted real numbers.
The original statement prescribes smooth angles on both sides. -/
def Rods.Admissible (e : Rods) (a : Angles := .smooth) (b : Angles := .smooth) : Prop :=
  e.A.lattice (0,1) ∧ e.B.lattice (1,0) ∧
  (∀ t ∈ e.A.sites.erase e.A.tip, (∀ i ∈ e.A.sites.erase e.A.tip, i ≤ t) → (e.A.rod t).2 = e.n) ∧
  ∃ F G J₁ J₂, e.System F G J₁ J₂ a.first b.first ∧
    (e.h < e.A.tip → e.Balance F a.first a.next)

/-- Both complete rod lists and the absolute horizon determinant. -/
def Rods.diagram (e : Rods) :=
  ((e.A.sites.sort (· ≥ ·)).map e.A.rod, e.B.sites.sort.map e.B.rod,
    index (e.A.rod e.h) (e.B.rod e.h))

/-- Exact possibilities, with the corner-bearing side put on the left.
This holds separately for a horizon rod and for a puncture.
No bound on the number of axis rods enters the definition. -/
def Claim.rodDiagrams : Prop := ∀ degenerate : Bool,
  {shape | ∃ e : Rods, e.Admissible ∧ (e.h = 0 ↔ degenerate = true) ∧ e.diagram = shape} =
    {([(0,1)], [(1,0)], 1), ([(0,1),(1,0)], [(1,0)], 0)}

end TruthMines.Results.VacuumLens
