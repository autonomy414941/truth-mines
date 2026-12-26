module

public import TruthMines.Results.VacuumLens.Statement.Exterior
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
def Chain.lattice (A : Chain) (out : ℤ × ℤ) : Prop :=
  A.rod A.tip = out ∧
  (∀ i ∈ A.sites, Int.gcd (A.rod i).1 (A.rod i).2 = 1 ∧
    (0 < (A.rod i).1 ∨ (A.rod i).1 = 0 ∧ 0 < (A.rod i).2)) ∧
  ∀ i ∈ A.sites, ∀ j ∈ A.sites, i < j →
    (∀ k ∈ A.sites, k ≤ i ∨ j ≤ k) → index (A.rod i) (A.rod j) = 1

/-- At a left corner the interior neighbour has direction (1,n) by
unimodularity. Use its second component for the local period equations.
All equations on the asymptotic ends are imposed also in the case of
two axes only. The spin variables are unrestricted real numbers. -/
def Exterior.Admissible (e : Exterior) : Prop :=
  e.A.lattice (0,1) ∧ e.B.lattice (1,0) ∧
  (∀ t ∈ e.A.inside, (∀ i ∈ e.A.inside, i ≤ t) → (e.A.rod t).2 = e.n) ∧
  (∃ J₁ J₂, e.Source J₁ J₂) ∧ (e.h < e.A.tip → e.Balance)

/-- Both complete rod lists and the absolute horizon determinant. -/
def Exterior.diagram (e : Exterior) :=
  ((e.A.sites.sort (· ≥ ·)).map e.A.rod, e.B.sites.sort.map e.B.rod,
    index (e.A.rod e.h) (e.B.rod e.h))

/-- Exact possibilities, with the corner-bearing side put on the left.
No bound on the number of axis rods enters the definition. -/
def Claim.rodDiagrams : Prop :=
  {shape | ∃ e : Exterior, e.Admissible ∧ e.diagram = shape} =
    {([(0,1)], [(1,0)], 1), ([(0,1),(1,0)], [(1,0)], 0)}

end TruthMines.Results.VacuumLens
