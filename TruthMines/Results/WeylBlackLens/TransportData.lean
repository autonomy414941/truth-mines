module

public import TruthMines.Results.WeylBlackLens.Frames
public import TruthMines.Results.WeylBlackLens.Statement.Exterior

/-!
# Transport variables attached to the metric and finite lists
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace End

def chain (d : End) (e : Rods) :=
  match d with
  | left => e.A
  | right => e.B

def sites (d : End) (e : Rods) := (d.chain e).sites

def cuts (d : End) (e : Rods) := (d.chain e).poles e.h (d.other.chain e)

def labels (d : End) (i : Fin 3) : Fin 3 :=
  match d with
  | left => i
  | right => ![0,2,1] i

/-- Local order (time, free angle, collapsing angle). -/
def view (d : End) (g : Mat) := g.submatrix d.labels d.labels

end End

/-- A global height uses the right end's chart. -/
def cuts (e : Rods) := End.right.cuts e

/-- A one-sided angle ratio in the completed frame. -/
def circle (w : Weyl) (c : Line) (d : End) (i r a b : ℝ) : Prop :=
  let n := (c.beside d i).n
  ∃ u : ℤ × ℤ, ((u.1:ℝ)*n 2 - (u.2:ℝ)*n 1)^2 = 1 ∧
    Tendsto (fun z => (rotation u ⬝ᵥ w.g (0,z) *ᵥ rotation u) / (d.sign*(z-i)))
      (d.germ i) (𝓝 (b/(a*r)))

/-- A single connected horizon in the reduced orbit space. An ordinary
horizon has continuous metric at its two poles. At a puncture only
finite, possibly distinct, limits on the two axes are required. -/
structure Horizon (w : Weyl) (c : Line) (h : ℝ) : Prop where
  length : 0 ≤ h
  rod : 0 < h → c.beside .right 0 = c.beside .left h ∧
    (c.beside .right 0).n 0 = 1 ∧ c.collar.difference = 0
  ends : 0 < h → ∀ d : End, ContinuousAt (fun z => w.g (0,z)) (d.height h h)
  puncture : h = 0 → ∀ d : End, ∃ G, Tendsto (fun z => w.g (0,z)) (d.germ 0) (𝓝 G)
/-- Leading terms of LT (203)–(204). No rates on the time or
dragging entries and no potential coefficients are specified.
The value assigned to offset names a filter limit. Convergence of
the difference will follow from the field equations. -/
structure Falloff (w : Weyl) (e : Rods) (d : End) : Prop where
  clock : Tendsto (fun x => w.g (0,d.height e.h x) 0 0) atTop (𝓝 (-1))
  drag : Tendsto (fun x => w.g (0,d.height e.h x) 0 d.other.index) atTop (𝓝 0)
  angle : Tendsto (fun x => w.g (0,d.height e.h x) d.other.index d.other.index / x)
    atTop (𝓝 1)
  offset : (d.chain e).offset = limUnder atTop
    (fun x => x - w.g (0,d.height e.h x) d.other.index d.other.index)

/-- The rod vector at each site points outward. No bound on the number
of sites is assumed. Only adjacent angular generators are required
to span the lattice, with no condition across the horizon. -/
structure Axes (w : Weyl) (c : Line) (e : Rods) (d : End) : Prop where
  lattice : (d.chain e).lattice d.standard
  endpt : e.h ∈ d.sites e
  last : (d.chain e).tip ∈ d.sites e
  bounds : ∀ i ∈ d.sites e, e.h ≤ i ∧ i ≤ (d.chain e).tip
  direction : ∀ i ∈ d.sites e, (c.beside d (d.height e.h i)).n =
    rotation ((d.chain e).rod i)
  segment : ∀ i ∈ d.sites e, ∀ j ∈ d.sites e, adjacent (d.sites e) i j →
    c.beside d (d.height e.h i) = c.beside d.other (d.height e.h j)
  outer : c.beside d (d.height e.h (d.chain e).tip) = c.outer d
  corner : ∀ i ∈ (d.sites e).erase e.h, Corner w (d.height e.h i) ((d.chain e).lapse i)
  period : e.h < (d.chain e).tip →
    circle w c d (d.height e.h (d.chain e).tip) ((d.chain e).lapse (d.chain e).tip)
      1 (c.angles d).first
  potentials : e.h < (d.chain e).tip →
    (c.outer d).b (d.height e.h (d.chain e).tip) 0 = (d.chain e).p ∧
    (c.outer d).b (d.height e.h (d.chain e).tip) d.other.index = (d.chain e).f

/-- A classical vacuum boundary value problem, stated in
terms of the Gram field, logarithmic currents and boundary potentials.
Put the side with a corner on the left, choosing the larger stationary
lapse in the event that both sides have corners. The generator just
inside the last left corner is (1,n) by regularity of the torus action.
Causality is used only in the collapsing circles near an open axis.
We test the angle fractions at the two outer tips and, if present,
the ends of the first finite axis on the chosen side. -/
structure Exterior (w : Weyl) (c : Line) (e : Rods) : Prop where
  regular : c.Regular w (cuts e)
  horizon : Horizon w c e.h
  causal : ∀ x ∉ cuts e, x < 0 ∨ e.h < x →
    ∀ᶠ y in 𝓝[>] (0:ℝ), 0 ≤ (c.atRod x).n ⬝ᵥ w.g (y,x) *ᵥ (c.atRod x).n
  falloff : ∀ d : End, Falloff w e d
  axes : ∀ d : End, Axes w c e d
  orientation : e.h < e.B.tip → e.h < e.A.tip ∧ e.B.lapse e.B.tip ≤ e.A.lapse e.A.tip
  first : e.h < e.A.tip → circle w c .right (e.h-e.A.tip) (e.A.lapse e.A.tip)
    (c.angles .left).first 1
  next : ∀ t ∈ e.A.sites, e.h < t → adjacent e.A.sites t e.A.tip →
    circle w c .left (e.h-t) (e.A.lapse t) (c.angles .left).first (c.angles .left).next
  neighbour : ∀ t ∈ e.A.sites.erase e.A.tip,
    (∀ i ∈ e.A.sites.erase e.A.tip, i ≤ t) → e.A.rod t = (1,e.n)

end

end TruthMines.Results.WeylBlackLens
