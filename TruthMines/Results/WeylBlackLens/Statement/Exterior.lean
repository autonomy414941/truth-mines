module

public import TruthMines.Results.WeylBlackLens.Statement.Boundary
public import Mathlib.Analysis.Real.Sqrt

/-!
# The vacuum exterior, its causal time slices and the corner angles
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open Matrix
open TruthMines.Results.VacuumLens

namespace Weyl

def inverseGram (w : Weyl) (p : Plane) := (w.g p)⁻¹

/-- Squared lapse of the time slices in the interior. -/
def lapseSq (w : Weyl) (p : Plane) := -(w.inverseGram p 0 0)⁻¹

/-- Spherical coordinates about the horizon midpoint, with polar variable
equal to the cosine. The radius is in doubled Weyl coordinates. -/
def meridian (h : ℝ) (p : Plane) : Plane :=
  (p.1 * Real.sqrt (1-p.2^2),h/2 + p.1*p.2)

/-- Time is a temporal coordinate, and the two rotation directions span
a nonnegative plane. We only use the upper bounds on the lapse following
from local boundedness, vanishing at the horizon and convergence to one
at infinity. The bounds concern the open half-plane only. -/
structure TimeSlices (w : Weyl) (h : ℝ) : Prop where
  temporal : ∀ p, 0 < p.1 → w.inverseGram p 0 0 < 0
  spatial : ∀ p, 0 < p.1 → ∀ v : Vec, v 0 = 0 → 0 ≤ v ⬝ᵥ w.g p *ᵥ v
  bounded : ∀ R : ℝ, 0 < R → ∃ B : ℝ, ∀ p, 0 < p.1 → p.2 ∈ Ioo (-1:ℝ) 1 →
    p.1 ≤ R → w.lapseSq (meridian h p) ≤ B
  horizon : ∃ R : ℝ, 0 < R ∧ ∀ p, 0 < p.1 → p.2 ∈ Ioo (-1:ℝ) 1 →
    p.1 < R → w.lapseSq (meridian h p) ≤ 1/2
  far : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p, 0 < p.1 → p.2 ∈ Ioo (-1:ℝ) 1 →
    R ≤ p.1 → w.lapseSq (meridian h p) ≤ 1+ε
end Weyl

/-! ## Weyl exterior with one connected horizon and arbitrary finite axis lists -/

def lapse (w : Weyl) (i : ℝ) := Real.sqrt (-w.g (0,i) 0 0)

/-- The circle u completes the current primitive axis to a lattice
basis. At a product-cone corner let a be the opening on this axis
and b the opening on the adjacent one, in units of 2π. The quotient
of the squared length of u by the doubled Weyl distance tends to
b/(a r), where r is the stationary lapse at the corner. Smooth axes
have a = b = 1. -/
def period (w : Weyl) (e : Pattern) (d : End) (i a b : ℝ) : Prop :=
  let n := e.face d i
  ∃ u : ℤ × ℤ, ((u.1:ℝ)*n 2 - (u.2:ℝ)*n 1)^2 = 1 ∧
    Tendsto (fun z => (rotation u ⬝ᵥ w.g (0,z) *ᵥ rotation u) / (d.sign*(z-i)))
      (d.germ i) (𝓝 (b/(a*lapse w i)))

/-- Endpoint locations, the integral torus lattice, the two flat axes,
and continuity at the corner points. There is no lattice condition
across the horizon. We test the outward period only at the last site. -/
structure AxialEnd (w : Weyl) (e : Pattern) (d : End) : Prop where
  start : e.h ∈ (e.chain d).sites
  last : (e.chain d).tip ∈ (e.chain d).sites
  bounds : ∀ i ∈ (e.chain d).sites, e.h ≤ i ∧ i ≤ (e.chain d).tip
  far : (e.chain d).rod (e.chain d).tip = d.standard
  primitive : ∀ i ∈ (e.chain d).sites,
    let u := (e.chain d).rod i
    Int.gcd u.1 u.2 = 1 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2)
  basis : ∀ i ∈ (e.chain d).sites, ∀ j ∈ (e.chain d).sites,
    adjacent (e.chain d).sites i j → index ((e.chain d).rod i) ((e.chain d).rod j) = 1
  fixed : ∀ i ∈ (e.chain d).sites.erase e.h,
    Corner w (d.height e.h i) (lapse w (d.height e.h i))
  outer : e.h < (e.chain d).tip → period w e d (d.height e.h (e.chain d).tip)
    1 (e.angles d).first

/-- Canonical vacuum exterior in doubled Weyl coordinates. The
horizon is [0,h] or a puncture. Choose the orientation putting a
side with a corner on the left, with the greater outer lapse in
case of ties in occupancy. The closing two tests are at the corner
ends of the first finite axis from left infinity. In particular
there are at most four one-sided tests involving at most three finite
axis angles. Deficits are allowed in every test.

Neither a mass nor a spin is specified. The time slices are spacelike
in the open exterior, with a locally bounded lapse approaching one
at infinity and small near the horizon midpoint. -/
structure VacuumExterior (w : Weyl) (e : Pattern) : Prop where
  vacuum : w.Vacuum e.endpoints
  flat : w.Asymptotic
  length : 0 ≤ e.h
  time : e.generator 0 = 1
  segment : 0 < e.h → ∀ d : End, ContinuousAt (fun z => w.g (0,z)) (d.height e.h e.h)
  puncture : e.h = 0 → ∀ d : End, ∃ G, Tendsto (fun z => w.g (0,z)) (d.germ 0) (𝓝 G)
  polar : ∃ K, w.PolarBounds e.generator K ∧ (0 < e.h → K = 0)
  openRod : ∀ x ∉ e.endpoints, SimpleKernel w (e.n x) x
  slices : w.TimeSlices e.h
  ends : ∀ d : End, AxialEnd w e d
  orientation : e.h < e.right.tip → e.h < e.left.tip ∧
    lapse w e.right.tip ≤ lapse w (e.h-e.left.tip)
  first : e.h < e.left.tip → period w e .right (e.h-e.left.tip) (e.angles .left).first 1
  next : ∀ t ∈ e.left.sites, e.h < t → adjacent e.left.sites t e.left.tip →
    period w e .left (e.h-t) (e.angles .left).first (e.angles .left).next

end

end TruthMines.Results.WeylBlackLens
