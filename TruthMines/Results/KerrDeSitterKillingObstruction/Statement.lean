module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Regular Killing form versus strict conditional pseudoconvexity

Fang, arXiv:2509.05789, Conjecture 1.3, §§1.2, 2.1 and (3.39).
The chart is the angular cover in order r, x = cos θ, t, φ. The obstruction
is local in the angle. It tests *all* constant angular velocities, including
the choice proposed in §1.2. No axial invariance of a test surface is needed.

A closed band at an interior radius is stationary and has compact spatial
projection after reducing φ modulo 2π. At every point of the band a local
strict T-conditionally pseudoconvex support from its complement is impossible.
Thus a sweep from the two horizons cannot make a strict first contact there.
This does not obstruct continuation mechanisms that allow non-strict contact,
nor does it contradict uniqueness of the spacetime.
-/

@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

abbrev V := Fin 4 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

structure Parameters where
  M : ℝ
  a : ℝ
  Λ : ℝ

namespace Parameters

variable (b : Parameters)

def Ξ := 1 + b.Λ / 3 * b.a^2
def A (r : ℝ) := r^2 + b.a^2
def σ (r x : ℝ) := r^2 + b.a^2 * x^2
def Δ (r : ℝ) := b.A r * (1 - b.Λ / 3 * r^2) - 2*b.M*r
def J (x : ℝ) := (1-x^2) * (1 + b.Λ / 3 * b.a^2 * x^2)

/-- Two simple positive bounding roots with a positive exterior radial factor. -/
def Exterior (l u : ℝ) : Prop :=
  0 < b.M ∧ 0 < b.Λ ∧ 0 < l ∧ l < u ∧ b.Δ l = 0 ∧ b.Δ u = 0 ∧
    0 < deriv b.Δ l ∧ deriv b.Δ u < 0 ∧ ∀ r ∈ Ioo l u, 0 < b.Δ r

/-- The Boyer–Lindquist metric itself, in Fang's time normalization.
Its cyclic part is [−Δ(dt−a(1−x²)dφ)²+J(a dt−A dφ)²]/(Ξ²σ). -/
def metric (p : V) : Mat :=
  let r := p 0
  let x := p 1
  let c := b.Ξ^2 * b.σ r x
  let t := (-b.Δ r + b.a^2 * b.J x)/c
  let m := b.a * ((1-x^2)*b.Δ r - b.A r * b.J x)/c
  let f := (b.A r ^ 2 * b.J x - (b.a*(1-x^2))^2 * b.Δ r)/c
  !![b.σ r x / b.Δ r, 0, 0, 0;
     0, b.σ r x / b.J x, 0, 0;
     0, 0, t, m;
     0, 0, m, f]

end Parameters

def stationary (ω : ℝ) : V := ![0,0,1,ω]

def pair (g : Mat) (u v : V) : ℝ := u ⬝ᵥ (g *ᵥ v)

def partialCoord := partialAlong (fun i : Fin 4 => (Pi.single i 1 : V))

/-- F = d(T flat)/2 for T = ∂t + ω∂φ. -/
def killingForm (b : Parameters) (ω : ℝ) (p : V) : Mat := fun i j =>
  (partialCoord i (fun q => b.metric q j 2 + ω * b.metric q j 3) p -
   partialCoord j (fun q => b.metric q i 2 + ω * b.metric q i 3) p) / 2

/-- Minus F_ab F^ab. -/
def square (b : Parameters) (ω : ℝ) (p : V) : ℝ :=
  let L := (b.metric p)⁻¹ * killingForm b ω p
  (L * L).trace

/-- Coefficient of F ∧ F divided by two, in chart orientation. -/
def wedge (b : Parameters) (ω : ℝ) (p : V) : ℝ :=
  let F := killingForm b ω p
  F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2

/-- The complex square of F + i⋆F vanishes iff both real invariants vanish. -/
def NullForm (b : Parameters) (ω : ℝ) (p : V) : Prop :=
  square b ω p = 0 ∧ wedge b ω p = 0

/-- Every neighborhood of the zero on the meridian contains a compact
set where even arbitrary continuous perturbations of the two invariants
sufficiently small in the uniform norm have a common zero. -/
def Persistent (b : Parameters) (l u ω r : ℝ) : Prop :=
  ∀ U ∈ 𝓝 (r, (0:ℝ)), ∃ K : Set (ℝ × ℝ), IsCompact K ∧
    K ⊆ U ∩ (Ioo l u ×ˢ Ioo (-1) 1) ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ f g : ℝ × ℝ → ℝ, ContinuousOn f K → ContinuousOn g K →
      (∀ z ∈ K, |f z - square b ω ![z.1,z.2,0,0]| < ε ∧
        |g z - wedge b ω ![z.1,z.2,0,0]| < ε) → ∃ z ∈ K, f z = 0 ∧ g z = 0

/-- The coordinate acceleration of the affine geodesic at its initial point. -/
def acceleration (b : Parameters) (p v : V) : V := fun k =>
  -∑ i, ∑ j, christoffel partialCoord b.metric p k i j * v i * v j

/-- The second derivative on this quadratic arc is exactly Hess_g f(v,v). -/
def jet (b : Parameters) (p v : V) (s : ℝ) : V :=
  p + s • v + (s^2/2) • acceleration b p v

/-- A local C² defining function whose negative side misses C, with
strict T-conditional pseudoconvexity from that side. Compare Alexakis,
arXiv:2612.32747, Definition 2.1, and Radu, arXiv:2609.23872, (2.51). -/
def HasSupport (b : Parameters) (ω : ℝ) (C : Set V) (p : V) : Prop :=
  ∃ f : V → ℝ, ContDiffAt ℝ 2 f p ∧ f p = 0 ∧ fderiv ℝ f p ≠ 0 ∧
    (∀ᶠ y in 𝓝 p, y ∈ C → 0 ≤ f y) ∧
    ∀ v : V, v ≠ 0 → pair (b.metric p) v v = 0 →
      pair (b.metric p) (stationary ω) v = 0 →
      deriv (f ∘ jet b p v) 0 = 0 → deriv (deriv (f ∘ jet b p v)) 0 < 0

def band (r m : ℝ) : Set V := {p | p 0 = r ∧ p 1 ∈ Icc (-m) m}

/-- No helical normalization on a subextremal bridge can combine the
everywhere regular Killing form with strict first-contact supports.
For a rotating frame timelike somewhere on the equator the zero persists
under nonsymmetric changes of both invariants.
The exceptional band has positive width and stays away from the axes.
The equator then joins the two ends inside the strict ergoregion. -/
def Claim.obstruction : Prop :=
  ∀ (b : Parameters) (l u ω : ℝ), b.Exterior l u →
    (∃ r ∈ Ioo l u, NullForm b ω ![r,0,0,0] ∧ (ω ≠ 0 →
      killingForm b ω ![r,0,0,0] ≠ 0 ∧
      ((∃ s ∈ Ioo l u, pair (b.metric ![s,0,0,0]) (stationary ω) (stationary ω) < 0) →
        Persistent b l u ω r))) ∨
    ((∀ r ∈ Ioo l u, 0 < pair (b.metric ![r,0,0,0]) (stationary ω) (stationary ω)) ∧
      ∃ r ∈ Ioo l u, ∃ m ∈ Ioo (0 : ℝ) 1,
        ∀ p ∈ band r m, ¬HasSupport b ω (band r m) p)

end TruthMines.Results.KerrDeSitterKillingObstruction
