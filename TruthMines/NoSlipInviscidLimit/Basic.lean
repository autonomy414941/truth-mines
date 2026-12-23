module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# The two-dimensional no-slip inviscid limit: statement

This file states the open problem of the vanishing-viscosity limit for the planar incompressible
Navier-Stokes equations with the no-slip condition, and the flux quantity used to reformulate it.

* `SmoothDomain`: a smooth bounded simply connected planar domain, given by a smooth defining
  function.
* `IsNoSlipNavierStokes`: Leray-Hopf solutions of the unforced Navier-Stokes equations with zero
  boundary values. In two dimensions such a solution exists and is unique for the data used here.
* `IsEulerFlow`: smooth Euler flows that are tangent to the boundary, written with a stream
  function that vanishes on the boundary.
* `ConvergesToEuler`: uniform-in-time convergence in `L²`.
* `InviscidLimitProblem`: the open problem itself. Nothing in this package proves or disproves it.
* `wallFlux`: the momentum flux through the wall layer of thickness comparable to `h`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The coordinate unit vectors. -/
abbrev unit (i : Fin 2) : Plane := EuclideanSpace.single i (1 : ℝ)

/-- The divergence of a planar vector field. -/
def divergence (u : Plane → Plane) (x : Plane) : ℝ := ∑ i, fderiv ℝ u x (unit i) i

/-- The rotated gradient `(-∂₂ f, ∂₁ f)`, the velocity field with stream function `f`. -/
def rotGrad (f : Plane → ℝ) (x : Plane) : Plane :=
  !₂[-(fderiv ℝ f x (unit 1)), fderiv ℝ f x (unit 0)]

/-- The Frobenius inner product of two velocity gradients. -/
def frob (A B : Plane →L[ℝ] Plane) : ℝ := ∑ i, ⟪A (unit i), B (unit i)⟫

/-- A smooth bounded simply connected planar domain `{ρ < 0}`, presented by a smooth function `ρ`
whose derivative does not vanish on its zero set. Every bounded domain with smooth boundary has
such a defining function. -/
structure SmoothDomain where
  /-- The defining function. -/
  ρ : Plane → ℝ
  smooth : ContDiff ℝ ∞ ρ
  regular : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0
  bounded : Bornology.IsBounded {x | ρ x < 0}
  simplyConnected : SimplyConnectedSpace {x | ρ x < 0}

/-- The open set underlying a smooth domain. -/
def SmoothDomain.carrier (Ω : SmoothDomain) : Set Plane := {x | Ω.ρ x < 0}

/-- The space-time measure on `[0, T] × Ω`. -/
def spaceTime (Ω : SmoothDomain) (T : ℝ) : Measure (ℝ × Plane) :=
  (volume.restrict (Icc 0 T)).prod (volume.restrict Ω.carrier)

/-- Smooth divergence-free fields supported in a fixed compact subset of the domain. -/
structure IsTestField (Ω : SmoothDomain) (w : ℝ → Plane → Plane) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : ℝ × Plane => w z.1 z.2)
  support : ∃ K : Set Plane, IsCompact K ∧ K ⊆ Ω.carrier ∧ ∀ t x, x ∉ K → w t x = 0
  solenoidal : ∀ t x, divergence (w t) x = 0

/-- `u` belongs to `H¹₀(Ω)` with weak gradient `G`: it is a limit, together with first derivatives,
of smooth fields with compact support in the domain. This is the no-slip condition. -/
def HasZeroTrace (Ω : SmoothDomain) (u : Plane → Plane) (G : Plane → Plane →L[ℝ] Plane) : Prop :=
  ∃ φ : ℕ → Plane → Plane,
    (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ Ω.carrier) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict Ω.carrier)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (φ n) x - G x) 2 (volume.restrict Ω.carrier))
      atTop (𝓝 0)

/-- Leray-Hopf solutions on `[0, T]` of the unforced incompressible Navier-Stokes equations with
viscosity `ν`, no-slip boundary condition and initial velocity `u₀`. The field `G` is the velocity
gradient. -/
structure IsNoSlipNavierStokes (Ω : SmoothDomain) (T ν : ℝ) (u₀ : Plane → Plane)
    (u : ℝ → Plane → Plane) (G : ℝ → Plane → Plane →L[ℝ] Plane) : Prop where
  memLp_velocity : MemLp (fun z : ℝ × Plane => u z.1 z.2) 2 (spaceTime Ω T)
  memLp_gradient : MemLp (fun z : ℝ × Plane => G z.1 z.2) 2 (spaceTime Ω T)
  memLp_slice : ∀ t ∈ Icc 0 T, MemLp (u t) 2 (volume.restrict Ω.carrier)
  /-- No-slip: almost every time slice lies in `H¹₀(Ω)` and has gradient `G`. -/
  noSlip : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), HasZeroTrace Ω (u t) (G t)
  /-- Weak incompressibility and impermeability: orthogonality to all gradients. -/
  solenoidal : ∀ t ∈ Icc 0 T, ∀ q : Plane → ℝ, ContDiff ℝ ∞ q →
    ∫ x in Ω.carrier, fderiv ℝ q x (u t x) = 0
  /-- The energy inequality. -/
  energy : ∀ t ∈ Icc 0 T,
    (∫ x in Ω.carrier, ‖u t x‖ ^ 2) + 2 * ν * (∫ s in 0..t, ∫ x in Ω.carrier, frob (G s x) (G s x))
      ≤ ∫ x in Ω.carrier, ‖u₀ x‖ ^ 2
  /-- The momentum equation, tested with smooth compactly supported solenoidal fields. -/
  momentum : ∀ w : ℝ → Plane → Plane, IsTestField Ω w → ∀ t ∈ Icc 0 T,
    (∫ x in Ω.carrier, ⟪u t x, w t x⟫) - (∫ x in Ω.carrier, ⟪u₀ x, w 0 x⟫) =
      ∫ s in 0..t, ∫ x in Ω.carrier,
        (⟪u s x, deriv (fun r => w r x) s⟫ + ⟪u s x, fderiv ℝ (w s) x (u s x)⟫
          - ν * frob (G s x) (fderiv ℝ (w s) x))

/-- Smooth solutions on `[0, T]` of the incompressible Euler equations with zero normal velocity at
the boundary and initial velocity `u₀`. The velocity is `rotGrad (ψ t)`. On a simply connected
domain, a smooth field is divergence-free and tangent to the boundary exactly when it has a stream
function that vanishes on the boundary. Smoothness up to the boundary is expressed by smooth
extension to the whole space. -/
structure IsEulerFlow (Ω : SmoothDomain) (T : ℝ) (u₀ : Plane → Plane)
    (ψ p : ℝ → Plane → ℝ) : Prop where
  smooth_stream : ContDiff ℝ ∞ (fun z : ℝ × Plane => ψ z.1 z.2)
  smooth_pressure : ContDiff ℝ ∞ (fun z : ℝ × Plane => p z.1 z.2)
  boundary : ∀ t ∈ Icc 0 T, ∀ x, Ω.ρ x = 0 → ψ t x = 0
  initial : ∀ x ∈ Ω.carrier, rotGrad (ψ 0) x = u₀ x
  momentum : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω.carrier,
    deriv (fun s => rotGrad (ψ s) x) t + fderiv ℝ (rotGrad (ψ t)) x (rotGrad (ψ t) x)
      + gradient (p t) x = 0

/-- Convergence in `L²(Ω)`, uniformly on `[0, T]`, of a family of velocity fields as the viscosity
tends to zero through positive values. -/
def ConvergesToEuler (Ω : SmoothDomain) (T : ℝ) (u : ℝ → ℝ → Plane → Plane)
    (v : ℝ → Plane → Plane) : Prop :=
  TendstoUniformlyOn (fun ν t => ∫ x in Ω.carrier, ‖u ν t x - v t x‖ ^ 2) (fun _ => 0) (𝓝[>] 0)
    (Icc 0 T)

/-- Admissible initial velocities: smooth, divergence-free, with compact support in the domain. -/
structure IsInitialVelocity (Ω : SmoothDomain) (u₀ : Plane → Plane) : Prop where
  smooth : ContDiff ℝ ∞ u₀
  compact : HasCompactSupport u₀
  support : tsupport u₀ ⊆ Ω.carrier
  solenoidal : ∀ x, divergence u₀ x = 0

/-- **The no-slip inviscid limit problem in two dimensions** (open). For every smooth bounded
simply connected domain, every admissible initial velocity and every finite time interval, the
no-slip Navier-Stokes solutions converge to the Euler solution in `L²`, uniformly in time. -/
def InviscidLimitProblem : Prop :=
  ∀ (Ω : SmoothDomain) (u₀ : Plane → Plane), IsInitialVelocity Ω u₀ →
    ∀ T > 0, ∀ ψ p : ℝ → Plane → ℝ, IsEulerFlow Ω T u₀ ψ p →
      ∀ (u : ℝ → ℝ → Plane → Plane) (G : ℝ → ℝ → Plane → Plane →L[ℝ] Plane),
        (∀ ν > 0, IsNoSlipNavierStokes Ω T ν u₀ (u ν) (G ν)) →
          ConvergesToEuler Ω T u (fun t => rotGrad (ψ t))

/-- A smooth cutoff that vanishes where `-ρ ≤ h` and equals one where `-ρ ≥ 2h`. -/
def cutoff (Ω : SmoothDomain) (h : ℝ) (x : Plane) : ℝ := Real.smoothTransition (-(Ω.ρ x) / h - 1)

/-- The part of the Euler velocity carried by the wall layer of thickness comparable to `h`: the
velocity whose stream function is `(1 - cutoff) ψ`. It agrees with the Euler velocity near the
boundary and vanishes where `-ρ > 2h`. -/
def wallLayer (Ω : SmoothDomain) (h : ℝ) (f : Plane → ℝ) : Plane → Plane :=
  rotGrad (fun x => (1 - cutoff Ω h x) * f x)

/-- The flux of momentum of the field `u` through the wall layer at scale `h`, tested against the
Euler flow with stream function `f`. To leading order it is the integral of the product of the
normal and tangential components of `u`, divided by `h`, over the layer. -/
def wallFlux (Ω : SmoothDomain) (h : ℝ) (f : Plane → ℝ) (u : Plane → Plane) : ℝ :=
  ∫ x in Ω.carrier, ⟪u x, fderiv ℝ (wallLayer Ω h f) x (u x)⟫

end TruthMines.NoSlipInviscidLimit
