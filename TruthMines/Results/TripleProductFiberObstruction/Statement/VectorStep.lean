/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.MellinStep

/-!
# Vector operations before passage to spectral coordinates

At a fixed row frame the two first-block coordinates are N g and
the last row of h. The remaining Hilbert space includes the scalar
coordinates c₁,c₂,c₃,d of the ordinary vector-space Fourier transform.
Allow an arbitrary bounded operator on those variables which is
constant along the first-block geometric orbit. This condition is
imposed on the individual step. It does not follow merely from
equivariance of the final transform.

Define the graph before doing the Whittaker integral. Taking its
closed linear span allows arbitrary sums of lifted compact sections
and limits in Plancherel norm. No dependence condition is imposed on
spectral coefficients in the definition of this operation.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory Matrix
open TruthMines.Results.SelfDualConverseSharpness

variable {U : Type} [MeasurableSpace U]

/-- On GL₄ use a lift of the N-coset, on GL₂ only the last row
matters. The operator on the scalar space can change row frames. -/
structure BundleMap (ν : Measure U) where
  act : G 4 → Vec 2 → Multiplicity ν →L[ℂ] Multiplicity ν
  equivariant : ∀ g (h : G 2) (a : G 4) (b : G 2),
    act (g*a) ((h*b).val.row 1) = act g (h.val.row 1)

/-- A compact lift in a single y-determinant shell. The two Whittaker
functions can be different at every parameter. -/
structure Lifted (D : InducingData) (ν : Measure U) (L : ℤ) where
  A : Whittaker D 1 4
  B : Whittaker D (-1) 2
  V : Set Lift
  compact : IsCompact V
  degree : ∀ z ∈ V, ordInt ground (GeneralLinearGroup.det z.2) = L
  test : C(Lift, Multiplicity ν)

variable {μ : Measure Label} {ν : Measure U} {D : InducingData}

/-- The same scalar integrand as the output coefficient, with t = 19ᵐx. -/
def density (c : Channel) (F : Lifted D ν c.L) (p : Label) (z : Lift) (x : Units₀) : ℂ :=
  let t := point c.m x
  (c.χ.char.toHom x.val : ℂ) * F.A.val (p,argument z.2 t * z.1) * F.B.val (p,z.2) /
    ((‖(t : K)‖ * Real.sqrt ‖(GeneralLinearGroup.det z.2 : K)‖ : ℝ) : ℂ)

def packet (c : Channel) (F : Lifted D ν c.L) (p : Label)
    (f : Lift → Multiplicity ν) : Multiplicity ν :=
  ∫ a in F.V ×ˢ Set.univ, density c F p a.1 a.2 • f a.1 ∂Measure.haar.prod unitMass

/-- Apply the map to the lift, including the vector-space variables,
inside the integral. -/
def graph (D : InducingData) (b : BundleMap ν) (c : Channel) (μ : Measure Label) :
    Set (Sections μ ν × Sections μ ν) :=
  {v | ∃ F : Lifted D ν c.L, ∀ᵐ p ∂μ, v.1 p = packet c F p F.test ∧
      v.2 p = packet c F p (fun z => b.act z.1 (z.2.val.row 1) (F.test z))}

def VectorStepBy (D : InducingData) (b : BundleMap ν) (v w : Table μ ν) : Prop :=
  ∀ c, (v c,w c) ∈
    (Submodule.span ℂ (graph D b c μ)).topologicalClosure

def VectorStep (D : InducingData) (v w : Table μ ν) : Prop :=
  ∃ b : BundleMap ν, VectorStepBy D b v w

end TruthMines.Results.TripleProductFiberObstruction.Chart
