module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The nonautonomous variational wave Cauchy problem

In a real variational pair `J : V →L[ℝ] H`, `V` is the spatial energy space and `H` the
pivot. Mass is a form on **H**; spatial stiffness is a form on **V**. The time derivative
falls on momentum rather than just on velocity. The endpoints occur in the actual integrated
kinematic and momentum equations. No approximate solutions, projection bases, or energy
bounds on solutions are among the coefficient hypotheses.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real, bounded bilinear form. -/
abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

/-- Bochner time measure on a finite slab. Endpoints have zero Lebesgue measure. -/
abbrev slab (s t : ℝ) : Measure ℝ := volume.restrict (Ioc s t)

/-- Genuine Bochner square-integrable time fields; no value is fixed at exceptional times. -/
abbrev TimeL2 (E : Type*) [NormedAddCommGroup E] (s t : ℝ) := Lp E 2 (slab s t)

/-- Regularity, symmetry, inertia and spatial ellipticity of a principal divergence form.
The lower bound allows spatial constants in the kernel of the stiffness. -/
structure PrincipalForms (J : V →L[ℝ] H) (s t : ℝ) where
  mass : ℝ → Form H
  stiffness : ℝ → Form V
  mass_c1 : ContDiff ℝ 1 mass
  stiffness_c1 : ContDiff ℝ 1 stiffness
  mass_symmetric : ∀ r ∈ Icc s t, ∀ x y, mass r x y = mass r y x
  stiffness_symmetric : ∀ r ∈ Icc s t, ∀ x y, stiffness r x y = stiffness r y x
  mass_coercive : ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc s t, ∀ h, c * ‖h‖ ^ 2 ≤ mass r h h
  stiffness_nonneg : ∀ r ∈ Icc s t, ∀ v, 0 ≤ stiffness r v v
  elliptic : ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc s t, ∀ v,
    c * ‖v‖ ^ 2 ≤ stiffness r v v + ‖J v‖ ^ 2
  growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Icc s t,
    (∀ h, |deriv mass r h h| ≤ K * mass r h h) ∧
    (∀ v, |deriv stiffness r v v| ≤ K * stiffness r v v)

/-- The variational pair contains displacement and velocity in actual time-space `L²`.
Terminal-zero test functions may be nonzero at the initial endpoint. Thus the first
identity imposes the initial displacement and the derivative in the pivot; the second
imposes incoming momentum and the true weak second-order evolution equation. -/
def IsEnergySolution {J : V →L[ℝ] H} {s t : ℝ} (G : PrincipalForms J s t)
    (u₀ : V) (v₀ : H) (f : TimeL2 H s t) (u : TimeL2 V s t) (w : TimeL2 H s t) : Prop :=
  (∀ (η : ℝ → ℝ) (z : H), ContDiff ℝ 1 η → η t = 0 →
    Integrable (fun r => deriv η r * inner ℝ (J (u r)) z) (slab s t) ∧
    Integrable (fun r => η r * inner ℝ (w r) z) (slab s t) ∧
    -(∫ r, deriv η r * inner ℝ (J (u r)) z ∂slab s t) =
      (∫ r, η r * inner ℝ (w r) z ∂slab s t) + η s * inner ℝ (J u₀) z) ∧
  (∀ (φ : ℝ → V), ContDiff ℝ 1 φ → φ t = 0 →
    Integrable (fun r => G.mass r (w r) (J (deriv φ r))) (slab s t) ∧
    Integrable (fun r => G.stiffness r (u r) (φ r)) (slab s t) ∧
    Integrable (fun r => inner ℝ (f r) (J (φ r))) (slab s t) ∧
    -(∫ r, G.mass r (w r) (J (deriv φ r)) ∂slab s t) +
      (∫ r, G.stiffness r (u r) (φ r) ∂slab s t) =
      (∫ r, inner ℝ (f r) (J (φ r)) ∂slab s t) + G.mass s v₀ (J (φ s)))

/-- Existence and uniqueness among every weak solution, with bounded linear dependence
on all data. The solution space itself, rather than a choice of weak solutions, is fixed. -/
def HasWaveSolutionOperator {J : V →L[ℝ] H} {s t : ℝ} (G : PrincipalForms J s t) : Prop :=
  ∃ S : (V × H × TimeL2 H s t) →L[ℝ] (TimeL2 V s t × TimeL2 H s t),
    ∀ (u₀ : V) (v₀ : H) (f : TimeL2 H s t) (u : TimeL2 V s t) (w : TimeL2 H s t),
      IsEnergySolution G u₀ v₀ f u w ↔ (u,w) = S (u₀,v₀,f)

/-- The all-data Cauchy statement proved in `CauchyWellPosedness.lean`. A bounded linear solution
operator on **all** finite-energy initial states and all square-integrable forcing yields
genuine stability; the iff quantifies over **all** weak solutions, not only those below a
chosen norm. No strong endpoint trace or quasilinear Einstein existence is claimed here. -/
def variationalWaveCauchyWellPosed (V H : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] : Prop :=
  ∀ (J : V →L[ℝ] H), Function.Injective J → DenseRange J → ∀ (s t : ℝ), s < t →
    ∀ G : PrincipalForms J s t, HasWaveSolutionOperator G

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
