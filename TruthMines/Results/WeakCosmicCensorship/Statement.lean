module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Baire.Lemmas
public import TruthMines.Core.Geometry.Lorentzian.MGHD.Development
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Maximal

/-!
# Weak cosmic censorship for smooth one-ended vacuum data

The data topology uses the flat-background weights in (1.1) of
*Generic Future Inextendibility with Square-Integrable Connection Near a Fixed
Kerr Spacetime* (September 2026). There is no smallness condition.

The affine test follows D. Christodoulou, *On the global initial
value problem and the issue of singularities*, p. A26
(1999), with smooth relatively compact domains on the initial slice.
See also K. Landsman, arXiv:2101.02687, footnote 49. The outer cut can
depend on the requested length. The outgoing reference cut is fixed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Bundle
open scoped Topology Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.MGHD
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow

namespace TruthMines.Results.WeakCosmicCensorship

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Model := EuclideanSpace ℝ (Fin 4)
abbrev Form := Space →L[ℝ] Space →L[ℝ] ℝ
abbrev Datum := VacuumInitialData Space Space

/-- Cartesian components in the canonical trivialization of the tangent bundle of ℝ³. -/
def firstField (a : Datum) : Space → Form := fun x => a.metric.form x

def secondField (a : Datum) : Space → Form := fun x => a.second x

def flatField : Space → Form := fun _ => innerSL ℝ

/-- Equivalent to any positive smooth radius at least one equal to |x| at infinity.
No derivatives act on the weight. -/
def weight (x : Space) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

/-- Simultaneous upper bound for all the weighted sup norms through order m.
Finite maxima and finite sums of these norms give the same topology. -/
def boundedJets (m : ℕ) (C : ℝ) (u v : Space → Form) : Prop :=
  ∀ j : ℕ, j ≤ m → ∀ x : Space,
    weight x ^ (1 + j) * ‖iteratedFDeriv ℝ j u x‖ ≤ C ∧
    weight x ^ (2 + j) * ‖iteratedFDeriv ℝ j v x‖ ≤ C

/-- Smooth positive vacuum constraint data with all weighted sup norms finite.
The first metric is complete since it tends to the Euclidean metric and is
positive definite on every compact ball. -/
structure Data where
  datum : Datum
  decay : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
    boundedJets m C (firstField datum - flatField) (secondField datum)

/-- Strict sup-norm ball. A single bound strictly below ε is required. -/
def jetBall (a : Data) (m : ℕ) (ε : ℝ) : Set Data :=
  {b | ∃ C : ℝ, 0 ≤ C ∧ C < ε ∧
    boundedJets m C (firstField b.datum - firstField a.datum)
      (secondField b.datum - secondField a.datum)}

instance : TopologicalSpace Data :=
  TopologicalSpace.generateFrom {U | ∃ (a : Data) (m : ℕ) (ε : ℝ), 0 < ε ∧ U = jetBall a m ε}

/-- An arbitrary smooth bounded domain with its outward h-unit normal.
The values of the normal off the boundary are unused. -/
structure Cut (a : Data) where
  region : Set Space
  connected : IsConnected region
  compact : IsCompact (closure region)
  edge : (frontier region).Nonempty
  defining : Space → ℝ
  smooth : ContDiff ℝ ∞ defining
  inside : region = {x | defining x < 0}
  boundary : frontier region = {x | defining x = 0}
  normal : Space → Space
  outward : ∀ x ∈ frontier region,
    firstField a.datum x (normal x) (normal x) = 1 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ v : Space,
      fderiv ℝ defining x v = c * firstField a.datum x (normal x) v

abbrev Development (a : Data) := GHDevelopment.{0, 0, 0, 0} a.datum Model

variable {a : Data} (D : Development a)

/-- Lateral part only, excluding the cap in the initial slice. -/
def lateral (U : Set Space) : Set D.M :=
  D.orient.chronologicalFuture (range D.marking.map) ∩
    frontier (D.orient.causalFuture (D.marking.map '' U))

/-- The outgoing front of the reference domain. -/
def outgoingFront (B₀ : Cut a) : Set D.M := lateral D B₀.region

/-- Above a Cauchy surface, a point is in D⁺(B) iff no causal signal
from the complement of B reaches it. Both sets have the same lateral frontier. -/
def incomingFront (B : Cut a) : Set D.M := lateral D B.regionᶜ

/-- Initial spacetime phase with normal component T and spatial component v. -/
def phase (x v : Space) : TangentBundle 𝓘(ℝ, Model) D.M :=
  TotalSpace.mk' Model (D.marking.map x)
    (D.marking.normal x + mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Model) D.marking.map x v)

/-- Evaluation on the true maximal affine interval of the Levi-Civita
geodesic. Membership also tests that the ray still runs on the given front. -/
def onFront (F : Set D.M) (x v : Space) (t : ℝ) : Prop :=
  let conn := D.vacuum.choose
  let reg := D.vacuum.choose_spec.2.choose_spec.choose
  t ∈ geodesicTimeDomain conn reg (phase D x v) ∧
    maximalGeodesic conn reg (phase D x v) t ∈ F

/-- The generators with initial tangent T + N remain on the outgoing
boundary for every positive affine parameter. -/
def completeReference (B₀ : Cut a) : Prop :=
  ∀ x ∈ frontier B₀.region, ∀ t : ℝ, 0 < t →
    onFront D (outgoingFront D B₀) x (B₀.normal x) t

/-- Every generator, with initial tangent T − N, must meet the reference
front. It must stay on the incoming boundary through the crossing and for
at least A more affine units. Only the origin of affine time is shifted. -/
def reachesLength (B₀ B : Cut a) (A : ℝ) : Prop :=
  closure B₀.region ⊆ B.region ∧
  ∀ x ∈ frontier B.region, ∃ s : ℝ, 0 < s ∧
    onFront D (outgoingFront D B₀) x (-B.normal x) s ∧
    ∀ t ∈ Ioo 0 (s + A), onFront D (incomingFront D B) x (-B.normal x) t

/-- Christodoulou's affine completeness test for future null infinity. -/
def completeFutureNullInfinity : Prop :=
  ∃ B₀ : Cut a, completeReference D B₀ ∧
    ∀ A : ℝ, 0 < A → ∃ B : Cut a, reachesLength D B₀ B A

/-- Existence and the assertion for every representative of the MGHD.
The manifold types and the comparison developments live in Type 0. -/
def censored (b : Data) : Prop :=
  (∃ E : Development b, IsMaximalDevelopment.{0, 0, 0, 0, 0} E) ∧
  ∀ E : Development b, IsMaximalDevelopment.{0, 0, 0, 0, 0} E →
    completeFutureNullInfinity E

/-- In the weighted smooth topology on vacuum data on ℝ³, a dense Gδ
consists of data with complete future null infinity in their MGHD. -/
def Claim.weakCosmicCensorship : Prop :=
  ∃ G : Set Data, IsGδ G ∧ Dense G ∧ ∀ b ∈ G, censored b

end TruthMines.Results.WeakCosmicCensorship
