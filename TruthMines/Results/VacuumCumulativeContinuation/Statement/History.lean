module

public import TruthMines.Results.VacuumSimilarityRigidity.Statement.Region
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Oriented vacuum atlases with a marked Cauchy hypersurface

This is the locally Lipschitz curve convention. We separate the cover and
its local tensors from the Cauchy condition, use Core coordinate curvature
in each chart, and use the same transition and curve predicates throughout.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Matrix
open scoped Manifold ContDiff Topology NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCumulativeContinuation

namespace Atlas

abbrev Idx := Fin 4
abbrev Col := Idx → ℝ
abbrev Mat := Matrix Idx Idx ℝ
abbrev Tensor := V → Mat
abbrev Space := EuclideanSpace ℝ (Fin 3)

def dx : Idx → (V → ℝ) → V → ℝ :=
  Coordinate.partialAlong (fun i => EuclideanSpace.single i 1)

def spatial (m : Mat) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => m i.succ j.succ

def vacuum (m : Tensor) (U : Set V) : Prop :=
  (∀ i j, ContDiffOn ℝ ∞ (fun q => m q i j) U) ∧
  (∀ q ∈ U, (m q).IsSymm ∧ (m q).det < 0 ∧
    (∃ v, dotProduct v ((m q).mulVec v) < 0) ∧
    (∃ E : Matrix Idx (Fin 3) ℝ, (Eᵀ * m q * E).PosDef) ∧
    ∀ i j, Coordinate.ricci (Coordinate.riemann dx (Coordinate.christoffel dx m)) q i j = 0)

def positive (f : V → V) (U : Set V) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ ∀ q ∈ U, 0 < LinearMap.det (fderiv ℝ f q).toLinearMap

def pull (f : V → V) (m : Tensor) (q : V) : Mat :=
  Matrix.of fun i j => ∑ a, ∑ b,
    m (f q) a b * dx i (fun y => f y a) q * dx j (fun y => f y b) q

def push (f : V → V) (q : V) (v : Col) : Col :=
  fun a => ∑ i, dx i (fun y => f y a) q * v i

variable {X : Type*} [TopologicalSpace X]
abbrev Chart (X : Type*) [TopologicalSpace X] := OpenPartialHomeomorph X V

def overlap (e g : Chart X) := e.symm ⁻¹' g.source ∩ e.target

/-- Smooth time-oriented vacuum spacetime in a covering atlas. -/
structure Presentation (X : Type*) [TopologicalSpace X] where
  charts : Set (Chart X)
  covers : ∀ p : X, ∃ e ∈ charts, p ∈ e.source
  changes : ∀ e ∈ charts, ∀ f ∈ charts, positive (f ∘ e.symm) (overlap e f)
  metric : Chart X → Tensor
  future : Chart X → V → Col
  equation : ∀ e ∈ charts, vacuum (metric e) e.target
  clock : ∀ e ∈ charts, (∀ i, ContDiffOn ℝ ∞ (fun q => future e q i) e.target) ∧
    ∀ q ∈ e.target, dotProduct (future e q) ((metric e q).mulVec (future e q)) < 0
  transition : ∀ e ∈ charts, ∀ f ∈ charts, ∀ q ∈ overlap e f,
    metric e q = pull (f ∘ e.symm) (metric f) q ∧
    future f (f (e.symm q)) = push (f ∘ e.symm) q (future e q)

variable (P : Presentation X)

def compatible (c : Chart X) : Prop :=
  ∀ e ∈ P.charts, positive (e ∘ c.symm) (overlap c e) ∧ positive (c ∘ e.symm) (overlap e c)

def form (Φ : V → X) (q : V) : Mat :=
  let e := Classical.choose (P.covers (Φ q))
  pull (e ∘ Φ) (P.metric e) q

def pairing (Φ : V → X) (q : V) (v : Col) :=
  let e := Classical.choose (P.covers (Φ q))
  ∑ i, ∑ j, P.metric e (e (Φ q)) i j * push (e ∘ Φ) q v i * P.future e (e (Φ q)) j

/-- All nondegenerate subintervals are parametrized in the same future
direction. On an interval with endpoints, the velocity test uses its interior. -/
def causal (I : Set ℝ) (γ : ℝ → X) : Prop :=
  ContinuousOn γ I ∧
  (∀ e ∈ P.charts, ∀ a b : ℝ, a ∈ I → a ≤ b → b ∈ I → MapsTo γ (Icc a b) e.source →
    ∃ K : ℝ≥0, LipschitzOnWith K (e ∘ γ) (Icc a b)) ∧
  ∀ e ∈ P.charts, ∀ᵐ t : ℝ ∂volume, t ∈ interior I → γ t ∈ e.source →
    let v : Col := fun i => deriv (fun u => e (γ u) i) t
    dotProduct v ((P.metric e (e (γ t))).mulVec v) ≤ 0 ∧
    dotProduct v ((P.metric e (e (γ t))).mulVec (P.future e (e (γ t)))) < 0

def reaches (p q : X) : Prop :=
  ∃ (a b : ℝ) (γ : ℝ → X), a < b ∧ causal P (Icc a b) γ ∧ γ a = p ∧ γ b = q

def cauchy (S₀ : Set X) : Prop :=
  (∀ p ∈ S₀, ∃ e : Chart X, compatible P e ∧ p ∈ e.source ∧
    e '' (e.source ∩ S₀) = {q ∈ e.target | q 0 = 0} ∧
    ∀ q ∈ e.target, q 0 = 0 → (spatial (form P e.symm q)).PosDef) ∧
  ∀ γ : ℝ → X, causal P univ γ → (¬∃ x, Tendsto γ atTop (𝓝 x)) →
    (¬∃ x, Tendsto γ atBot (𝓝 x)) → ∃! s, γ s ∈ S₀

def embedding {Y : Type*} [TopologicalSpace Y] (Q : Presentation Y) (ι : X → Y) : Prop :=
  Topology.IsOpenEmbedding ι ∧
  ∀ e ∈ P.charts, ∀ f ∈ Q.charts,
    let F := f ∘ ι ∘ e.symm
    let S := e.symm ⁻¹' (ι ⁻¹' f.source) ∩ e.target
    positive F S ∧ ∀ q ∈ S, P.metric e q = pull F (Q.metric f) q ∧
      dotProduct (push F q (P.future e q)) ((Q.metric f (F q)).mulVec (Q.future f (F q))) < 0

/-- Maximality among connected, Hausdorff, second countable smooth
oriented vacuum spacetimes retaining the given hypersurface as Cauchy. -/
def maximal.{u} {X : Type u} [TopologicalSpace X] (P : Presentation X) (S₀ : Set X) : Prop :=
  cauchy P S₀ ∧ ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ConnectedSpace Y] (Q : Presentation Y) (ι : X → Y),
    embedding P Q ι → cauchy Q (ι '' S₀) → Function.Surjective ι

end Atlas

end TruthMines.Results.VacuumCumulativeContinuation
