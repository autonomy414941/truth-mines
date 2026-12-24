module

public import TruthMines.Core.Geometry.Lorentzian.CauchySurface
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Piecewise smooth causal and chronological relations

A finite smooth piece has genuine tangent derivatives up to each end of its
parameter interval, so different pieces may meet with different tangents. The
native time orientation and Lorentzian cone select its causal character.
The transitive closures encode the finite concatenations in the usual
piecewise smooth chronology and causality; the causal relation includes
reflexivity, without counting constant curves as nonzero causal pieces.

See Kunzinger and Steinbauer, *Lorentzian Geometry*, section 3.1.
-/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
noncomputable section
set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : LorentzianMetric I M}

/-- One actual smooth curve piece, with its endpoint derivatives defined by
smooth extensions at the two parameter ends. -/
structure SmoothCurvePiece (I : ModelWithCorners ℝ E H) (p q : M) where
  start : ℝ
  finish : ℝ
  ordered : start < finish
  curve : ℝ → M
  start_eq : curve start = p
  finish_eq : curve finish = q
  smooth : ∀ t ∈ Icc start finish, ContMDiffAt 𝓘(ℝ,ℝ) I ∞ curve t

namespace SmoothCurvePiece

variable {p q : M}

/-- Restrict a smooth piece to a smaller nondegenerate parameter interval. -/
def restrict (c : SmoothCurvePiece I p q) {a b : ℝ}
    (ha : c.start ≤ a) (hb : b ≤ c.finish) (hab : a < b) :
    SmoothCurvePiece I (c.curve a) (c.curve b) where
  start := a
  finish := b
  ordered := hab
  curve := c.curve
  start_eq := rfl
  finish_eq := rfl
  smooth := fun t ht => c.smooth t ⟨ha.trans ht.1,ht.2.trans hb⟩

/-- This directly uses the existing intrinsic future timelike curve predicate. -/
def IsFutureTimelike (c : SmoothCurvePiece I p q) (T : TimeOrientation G) : Prop :=
  T.IsFutureTimelikeCurveOn (Icc c.start c.finish) c.curve

/-- Both one-sided tangents of a junction are future causal and nonzero. -/
def IsFutureCausal (c : SmoothCurvePiece I p q) (T : TimeOrientation G) : Prop :=
  ∀ t ∈ Icc c.start c.finish, G.FutureCausalAt (T.field (c.curve t))
    (curveVelocity (I := I) c.curve t) ∧ curveVelocity (I := I) c.curve t ≠ 0

theorem IsFutureTimelike.isFutureCausal {c : SmoothCurvePiece I p q}
    {T : TimeOrientation G} (h : c.IsFutureTimelike T) : c.IsFutureCausal T := by
  intro t ht
  obtain ⟨timelike,orient⟩ := h.2 t ht
  refine ⟨⟨timelike.le,orient.le⟩,?_⟩
  intro zero
  simp [zero] at timelike

theorem IsFutureTimelike.restrict {c : SmoothCurvePiece I p q}
    {T : TimeOrientation G} (h : c.IsFutureTimelike T) {a b : ℝ}
    (ha : c.start ≤ a) (hb : b ≤ c.finish) (hab : a < b) :
    (c.restrict ha hb hab).IsFutureTimelike T :=
  h.mono (fun _ ht => ⟨ha.trans ht.1,ht.2.trans hb⟩)

end SmoothCurvePiece

namespace TimeOrientation

variable (T : TimeOrientation G)

/-- The single-piece timelike relation. -/
def TimelikePiece (p q : M) : Prop :=
  ∃ c : SmoothCurvePiece I p q, c.IsFutureTimelike T

/-- The single-piece nonzero causal relation. -/
def CausalPiece (p q : M) : Prop :=
  ∃ c : SmoothCurvePiece I p q, c.IsFutureCausal T

/-- Chronology is a nonempty finite concatenation of future timelike pieces. -/
def Chronological (p q : M) : Prop :=
  Relation.TransGen T.TimelikePiece p q

/-- Causal precedence includes the trivial path and all finite causal paths. -/
def Causal (p q : M) : Prop :=
  Relation.ReflTransGen T.CausalPiece p q

variable {T} {p q r : M}

theorem TimelikePiece.chronological (h : T.TimelikePiece p q) :
    T.Chronological p q := Relation.TransGen.single h

theorem TimelikePiece.causalPiece (h : T.TimelikePiece p q) :
    T.CausalPiece p q := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.isFutureCausal⟩

theorem Chronological.trans (h : T.Chronological p q) (k : T.Chronological q r) :
    T.Chronological p r := Relation.TransGen.trans h k

theorem Causal.trans (h : T.Causal p q) (k : T.Causal q r) :
    T.Causal p r := Relation.ReflTransGen.trans h k

theorem Chronological.causal (h : T.Chronological p q) : T.Causal p q := by
  induction h with
  | single h => exact Relation.ReflTransGen.single h.causalPiece
  | tail _ h ih => exact Relation.ReflTransGen.tail ih h.causalPiece

/-- Any chronological pair has a genuine intermediate chronological point. -/
theorem Chronological.exists_between (h : T.Chronological p q) :
    ∃ z, T.Chronological p z ∧ T.Chronological z q := by
  induction h with
  | single h =>
    obtain ⟨c,hc⟩ := h
    let t := (c.start+c.finish)/2
    have ht₁ : c.start < t := by dsimp [t]; linarith [c.ordered]
    have ht₂ : t < c.finish := by dsimp [t]; linarith [c.ordered]
    have h₁ : T.TimelikePiece (c.curve c.start) (c.curve t) :=
      ⟨c.restrict le_rfl ht₂.le ht₁, hc.restrict le_rfl ht₂.le ht₁⟩
    have h₂ : T.TimelikePiece (c.curve t) (c.curve c.finish) :=
      ⟨c.restrict ht₁.le le_rfl ht₂, hc.restrict ht₁.le le_rfl ht₂⟩
    rw [c.start_eq] at h₁
    rw [c.finish_eq] at h₂
    exact ⟨c.curve t,h₁.chronological,h₂.chronological⟩
  | @tail y z h k _ => exact ⟨y,h,k.chronological⟩

variable (T)

/-- Chronological future of any subset of the spacetime. -/
def chronologicalFuture (A : Set M) : Set M := {q | ∃ p ∈ A, T.Chronological p q}

/-- Chronological past of any subset of the spacetime. -/
def chronologicalPast (A : Set M) : Set M := {p | ∃ q ∈ A, T.Chronological p q}

/-- Causal future of any subset of the spacetime. -/
def causalFuture (A : Set M) : Set M := {q | ∃ p ∈ A, T.Causal p q}

/-- Causal past of any subset of the spacetime. -/
def causalPast (A : Set M) : Set M := {p | ∃ q ∈ A, T.Causal p q}

end TimeOrientation
end
end TruthMines.Core.Geometry.Lorentzian
