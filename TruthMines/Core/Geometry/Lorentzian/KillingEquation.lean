module

public import TruthMines.Core.Geometry.Lorentzian.LeviCivitaChart
public import Mathlib.Tactic.Abel

/-!
# The intrinsic Killing equation
For a smooth semi-Riemannian metric on a genuine Mathlib tangent bundle, its metric Lie
derivative equals twice the usual symmetric part of the covariant derivative of the field.
The Killing condition includes differentiability of the field at every tested point.
See S. Carroll, *Lecture Notes on General Relativity*, §5, (5.33), (5.41)–(5.42).
No flow, completeness, or Killing extension is assumed or asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (g : PseudoRiemannianMetric I M)

/-- Lie differentiation of the metric, defined by actual field derivations and brackets. -/
def lieMetric (K X Y : TangentField I M) (p : M) : ℝ :=
  g.metricRate K X Y p - g.form p (VectorField.mlieBracket I K X p) (Y p) -
    g.form p (X p) (VectorField.mlieBracket I K Y p)

/-- The deformation pairing, without the sometimes customary factor one half. -/
def deformation (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (K : TangentField I M) (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  let L := (g.form p).comp (D K p)
  L + L.flip

theorem lieMetric_eq_deformation (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0) (K X Y : TangentField I M) (p : M)
    (hK : MDiffAt (T% K) p) (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    g.lieMetric K X Y p = g.deformation D K p (X p) (Y p) := by
  have h1 := (D.torsion_eq_zero_iff.mp ht hK hX)
  have h2 := (D.torsion_eq_zero_iff.mp ht hK hY)
  unfold lieMetric metricRate
  rw [hg p X Y hX hY (K p), ←h1, ←h2]
  simp only [map_sub,sub_apply]
  change _ = g.form p (D K p (X p)) (Y p) + g.form p (D K p (Y p)) (X p)
  rw [g.symmetric p (X p) (D Y p (K p)),g.symmetric p (X p) (D K p (Y p))]
  abel

/-- A first-order Killing field is differentiable at every point under consideration, and its
metric Lie derivative annihilates all differentiable local tangent-field tests. -/
def IsIntrinsicKillingOn (g : PseudoRiemannianMetric I M) (K : TangentField I M) (s : Set M) : Prop :=
  (∀ p ∈ s, MDiffAt (T% K) p) ∧ ∀ p ∈ s, ∀ X Y : TangentField I M, MDiffAt (T% X) p → MDiffAt (T% Y) p → g.lieMetric K X Y p = 0
/-- The Killing equation: vanishing of the field Lie derivative on all local tests is
equivalent to the vanishing of the symmetrized covariant derivative as a bilinear form. -/
theorem isIntrinsicKillingOn_iff_deformation (g : PseudoRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0) (K : TangentField I M) (s : Set M)
    (hK : ∀ p ∈ s, MDiffAt (T% K) p) :
    g.IsIntrinsicKillingOn K s ↔ ∀ p ∈ s, g.deformation D K p = 0 := by
  constructor
  · intro h p hp
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    let X := FiberBundle.extend E u
    let Y := FiberBundle.extend E v
    have dX := FiberBundle.mdifferentiableAt_extend I E u
    have dY := FiberBundle.mdifferentiableAt_extend I E v
    have l := (g.lieMetric_eq_deformation D hg ht K X Y p (hK p hp) dX dY).symm.trans
      (h.2 p hp X Y dX dY)
    simpa [X, Y] using l
  · intro h
    refine ⟨hK, ?_⟩
    intro p hp X Y dX dY
    rw [g.lieMetric_eq_deformation D hg ht K X Y p (hK p hp) dX dY, h p hp]
    rfl

end TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric
