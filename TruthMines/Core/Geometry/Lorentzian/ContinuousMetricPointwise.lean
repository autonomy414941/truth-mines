module

public import TruthMines.Core.Geometry.Lorentzian.ContinuousMetric
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver

/-!
# Pointwise geometry of a continuous Lorentzian metric

At a single point the actual tangent bilinear form gives a constant Lorentzian
metric on the tangent model vector space. This identifies the pointwise
algebra of the continuous metric with the established observer-frame and
causal-cone theorems, without imposing smoothness on the original metric.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle
open scoped Manifold ContDiff

namespace TruthMines.Core.Geometry.Lorentzian.ContinuousLorentzianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (g : ContinuousLorentzianMetric I M)

/-- The constant metric on the model vector space defined by the form at the chosen point. -/
def tangentModel (x : M) : LorentzianMetric 𝓘(ℝ,E) E where
  form := fun _ => g.form x
  smooth_form := by
    intro p
    rw [contMDiffAt_section p]
    convert (contMDiffAt_const (c := g.form x)) using 1
    funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.inCoordinates, hom_trivializationAt_apply]
    rfl
  symmetric := fun _ => g.symmetric x
  nondegenerate := fun _ => g.nondegenerate x
  index_one := fun _ => g.index_one x

/-- Nonzero orthogonal directions to a timelike vector are spacelike. -/
theorem positive_perpendicular {x : M} {t u : TangentSpace I x}
    (ht : g.form x t t < 0) (hu : u ≠ 0) (horth : g.form x t u = 0) :
    0 < g.form x u u :=
  ObserverFrame.positive_perpendicular (g.tangentModel x) (x := (0 : E)) ht hu horth

/-- Timelike vectors in the same time cone have strictly negative pairing. -/
theorem timelike_same_cone {x : M} {t v₁ v₂ : TangentSpace I x}
    (ht : g.form x t t < 0) (hv₁ : g.form x v₁ v₁ < 0) (hv₂ : g.form x v₂ v₂ < 0)
    (htv₁ : g.form x t v₁ < 0) (hv₁v₂ : g.form x v₁ v₂ < 0) :
    g.form x t v₂ < 0 := by
  have hv₂_ne : v₂ ≠ 0 := fun h => by simp [h] at hv₂
  have hcross : g.form x v₁ t < 0 := by rwa [g.symmetric x v₁ t]
  exact (g.tangentModel x).pair_neg_of_future (x := (0 : E)) hv₁ ht hcross
    ⟨hv₂.le, hv₁v₂.le⟩ hv₂_ne

variable [FiniteDimensional ℝ E]

/-- Signed observer basis at a unit timelike vector, in any finite dimension. -/
theorem observer_basis_signed_indexed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (hdim : Module.finrank ℝ E = Fintype.card ι)
    {x : M} {t : TangentSpace I x} (ht : g.form x t t = -1) :
    ∃ b : Module.Basis ι ℝ (TangentSpace I x), b i₀ = t ∧
      ∀ i j, g.form x (b i) (b j) = if i = j then (if i = i₀ then -1 else 1) else 0 :=
  ObserverFrame.observer_basis_signed_indexed (g.tangentModel x) (x := (0 : E)) i₀ hdim ht

end TruthMines.Core.Geometry.Lorentzian.ContinuousLorentzianMetric
