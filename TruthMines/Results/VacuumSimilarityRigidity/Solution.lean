module

public import TruthMines.Results.VacuumSimilarityRigidity.Statement
import TruthMines.Results.VacuumSimilarityRigidity.MetricTangent
import TruthMines.Results.VacuumSimilarityRigidity.FlatConeZooms

/-! # No nonflat connection tangent in a slowly varying vacuum interior -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity

namespace ConeExample
open AtlasConnection
open scoped RealInnerProductSpace
local notation "I₄" => 𝓘(ℝ, V)
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0

/-- Joint satisfiability of the geometric, optical, vacuum, chart and
limit hypotheses. The collar is active on every zoom. -/
private theorem flat_example :
    ∃ (g : LorentzianMetric I₄ V)
      (D : CovariantDerivative I₄ V (TangentSpace I₄ : V → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
      (hs : ∀ U : Set V, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
      (_ : ∀ p, ricciTensor D hs ht p = 0) (r : Region g D) (z : Zooms r)
      (e : OpenPartialHomeomorph V V), e ∈ IsManifold.maximalAtlas I₄ ∞ V ∧
      patch ⊆ e.target ∧ (∀ n, ∃ y ∈ patch, (z.e n).symm y ∈ r.collar.side) ∧
      Profile (chartGram g.toPseudoRiemannianMetric e) ∧
      MetricLimit g z.e (chartGram g.toPseudoRiemannianMetric e) ∧
      StrongLimit (fun n => coefficients D (z.e n)) (coefficients D e) := by
  have hp := chart_profile flat (ConeExample.atlas 0) (subset_univ _)
  refine ⟨flat, ∂₀, compatible, chosenFlat_torsion, chosenFlat_model_contMDiffOn,
    chosenFlat_model_ricci_zero, region, zooms, chart 0, ConeExample.atlas 0, subset_univ _,
    intersects_side, hp, metric_limit, ?_⟩
  exact metric_strong compatible chosenFlat_torsion chosenFlat_model_contMDiffOn
    zooms.atlas zooms.covers hp metric_limit (coefficients ∂₀ (chart 0)) fun a i b _ hy =>
      chart_symbols flat (ConeExample.atlas 0) compatible chosenFlat_torsion a i b
        (show _ ∈ (chart 0).target from (zooms.covers 0 hy))

end ConeExample

public theorem noNonflatTangent.{u,v} : Claim.noNonflatTangent.{u,v} := by
  choose ε pos gap using profile_radius
  refine ⟨ε,pos,?_⟩
  intro X _ _ _ _ g D hc ht hs hr r z
  have visits (A : Symbols) :=
    gap A (fun n => coefficients D (z.e n)) (zoom_regular hs r z)
      (fun a b i j _ hψ => weak_vanishes hs ht hc hr r z a b i j hψ)
  have weak (A : Symbols) (h : StrongLimit (fun n => coefficients D (z.e n)) A) : Flat A :=
    visits A (fun a i b => (h a i b).1) (h.recurs (pos A))
  refine ⟨visits, ?_, ?_⟩
  · intro H hH h
    have lim := metric_strong hc ht hs z.atlas z.covers hH h (modelSymbols H)
      (fun _ _ _ _ _ => rfl)
    exact classical_flat_profile hH (weak _ lim)
  intro Y _ _ _ g' D' hc' ht' hs' e' he' hcov' h y hy
  have lim := metric_strong hc ht hs z.atlas z.covers (chart_profile g' he' hcov') h
    (coefficients D' e')
    (fun a i b _ hx => chart_symbols g' he' hc' ht' a i b (hcov' hx))
  exact smooth_flat hs' ht' he' hcov' (weak _ lim) hy

end TruthMines.Results.VacuumSimilarityRigidity
