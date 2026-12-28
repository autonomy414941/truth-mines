module
public import TruthMines.Results.VacuumCharacteristicRigidity.Statement
import TruthMines.Results.VacuumCharacteristicRigidity.ObserverRates
import TruthMines.Results.VacuumCharacteristicRigidity.RoundModel
import TruthMines.Results.VacuumSimilarityRigidity.Solution

/-! # Exclusion of a nonflat tangent with an uncontrolled transverse layer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField I₄ M} {A : Marking M}
  {S : Set M} {d ε : ℝ} {p : M}
variable (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn V ∞ D.toFun W)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0)

namespace Collapse
variable (r : Collapse g D)

include hs ht hc hr in
private theorem all_rates (p : M) (hp : p ∈ r.collar.side) :
    Rates g D r.observer r.collar.A r.c p := by
  by_cases h : -r.collar.A.w p / r.collar.A.r p ≤ r.collar.d^4
  · have sub := (subset_union_right : r.collar.S ⊆ r.collar.side ∪ r.collar.S)
    have hb := r.collar.layer.screenLayer.band r.collar.pair sub hs ht hc hr
    exact hb.rates r.collar.pair sub r.collar.layer r.smooth_T hs ht hr
      (r.collar.covers p hp h) r.collar.small
  · exact r.collar.outside p hp (lt_of_not_ge h)

private def affine : AffineCollar g D r.observer r.h r.s r.c r.domain where
  side := r.collar.side
  side_open := r.collar.side_open
  inside := r.collar.inside
  u := r.collar.A.u
  w := r.collar.A.w
  F := r.collar.A.F
  L := r.collar.A.L
  R := r.collar.A.R
  diff_u := fun p hp => r.collar.pair.diff_u p (.inl hp)
  diff_w := fun p hp => r.collar.pair.diff_w p (.inl hp)
  scales := fun p hp => r.collar.pair.scales p (.inl hp)
  null_frame := fun p hp => r.collar.pair.null_frame p (.inl hp)
  du := fun p hp => r.collar.pair.du p (.inl hp)
  dw := fun p hp => r.collar.pair.dw p (.inl hp)
  height := r.collar.height
  level := r.collar.level
  bounds := all_rates hs ht hc hr r

private def region : Region g D where
  domain := r.domain
  chart := r.chart
  observer := r.observer
  h := r.h
  s := r.s
  φ := r.φ
  c := r.c
  chart_ok := r.chart_ok
  domain_open := r.domain_open
  in_chart := r.in_chart
  smooth_T := r.smooth_T
  unit := r.unit
  smooth_h := r.smooth_h
  smooth_s := r.smooth_s
  smooth_φ := r.smooth_φ
  h_range := r.h_range
  s_pos := r.s_pos
  φ_range := r.φ_range
  base_compact := r.base_compact
  base_in_chart := r.base_in_chart
  truncate := r.truncate
  rate := r.rate
  collar := affine hs ht hc hr r
  core := r.core

end Collapse

open AtlasConnection TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

/-- All inputs, including a whole two-parameter family of points in the
layer and metric convergence, in a single smooth vacuum example.
The chart samples meet the optical side and can lie away from the face. -/
private theorem round_example :
    ∃ (g : LorentzianMetric I₄ V)
      (D : CovariantDerivative I₄ V (TangentSpace I₄ : V → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
      (hs : ∀ U : Set V, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
      (_ : ∀ p, ricciTensor D hs ht p = 0) (r : Collapse g D) (z : Samples r)
      (e : OpenPartialHomeomorph V V), e ∈ IsManifold.maximalAtlas I₄ ∞ V ∧
      patch ⊆ e.target ∧ (∀ n, ∃ y ∈ patch, (z.e n).symm y ∈ r.collar.side) ∧
      (∀ b c : ℝ, 0 < b → b < 1/32 → 0 < c → c ≤ r.collar.d^4 →
        ∃ x ∈ r.collar.side ∩ r.collar.S, r.collar.A.r x = b ∧
          -r.collar.A.w x / r.collar.A.r x = c) ∧
      Profile (chartGram g.toPseudoRiemannianMetric e) ∧
      MetricLimit g z.e (chartGram g.toPseudoRiemannianMetric e) :=
  ⟨ConeExample.flat,chosenFlat (E := V) (M := V),ConeExample.compatible,
   chosenFlat_torsion,chosenFlat_model_contMDiffOn,chosenFlat_model_ricci_zero,
   Round.model,Round.samples,ConeExample.chart 0,ConeExample.atlas 0,subset_univ _,
   Round.on_side,Round.realized,chart_profile ConeExample.flat (ConeExample.atlas 0)
     (subset_univ _),ConeExample.metric_limit⟩

public theorem noInteriorProfile.{u} : Claim.noInteriorProfile.{u} := by
  obtain ⟨δ,pos,h⟩ := noNonflatTangent.{u,0}
  refine ⟨δ,pos,?_⟩
  intro X _ _ _ _ g D hc ht hs hr r z
  let w : Zooms (Collapse.region hs ht hc hr r) :=
    ⟨z.e,z.C,z.pos,z.atlas,z.covers,z.location,z.separated,z.regular⟩
  obtain ⟨visits,metric,_⟩ := h g D hc ht hs hr _ w
  refine ⟨?_,metric⟩
  intro B hB curved
  by_contra hv
  exact curved (visits B hB hv)

end TruthMines.Results.VacuumCharacteristicRigidity
