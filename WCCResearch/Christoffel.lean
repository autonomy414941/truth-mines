module
public import WCCResearch.JetConvergence
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.ChartData
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.CovariantSecondTensor
import Mathlib.Tactic.Linarith

/-!
# The native connection as a smooth function of the metric first jet

Use the inverse of the metric as a linear operator into the dual.
Neither a connection nor its chart derivative is an extra coordinate of the topology.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]

local notation "I" => 𝓘(ℝ,E)
local notation "TS" => TangentSpace I
local notation "IdChart" => OpenPartialHomeomorph.refl E
local notation "Conn" => CovariantDerivative I E (TangentSpace I : E → Type _)
local notation "Met" => PseudoRiemannianMetric I E
local notation "Pairing" => (fun x : E => TS x →L[ℝ] TS x →L[ℝ] ℝ)

abbrev Bi (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ
abbrev LinearNormed (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := X →L[ℝ] Y
abbrev Grad (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := LinearNormed E (Bi E)

abbrev OneJet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Bi E × (Grad E)

def lower (u v : E) (D : Grad E) : E →L[ℝ] ℝ :=
  (1/2:ℝ) • (D u v + (D v).flip u -
    (ContinuousLinearMap.apply ℝ ℝ v).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).comp D))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem lower_apply (u v w : E) (D : Grad E) :
    lower u v D w = (1/2:ℝ) * (D u v w + D v w u - D w u v) := rfl

def gamma (u v : E) (z : OneJet E) : E :=
  z.1.inverse (lower u v z.2)

def oneJet (f : E → Bi E) (p : E) : OneJet E := (f p, fderiv ℝ f p)

omit [CompleteSpace E] in
theorem lower_smooth (u v : E) : ContDiff ℝ ∞ (lower u v) := by
  apply contDiff_clm_apply_iff.mpr
  intro w
  have app (a b c : E) : ContDiff ℝ ∞ (fun D : Grad E => D a b c) :=
    ((contDiff_id.clm_apply (contDiff_const (c := a))).clm_apply
       (contDiff_const (c := b))).clm_apply (contDiff_const (c := c))
  simp_rw [lower_apply]
  exact contDiff_const.mul (((app u v w).add (app v w u)).sub (app w u v))

theorem gamma_smooth (u v : E) {z : OneJet E} (h : z.1.IsInvertible) :
    ContDiffAt ℝ ∞ (gamma u v) z := by
  have hi : ContDiffAt ℝ ∞ (fun y : OneJet E => y.1.inverse) z :=
    h.contDiffAt_map_inverse.comp z contDiffAt_fst
  exact hi.clm_apply (((lower_smooth u v).comp contDiff_snd).contDiffAt)

def modelField (g : Met) : E → Bi E := fun x => g.form x

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem idChart_mem : IdChart ∈ IsManifold.maximalAtlas I ∞ E := by
  rw [← chartAt_self_eq (x := (0:E))]
  exact IsManifold.chart_mem_maximalAtlas _

theorem idChart_field (u p : E) : AtlasChart.field IdChart u p = u := by
  have h := AtlasChart.push_field IdChart idChart_mem u
    (show p ∈ (IdChart).source from Set.mem_univ _)
  change mfderiv I I (@id E) p (AtlasChart.field IdChart u p) = u at h
  rw [mfderiv_id] at h
  exact h

theorem model_in_chart (g : Met) : AtlasChart.metricInChart g IdChart = modelField g := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change g.form p (AtlasChart.field IdChart u p) (AtlasChart.field IdChart v p) = _
  rw [idChart_field,idChart_field]
  rfl

theorem model_smooth (g : Met) : ContDiff ℝ ∞ (modelField g) := by
  rw [← model_in_chart,← contDiffOn_univ]
  exact AtlasChart.metricInChart_smooth g IdChart idChart_mem

theorem gamma_actual (g : Met) (C : Conn) (hc : g.Compatible C) (ht : C.torsion = 0)
    (p u v : E) :
    C (AtlasChart.field IdChart v) p u = gamma u v (oneJet (modelField g) p) := by
  have hi : (modelField g p).IsInvertible := g.form_isInvertible p
  apply hi.injective
  change modelField g p (C (AtlasChart.field IdChart v) p u) =
    modelField g p ((modelField g p).inverse (lower u v (fderiv ℝ (modelField g) p)))
  rw [hi.self_apply_inverse]
  apply ContinuousLinearMap.ext
  intro w
  have hz : p ∈ (IdChart).target := Set.mem_univ _
  have h := AtlasChart.koszul IdChart idChart_mem g C hc ht
    (show p ∈ (IdChart).source from Set.mem_univ _) u v w
  have hrate (a b c : E) :
      g.metricRate (AtlasChart.field IdChart a) (AtlasChart.field IdChart b)
        (AtlasChart.field IdChart c) p = fderiv ℝ (modelField g) p a b c := by
    rw [← model_in_chart]
    exact AtlasChart.metricRate_chart g IdChart idChart_mem hz a b c
  rw [hrate,hrate,hrate,idChart_field,idChart_field] at h
  rw [lower_apply]
  change 2 * modelField g p (C (AtlasChart.field IdChart v) p u) w = _ at h
  linarith

end Weighted
end TruthMines.Results.WeakCosmicCensorship
