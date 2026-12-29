module

public import TruthMines.Results.NullFaceAttachment.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The metric of the extension agrees with the smooth metric on the overlap -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open scoped Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "Iₑ" => 𝓘(ℝ, Event)

namespace Atlas

open Chart
attribute [local instance] Chart.formSpace Chart.formGroup

variable {M N : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N] [ConnectedSpace N]
  {G : LorentzianMetric I₄ M} {G' : ContinuousLorentzianMetric4 N} {ι : M → N}

lemma frame_sum {e : OpenPartialHomeomorph M Vec4} (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ e.source) (U V : TangentSpace I₄ p) :
    G.form p U V = ∑ i, ∑ j, metricInChart4 G.toPseudoRiemannianMetric e (e p) i j *
      (mvfderiv I₄ e p U) i * (mvfderiv I₄ e p V) j := by
  obtain ⟨B,hB,hc⟩ := exists_chartBasis4 e he hp
  have hsum : G.form p (∑ i, B.equivFun U i • B i) (∑ j, B.equivFun V j • B j) =
      ∑ i, ∑ j, G.form p (B i) (B j) * B.equivFun U i * B.equivFun V j := by
    simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [B.sum_equivFun,B.sum_equivFun] at hsum
  apply hsum.trans
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold metricInChart4
  rw [e.left_inv hp,hB,hB,hc,hc]

variable (H : IsProperC0Extension4 G G' ι)
  {c : OpenPartialHomeomorph N Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ N)
  (x : M)

lemma pull_eq {z : Vec4} (hz : z ∈ (pullbackChart4 H c hc x).target) :
    cMetricInChart4 G' c z = metricInChart4 G.toPseudoRiemannianMetric (pullbackChart4 H c hc x) z := by
  let e := pullbackChart4 H c hc x
  have hx := e.map_target hz
  have he : ι (e.symm z) = c.symm z := pullbackChart4_symm_ι H c hc x hz
  have hF (i : Fin 4) := mfderiv_ι_field_pullbackChart4 H c hc x hx (basisVec4 i)
  ext i j
  unfold cMetricInChart4 ContinuousLorentzianMetric.chartComponents metricInChart4
  rw [← H.isometry,hF,hF,he]

lemma chart_smooth {z : Vec4} (hz : z ∈ (pullbackChart4 H c hc x).target) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => cMetricInChart4 G' c y i j) z := by
  let e := pullbackChart4 H c hc x
  have h := pullbackChart4_mem_maximalAtlas H c hc x
  apply (metricInChart4_contDiffAt G.toPseudoRiemannianMetric e h i j hz).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hz] with y hy
  exact congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) (pull_eq H hc x hy)

end Atlas

end TruthMines.Results.NullFaceAttachment
