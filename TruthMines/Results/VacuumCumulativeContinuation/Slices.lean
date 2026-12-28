module

public import TruthMines.Results.VacuumCumulativeContinuation.SideEstimate
public import TruthMines.Results.VacuumCumulativeContinuation.MagEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The slice norms and the deformation maximum -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

def curv (g : Sym2Field4) (j : ℕ) (t : ℝ) (x : Vec3) := curvNorm4 g j (point t x)
def fieldB (g : Sym2Field4) (t : ℝ) (x : Vec3) := magneticSize g (point t x)
def weight (g : Sym2Field4) (t : ℝ) (x : Vec3) := mass g (point t x)
abbrev energy := sliceCurvEnergy4
abbrev energySq := sliceCurvEnergySq4
def high (g : Sym2Field4) (t : ℝ) :=
  sSup ((fun x : Vec3 => observerDeformationNorm4 g (point t x)) '' ballAt t)

theorem curv_nn (g : Sym2Field4) (j : ℕ) (t : ℝ) (x : Vec3) :
    0 ≤ curv g j t x := Real.sqrt_nonneg _
theorem fieldB_nn (g : Sym2Field4) (t : ℝ) (x : Vec3) :
    0 ≤ fieldB g t x := Real.sqrt_nonneg _
theorem energy_nn (g : Sym2Field4) (j : ℕ) (t : ℝ) :
    0 ≤ energy g j t := Real.sqrt_nonneg _

theorem slice_sub (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    MapsTo (point t) (ballAt t) (windowAdmOpen4 W) :=
  fun _ hx => adm_pt W (cone_pt ht hx)

theorem on_slice (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R)
    {f : V → ℝ} (hf : ContinuousOn f (windowAdmOpen4 W)) :
    ContinuousOn (fun x => f (point t x)) (ballAt t) :=
  hf.comp (continuous_mkSpacetimePt4_slice t).continuousOn (slice_sub W ht)

theorem weight_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    ContinuousOn (weight (dev.pullbackMetric Φ) t) (ballAt t) :=
  on_slice W ht (windowAdmOpen4_props dev W).2.2.2.2.2.1.continuousOn

theorem curv_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) (j : ℕ) :
    ContinuousOn (curv (dev.pullbackMetric Φ) j t) (ballAt t) :=
  curvNorm4_continuousOn_slice dev W j ht

theorem fieldB_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    ContinuousOn (fieldB (dev.pullbackMetric Φ) t) (ballAt t) := by
  apply on_slice W ht (f := magneticSize (dev.pullbackMetric Φ))
  apply ContinuousOn.sqrt
  unfold mag2 inn
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  have hc (p : V) (hp : p ∈ windowAdmOpen4 W) :=
    (((window_region dev W).modes_rate hp 0).magnetic i j).regular.continuousAt
  exact (show ContinuousOn (fun p => magneticPart (dev.pullbackMetric Φ) p i j)
    (windowAdmOpen4 W) from fun p hp => (hc p hp).continuousWithinAt).mul
    (fun p hp => (hc p hp).continuousWithinAt)

theorem rate_cont {U : Set V} (h : Region g U) :
    ContinuousOn (observerDeformationNorm4 g) U := by
  have hs (K : Fin 2 → Idx) : ContDiffOn ℝ 1 (fun p => components g (deform g) p K) U :=
    smooth_view (e := adapted g) (fun i j => (h.axes i j).of_le (by simp)) (h.deform_reg 1) K
  have hc : ContinuousOn (fun q => Real.sqrt (∑ K, components g (deform g) q K ^ 2)) U :=
    (continuousOn_finsetSum _ (fun K _ => (hs K).continuousOn.pow 2)).sqrt
  refine hc.congr fun q hq => ?_
  rw [← h.deform_norm hq,genObserverNorm4,h.square_norm hq]
  rfl

theorem high_le_at (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R)
    {x : Vec3} (hx : x ∈ ballAt t) :
    let g := dev.pullbackMetric Φ
    observerDeformationNorm4 g (point t x) ≤ high g t :=
  le_csSup (((isCompact_closedBall _ _).image_of_continuousOn
    (on_slice W ht (rate_cont (window_region dev W)))).bddAbove) ⟨x,hx,rfl⟩

theorem high_nn (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    0 ≤ high (dev.pullbackMetric Φ) t :=
  (Real.sqrt_nonneg _).trans (high_le_at W ht (Metric.mem_closedBall_self (neg_nonneg.mpr ht.2.le)))

theorem high_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    ContinuousOn (high (dev.pullbackMetric Φ)) (Icc (-R) t) := by
  have hc := (continuousOn_windowDeformationMax4 dev W (neg_pos.mpr ht.2)
    (neg_le.mpr ht.1)).1
  rw [neg_neg] at hc
  exact hc

theorem curv_sq (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hp : p ∈ shrinkingCone4 R)
    (j : ℕ) :
    let g := dev.pullbackMetric Φ
    curvNorm4 g j p ^ 2 = curvNormSq4 g j p := by
  intro g
  have h := window_region dev W
  apply curvNorm4_sq
  unfold curvNormSq4
  rw [h.square_norm (adm_pt W hp)]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_sq (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R)
    (j : ℕ) :
    let g := dev.pullbackMetric Φ
    energy g j t ^ 2 = energySq g j t :=
  Real.sq_sqrt (sliceCurvEnergySq4_nonneg dev W j ht)

end TruthMines.Results.VacuumCumulativeContinuation
