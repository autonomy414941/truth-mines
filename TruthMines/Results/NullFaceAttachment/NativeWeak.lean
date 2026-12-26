module

public import TruthMines.Results.NullFaceAttachment.Transfer
public import TruthMines.Results.NullFaceAttachment.Weak
public import TruthMines.Results.NullFaceAttachment.NativeOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Distributional chart derivatives control the normalized one-sided integral -/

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
  {g : Optical} {Φ : OpenPartialHomeomorph Event M} {γ : ℝ → N}
  (H : IsProperC0Extension4 G G' ι) {c : OpenPartialHomeomorph N Vec4}
  (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ N) {k : Event ≃L[ℝ] Vec4}
  (hk : MapsTo k (closedBall (0:Event) 1) c.target)

local notation "e₀" => pullbackChart4 H c hc (Φ 0)
local notation "Y₀" => change Φ e₀ k

omit [T2Space N] [ConnectedSpace N] in
lemma entry_mem {K U : Set Vec4} (hK : IsCompact K) (hK' : K ⊆ c.target)
    (hU : IsOpen U) (hUK : U ⊆ K)
    (hs : ∀ z ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun x => cMetricInChart4 G' c x i j) z)
    (hw : HasWeakChartDerivativesInLpLoc4 2 G') (hc' : c ∈ IsManifold.maximalAtlas I₄ ∞ N)
    (i j a : Fin 4) : MemLp (entry (cMetricInChart4 G' c) i j a) 2 (volume.restrict U) := by
  obtain ⟨D,hD,hweak⟩ := hw c hc'
  have hL := hD K hK hK' a i j
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hI : IntegrableOn (D a i j) K := hL.integrable (by norm_num)
  have he := Weak.unique hU (fun z hz => hs z hz i j)
    (hI.mono_set hUK).locallyIntegrableOn (basisVec4 a)
    (fun φ hφ hφ' ht => by
      have ht' := hweak φ hφ hφ' (ht.trans (hUK.trans hK')) a i j
      simp only [smul_eq_mul]
      simpa only [mul_comm,neg_neg] using congrArg Neg.neg ht'.symm)
  apply (hL.mono_measure (Measure.restrict_mono hUK le_rfl)).ae_eq
  exact (ae_restrict_iff' hU.measurableSet).mpr he

include hk in
lemma one_sided (hw : HasWeakChartDerivativesInLpLoc4 2 G') :
    oneSided Y₀ (components k (cMetricInChart4 G' c)) := by
  let K := k '' closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image k.continuous
  have hU := k.isOpenMap (Y₀).target (Y₀).open_target
  have hUK : k '' (Y₀).target ⊆ K :=
    image_mono (fun y hy => ball_subset_closedBall (dest.mp hy).1)
  have hs : ∀ z ∈ k '' (Y₀).target, ∀ i j,
      ContDiffAt ℝ ∞ (fun x => cMetricInChart4 G' c x i j) z := by
    rintro _ ⟨y,hy,rfl⟩
    exact chart_smooth H hc (Φ 0) (dest.mp hy).2.1
  have hL := components_mem (k := k) (b := cMetricInChart4 G' c) (Y₀).open_target hs
    (entry_mem hK hk.image_subset hU hUK hs hw hc)
  have hi : IntegrableOn (fun y => ‖fderiv ℝ (components k (cMetricInChart4 G' c)) y‖^2)
      (Y₀).target :=
    MemLp.integrable_norm_pow (p := 2) (by norm_num; exact hL) (by norm_num)
  exact ⟨1,zero_lt_one,hi.mono_set inter_subset_left⟩

end Atlas

end TruthMines.Results.NullFaceAttachment
