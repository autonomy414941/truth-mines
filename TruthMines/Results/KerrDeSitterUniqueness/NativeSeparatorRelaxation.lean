module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorSpace
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lower semicontinuous relaxation in the true separator metric

The metric relaxation is equal to the infimum of the limiting inferior
costs of all convergent sequences of regular approximants. We prove its
lower semicontinuity, and the compact sublevel theorem after actual
total boundedness of the regular cost sublevels has been established.
The latter is a separate geometric step of the planar perimeter proof.
-/

@[expose] public section
set_option autoImplicit false
open Set Filter
open scoped ENNReal Topology
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

variable {X : Type*} [MetricSpace X]

/-- The relaxation of a cost defined on the regular approximants A,
using strictly positive metric neighborhoods. No approximation or
compactness assumption is built into the cost. -/
def relaxedCost (A : Set X) (P : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r}, ⨅ y : {y : X // y ∈ A ∧ dist y x < r.val}, P y.val

private theorem neighborhoodCost_le_relaxed (A : Set X) (P : X → ℝ≥0∞) (x : X)
    {r : ℝ} (hr : 0 < r) :
    (⨅ y : {y : X // y ∈ A ∧ dist y x < r}, P y.val) ≤ relaxedCost A P x :=
  le_iSup (fun t : {t : ℝ // 0 < t} ↦
    ⨅ y : {y : X // y ∈ A ∧ dist y x < t.val}, P y.val) ⟨r,hr⟩

/-- If a number is strictly above the relaxed cost, each neighborhood
contains a regular approximant whose cost is strictly below that number. -/
theorem relaxedCost_approx {A : Set X} {P : X → ℝ≥0∞} {x : X} {c : ℝ≥0∞}
    (hc : relaxedCost A P x < c) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ A, dist y x < r ∧ P y < c := by
  have h := (neighborhoodCost_le_relaxed A P x hr).trans_lt hc
  obtain ⟨y, hy⟩ := iInf_lt_iff.mp h
  exact ⟨y.val,y.property.1,y.property.2,hy⟩

/-- Any particular convergent sequence of regular approximants has
limiting inferior cost at least the relaxation. -/
theorem relaxedCost_le_liminf {A : Set X} {P : X → ℝ≥0∞} {x : X}
    {u : ℕ → X} (hu : ∀ n, u n ∈ A) (hlim : Tendsto u atTop (𝓝 x)) :
    relaxedCost A P x ≤ liminf (P ∘ u) atTop := by
  apply iSup_le
  intro r
  have hnear : ∀ᶠ n in atTop, dist (u n) x < r.val :=
    (Metric.tendsto_nhds.mp hlim) _ r.property
  exact le_liminf_of_le (h := by
    filter_upwards [hnear] with n hn
    exact iInf_le (fun y : {y : X // y ∈ A ∧ dist y x < r.val} ↦ P y.val)
      ⟨u n, hu n, hn⟩)

/-- The relaxation is exactly the infimum of the sequential liminf
costs (including the possibility that no approximating sequence exists).
This is the sequential definition used for relaxed separator length. -/
theorem relaxedCost_eq_iInf_liminf (A : Set X) (P : X → ℝ≥0∞) (x : X) :
    relaxedCost A P x =
      ⨅ u : {u : ℕ → X // (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x)},
        liminf (P ∘ u.val) atTop := by
  apply le_antisymm
  · exact le_iInf fun u ↦ relaxedCost_le_liminf u.property.1 u.property.2
  · apply le_of_forall_gt
    intro c hc
    obtain ⟨c',hc',hcc'⟩ := exists_between hc
    have h (n : ℕ) := relaxedCost_approx hc'
      (show 0 < (1:ℝ) / (n+1:ℝ) by positivity)
    choose u hu hd hp using h
    have hlim : Tendsto u atTop (𝓝 x) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hd n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine (iInf_le (fun v : {v : ℕ → X // (∀ n, v n ∈ A) ∧ Tendsto v atTop (𝓝 x)} ↦
      liminf (P ∘ v.val) atTop) ⟨u,hu,hlim⟩).trans_lt ?_
    exact ((liminf_le_limsup : liminf (P ∘ u) atTop ≤ limsup (P ∘ u) atTop).trans (limsup_le_of_le (h := Eventually.of_forall fun n ↦ (hp n).le))).trans_lt hcc'

/-- At a regular approximant, the original cost bounds its relaxation. -/
theorem relaxedCost_le_of_mem {A : Set X} {P : X → ℝ≥0∞} {x : X} (hx : x ∈ A) :
    relaxedCost A P x ≤ P x := by
  apply iSup_le
  intro r
  exact iInf_le (fun y : {y : X // y ∈ A ∧ dist y x < r.val} ↦ P y.val)
    ⟨x, hx, by simpa using r.property⟩

/-- Every finite relaxed cost has a recovery sequence of regular
approximants with convergent cost, as used when interpolating relaxed
regions. -/
theorem relaxedCost_recovery {A : Set X} {P : X → ℝ≥0∞} {x : X}
    (hfin : relaxedCost A P x < ⊤) :
    ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x) ∧
      Tendsto (P ∘ u) atTop (𝓝 (relaxedCost A P x)) := by
  let ε : ℕ → ℝ := fun n ↦ 1/(n+1:ℝ)
  have hp (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlt (n : ℕ) : relaxedCost A P x < relaxedCost A P x + ENNReal.ofReal (ε n) :=
    ENNReal.lt_add_right hfin.ne (ENNReal.ofReal_pos.mpr (hp n)).ne'
  choose u hu hd hc using fun n ↦ relaxedCost_approx (hlt n) (hp n)
  have hlim : Tendsto u atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hd n).le) ht)
  refine ⟨u,hu,hlim,?_⟩
  have hbt : Tendsto (fun n ↦ relaxedCost A P x + ENNReal.ofReal (ε n)) atTop
      (𝓝 (relaxedCost A P x)) := by
    simpa using tendsto_const_nhds.add (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
  apply tendsto_of_le_liminf_of_limsup_le (relaxedCost_le_liminf hu hlim)
  apply le_of_forall_gt
  intro c hcc
  obtain ⟨c',hc',hcc'⟩ := exists_between hcc
  refine (limsup_le_of_le (h := ?_)).trans_lt hcc'
  filter_upwards [hbt.eventually (gt_mem_nhds hc')] with n hn
  exact ((hc n).trans hn).le

/-- The relaxation is lower semicontinuous on the entire metric space,
without assuming regular approximants are dense. -/
theorem relaxedCost_lowerSemicontinuous (A : Set X) (P : X → ℝ≥0∞) :
    LowerSemicontinuous (relaxedCost A P) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  apply IsSeqClosed.isClosed
  intro u x hu hlim
  change relaxedCost A P x ≤ c
  apply iSup_le
  intro r
  have hhalf : 0 < r.val / 2 := half_pos r.property
  have hnear : ∀ᶠ n in atTop, dist (u n) x < r.val / 2 :=
    (Metric.tendsto_nhds.mp hlim) _ hhalf
  obtain ⟨n,hn⟩ := hnear.exists
  calc
    (⨅ y : {y : X // y ∈ A ∧ dist y x < r.val}, P y.val)
        ≤ ⨅ y : {y : X // y ∈ A ∧ dist y (u n) < r.val / 2}, P y.val := by
          apply le_iInf
          intro y
          have hy : dist y.val x < r.val :=
            (dist_triangle y.val (u n) x).trans_lt (by linarith [y.property.2])
          exact iInf_le (fun z : {z : X // z ∈ A ∧ dist z x < r.val} ↦ P z.val)
            ⟨y.val, y.property.1, hy⟩
    _ ≤ relaxedCost A P (u n) := neighborhoodCost_le_relaxed A P (u n) hhalf
    _ ≤ c := hu n

/-- Actual geometric total boundedness at any larger cost bound implies
compactness of the relaxed smaller sublevel in a complete region space.
The finite net/geometry hypothesis is explicit, not asserted as part
of the definition of a perimeter. -/
theorem relaxedCost_sublevel_compact [CompleteSpace X] (A : Set X) (P : X → ℝ≥0∞)
    {c C : ℝ≥0∞} (hc : c < C)
    (hbound : TotallyBounded {y | y ∈ A ∧ P y ≤ C}) :
    IsCompact {x | relaxedCost A P x ≤ c} := by
  let B := {y | y ∈ A ∧ P y ≤ C}
  have hcl : IsCompact (closure B) :=
    hbound.closure.isCompact_of_isComplete isClosed_closure.isComplete
  apply hcl.of_isClosed_subset ((relaxedCost_lowerSemicontinuous A P).isClosed_preimage c)
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro r hr
  obtain ⟨y,hy,hnear,hP⟩ := relaxedCost_approx (lt_of_le_of_lt hx hc) hr
  exact ⟨y,⟨hy,hP.le⟩,by simpa [dist_comm] using hnear⟩

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator
