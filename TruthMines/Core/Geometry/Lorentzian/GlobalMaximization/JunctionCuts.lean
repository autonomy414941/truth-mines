module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AffinePieces
import Mathlib.Tactic.Linarith

/-! # Exact cuts at a junction

Preserve the original endpoint types and actual curves when cutting a
piece into its initial and terminal portions. The lengths sum exactly,
and both portions retain the actual causal tangent.
-/

@[expose] public noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {G : LorentzianMetric I M} {T : TimeOrientation G}
variable {p q : M}

namespace SmoothCurvePiece
variable (c : SmoothCurvePiece I p q)

def initialPart {t : ℝ} (ht : t ∈ Ioo c.start c.finish) : SmoothCurvePiece I p (c.curve t) :=
  ⟨c.start,t,ht.1,c.curve,c.start_eq,rfl,
    fun s hs => c.smooth s ⟨hs.1,hs.2.trans ht.2.le⟩⟩

def terminalPart {t : ℝ} (ht : t ∈ Ioo c.start c.finish) : SmoothCurvePiece I (c.curve t) q :=
  ⟨t,c.finish,ht.2,c.curve,rfl,c.finish_eq,
    fun s hs => c.smooth s ⟨ht.1.le.trans hs.1,hs.2⟩⟩

theorem causal_prefix (hc : c.IsFutureCausal T) {t : ℝ} (ht : t ∈ Ioo c.start c.finish) :
    (c.initialPart ht).IsFutureCausal T := fun s hs => hc s ⟨hs.1,hs.2.trans ht.2.le⟩

theorem causal_suffix (hc : c.IsFutureCausal T) {t : ℝ} (ht : t ∈ Ioo c.start c.finish) :
    (c.terminalPart ht).IsFutureCausal T := fun s hs => hc s ⟨ht.1.le.trans hs.1,hs.2⟩

/-- Exact interval additivity under cutting a genuine smooth piece. -/
theorem length_split {t : ℝ} (ht : t ∈ Ioo c.start c.finish) :
    (c.initialPart ht).properTime G+(c.terminalPart ht).properTime G = c.properTime G := by
  change (∫ s in c.start..t, c.properTimeSpeed G s) +
    (∫ s in t..c.finish, c.properTimeSpeed G s) = _
  exact intervalIntegral.integral_add_adjacent_intervals
    ((c.properTimeSpeed_continuousOn.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((c.properTimeSpeed_continuousOn.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2.le)

omit [IsManifold I ∞ M] in
/-- A terminal subpiece can be confined to any open neighborhood of its
terminal point by a strictly interior choice of its initial parameter. -/
theorem exists_terminal_cut {W : Set M} (oW : IsOpen W) (hq : q ∈ W) :
    ∃ t : ℝ, ∃ ht : t ∈ Ioo c.start c.finish,
      MapsTo (c.terminalPart ht).curve (Icc t c.finish) W := by
  have e := (c.smooth c.finish ⟨c.ordered.le,le_rfl⟩).continuousAt
  have h : c.curve ⁻¹' W ∈ 𝓝 c.finish := e.preimage_mem_nhds
    (oW.mem_nhds (c.finish_eq.symm ▸ hq))
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp h
  let d := min ε (c.finish-c.start)/2
  have dp : 0 < d := div_pos (lt_min ep (sub_pos.mpr c.ordered)) (by norm_num)
  have d1 : d < ε := by
    dsimp [d]
    linarith [min_le_left ε (c.finish-c.start)]
  have d2 : d < c.finish-c.start := by
    dsimp [d]
    linarith [min_le_right ε (c.finish-c.start),c.ordered]
  refine ⟨c.finish-d,⟨by linarith,by linarith⟩,?_⟩
  intro s hs
  apply sub
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.2)]
  linarith [hs.1]

omit [IsManifold I ∞ M] in
/-- An initial subpiece can be confined to any open neighborhood of its
initial point by a strictly interior choice of its final parameter. -/
theorem exists_initial_cut {W : Set M} (oW : IsOpen W) (hp : p ∈ W) :
    ∃ t : ℝ, ∃ ht : t ∈ Ioo c.start c.finish,
      MapsTo (c.initialPart ht).curve (Icc c.start t) W := by
  have e := (c.smooth c.start ⟨le_rfl,c.ordered.le⟩).continuousAt
  have h : c.curve ⁻¹' W ∈ 𝓝 c.start := e.preimage_mem_nhds
    (oW.mem_nhds (c.start_eq.symm ▸ hp))
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp h
  let d := min ε (c.finish-c.start)/2
  have dp : 0 < d := div_pos (lt_min ep (sub_pos.mpr c.ordered)) (by norm_num)
  have d1 : d < ε := by
    dsimp [d]
    linarith [min_le_left ε (c.finish-c.start)]
  have d2 : d < c.finish-c.start := by
    dsimp [d]
    linarith [min_le_right ε (c.finish-c.start),c.ordered]
  refine ⟨c.start+d,⟨by linarith,by linarith⟩,?_⟩
  intro s hs
  apply sub
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
  linarith [hs.2]

/-- A single genuine causal piece as an ambient witnessed chain. -/
def asChain (hc : c.IsFutureCausal T) : T.CausalChainWithin univ p q :=
  .snoc (.nil p (mem_univ _)) c hc (fun _ _ => mem_univ _)

theorem length_asChain (hc : c.IsFutureCausal T) : (c.asChain hc).length = c.properTime G := by
  simp only [asChain,TimeOrientation.CausalChainWithin.length,zero_add]

end SmoothCurvePiece
end TruthMines.Core.Geometry.Lorentzian
