module

public import TruthMines.Results.VacuumCurvatureContinuation.Profile
import TruthMines.Results.VacuumShrinkingEndContinuation.NormalFrameExtension

/-! # Extension off a compact subcone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Average

open TruthMines.VacuumShrinkingEndContinuation

def strip (R b : ℝ) : Set V := {p | p ∈ cone R ∧ p 0 ≤ b}

variable {R b t r : ℝ}

theorem cone_subset (hr : r ≤ R) : cone r ⊆ cone R :=
  fun _ h => ⟨(neg_le_neg hr).trans h.1,h.2⟩

theorem strip_compact (R : ℝ) (hb : b < 0) : IsCompact (strip R b) := by
  have he : strip R b = location.uncurry '' (Icc (-R) b ×ˢ ball) := by
    ext p
    constructor
    · rintro ⟨hp,hpb⟩
      obtain ⟨x,hx,he⟩ := represent hp
      exact ⟨(p 0,x),⟨⟨hp.1,hpb⟩,hx⟩,he⟩
    · rintro ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
      exact ⟨scaled_mem (t := s) ⟨hs.1,hs.2.trans_lt hb⟩ hx,hs.2⟩
  rw [he]
  exact (isCompact_Icc.prod ball_compact).image location_smooth.continuous

theorem extend {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : V → Y} {K : Set V} (hK : IsCompact K)
    (h : ∀ p ∈ K, ContDiffAt ℝ 1 A p) :
    ∃ B : V → Y, ContDiff ℝ 1 B ∧ ∀ p ∈ K, B =ᶠ[𝓝 p] A := by
  let U := {p | ContDiffAt ℝ 1 A p}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp =>
    (show ContDiffAt ℝ 1 A p from hp).eventually (by simp)
  obtain ⟨W,S,f,hw,hw',_,hs,hs',hf,_,h1,h0⟩ :=
    exists_smooth_compact_cutoff_euclidean hK ho (fun p hp => h p hp)
  refine ⟨fun p => f p • A p,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro p
    by_cases hp : p ∈ U
    · exact (hf.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffAt.smul
        (show ContDiffAt ℝ 1 A p from hp)
    apply (contDiffAt_const (c := (0:Y))).congr_of_eventuallyEq
    filter_upwards [hs.isClosed.isOpen_compl.mem_nhds (show p ∈ Sᶜ from fun h => hp (hs' h))]
      with q hq
    exact (congrArg (· • A q) (h0 q hq)).trans (zero_smul _ _)
  · intro p hp
    filter_upwards [hw.mem_nhds (hw' hp)] with q hq
    exact (congrArg (· • A q) (h1 q hq)).trans (one_smul _ _)

end Average

end TruthMines.Results.VacuumCurvatureContinuation
