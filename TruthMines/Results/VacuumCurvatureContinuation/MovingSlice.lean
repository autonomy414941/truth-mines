module

public import TruthMines.Results.VacuumCurvatureContinuation.RegularCurrent
public import TruthMines.Results.VacuumCurvatureContinuation.Divergence
public import TruthMines.Results.VacuumCumulativeContinuation.Majorant
import Mathlib.Tactic.Linarith

/-! # Ranked currents on moving spatial sections -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Energy

def slice (f : V → ℝ) (t : ℝ) (x : Space) := f (event t x)
def integral (f : V → ℝ) (t : ℝ) := (body t).total (slice f t)
def spatial (f : V → ℝ) (t : ℝ) := (body t).ltwo (slice f t)

variable {R t : ℝ} {J : Idx → V → ℝ} {f : V → ℝ}

theorem slice_cont (hf : ContinuousOn f (cone R)) (ht : t ∈ Time.span R) :
    ContinuousOn (slice f t) (ballAt t) :=
  hf.comp (continuous_mkSpacetimePt4_slice t).continuousOn (fun _ hx => cone_pt ht hx)

theorem spatial_sq (f : V → ℝ) (t : ℝ) :
    spatial f t ^ 2 = (body t).total (fun x => slice f t x ^ 2) :=
  (body t).ltwo_sq _

theorem spatial_nn (f : V → ℝ) (t : ℝ) : 0 ≤ spatial f t := Real.sqrt_nonneg _

def regular (J : Idx → V → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ ballAt t, ∀ i : Idx, ContDiffAt ℝ 1 (J i) (event t x)

theorem regular.near (h : regular J t) :
    ∃ U : Set V, IsOpen U ∧ (∀ x ∈ ballAt t, event t x ∈ U) ∧
      ∀ i, ContDiffOn ℝ 1 (J i) U := by
  let S := fun i => {p | ContDiffAt ℝ 1 (J i) p}
  have ho (i : Idx) : IsOpen (S i) := isOpen_iff_mem_nhds.mpr fun p hp =>
    (show ContDiffAt ℝ 1 (J i) p from hp).eventually (by simp)
  refine ⟨⋂ i, S i,isOpen_iInter_of_finite ho,fun x hx => mem_iInter.mpr (h x hx),?_⟩
  intro i p hp
  exact (show ContDiffAt ℝ 1 (J i) p from mem_iInter.mp hp i).contDiffWithinAt

theorem regular.div_cont (h : regular J t) :
    ContinuousOn (slice (divergence J) t) (ballAt t) := by
  obtain ⟨U,ho,hs,hc⟩ := h.near
  have hd : ContinuousOn (divergence J) U :=
    continuousOn_finsetSum Finset.univ fun i _ =>
      (contDiffOn_pderivE4 ho (n := 0) (hc i) i).continuousOn
  exact hd.comp (continuous_mkSpacetimePt4_slice t).continuousOn hs

theorem regular.coord (h : regular J t) (i : Idx) : ContinuousOn (slice (J i) t) (ballAt t) := by
  obtain ⟨U,_,hs,hc⟩ := h.near
  exact (hc i).continuousOn.comp (continuous_mkSpacetimePt4_slice t).continuousOn hs

theorem regular.derivative (h : regular J t) (ht : t < 0)
    (hl : ∀ o : Sphere, 0 ≤ lateral o (fun i => J i (face t o))) :
    ∃ a, HasDerivAt (integral (J 0)) a t ∧ a ≤ integral (divergence J) t := by
  obtain ⟨U,ho,hs,hc⟩ := h.near
  have hm := movingClosedBall_spacetimeDiv4_eq ho ht hs hc
  let B := fun o => lateral o (fun i => J i (face t o))
  refine ⟨integral (divergence J) t - (skin t).total B,?_,
    sub_le_self _ ((skin t).pos (fun o _ => hl o))⟩
  unfold integral
  simp_rw [body_eq,skin_eq]
  exact hm

end Energy

end TruthMines.Results.VacuumCurvatureContinuation
