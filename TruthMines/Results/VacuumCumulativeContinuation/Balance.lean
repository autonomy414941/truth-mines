module

public import TruthMines.Results.VacuumCumulativeContinuation.Majorant
import Mathlib.Tactic.Ring

/-! # Exact balance laws on the moving closed ball -/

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

def stored (g : Sym2Field4) (F : V → Idx → ℝ) (t : ℝ) :=
  (body t).total (fun x => densitize g F 0 (point t x))

def production (g : Sym2Field4) (F : V → Idx → ℝ) (t : ℝ) (x : Vec3) :=
  density g (point t x) * divergence g (vector g F) (point t x)

def radiation (g : Sym2Field4) (F : V → Idx → ℝ) (t : ℝ) :=
  (skin t).total (side g F t)

theorem moving_law (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R)
    {F : V → Idx → ℝ}
    (hf : ∀ p ∈ windowAdmOpen4 W, ∀ a, ContDiffAt ℝ 1 (fun q => F q a) p) :
    let g := dev.pullbackMetric Φ
    HasDerivAt (stored g F) ((body t).total (production g F t) - radiation g F t) t := by
  intro g
  have h := window_region dev W
  have hd (i : Idx) := densitized_regular W hf i
  have hl := movingClosedBall_spacetimeDiv4_eq h.domain ht.2 (fun _ hx => slice_sub W ht hx) hd
  have he : (body t).total (production g F t) =
      ∫ x in ballAt t, ∑ i, pderivE4 i (densitize g F i) (point t x) := by
    rw [body_eq]
    exact setIntegral_congr_fun measurableSet_closedBall fun x hx =>
      (h.div_density (slice_sub W ht hx) (F := F)
        (fun b q hq => (hf q hq b).contDiffWithinAt)).symm
  rw [he,radiation,skin_eq]
  unfold stored
  simp_rw [body_eq]
  exact hl

theorem production_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R)
    {F : V → Idx → ℝ}
    (hf : ∀ p ∈ windowAdmOpen4 W, ∀ a, ContDiffAt ℝ 1 (fun q => F q a) p) :
    ContinuousOn (production (dev.pullbackMetric Φ) F t) (ballAt t) := by
  have h := window_region dev W
  let g := dev.pullbackMetric Φ
  have hd (i : Idx) : ContinuousOn (pderivE4 i (densitize g F i)) (windowAdmOpen4 W) :=
    (contDiffOn_pderivE4 h.domain (n := 0) (densitized_regular W hf i) i).continuousOn
  have he : ContinuousOn (fun q => ∑ i, pderivE4 i (densitize g F i) q) (windowAdmOpen4 W) :=
    continuousOn_finsetSum _ fun i _ => hd i
  exact (on_slice W ht he).congr fun x hx => (h.div_density (slice_sub W ht hx)
    (F := F) (fun b q hq => (hf q hq b).contDiffWithinAt)).symm

theorem side_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R)
    {F : V → Idx → ℝ}
    (hf : ∀ p ∈ windowAdmOpen4 W, ∀ a, ContDiffAt ℝ 1 (fun q => F q a) p) :
    Continuous (side (dev.pullbackMetric Φ) F t) := by
  have hd (i : Idx) : Continuous (fun om => densitize (dev.pullbackMetric Φ) F i (face t om)) :=
    restrict_cont ht.2 (on_slice W ht (densitized_regular W hf i).continuousOn)
  unfold side lateral
  refine (hd 0).add (continuous_finsetSum _ fun i _ => Continuous.mul ?_ (hd i.succ))
  exact (PiLp.continuous_apply _ _ i).comp continuous_subtype_val

def low (g : Sym2Field4) := stored g (baseFlux g)
def improved (g : Sym2Field4) := stored g (corrected g)
def escaping (g : Sym2Field4) := radiation g (baseFlux g)

theorem low_law (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    HasDerivAt (low g) ((body t).total (production g (baseFlux g) t) - escaping g t) t :=
  moving_law W ht (fun _ hp => (window_region dev W).base_regular hp)

theorem improved_law (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    HasDerivAt (improved g)
      ((body t).total (production g (corrected g) t) - radiation g (corrected g) t) t :=
  moving_law W ht (fun _ hp => (window_region dev W).corrected_regular hp)

theorem escaping_nn (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    0 ≤ escaping (dev.pullbackMetric Φ) t :=
  (skin t).pos (fun om _ => side_nonneg W ht om)

end TruthMines.Results.VacuumCumulativeContinuation
