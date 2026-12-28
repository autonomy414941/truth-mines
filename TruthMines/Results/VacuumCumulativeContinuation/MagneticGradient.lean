module

public import TruthMines.Results.VacuumCumulativeContinuation.Kato
public import TruthMines.Results.VacuumCumulativeContinuation.Sources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # No derivative of deformation is needed in the magnetic trace estimate -/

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

def magSquare (g : Sym2Field4) (p : V) := mag2 (magneticPart g p)

theorem Region.magSquare_rate {U : Set V} (h : Region g U) (hp : p ∈ U) (a : Idx) :
    Rate g p a (magSquare g) (2 * inn (magneticPart g p) (magSlope g p a)) := by
  have hh := h.mag_slope hp a
  refine (hh.inner hh).congr ?_
  rw [inn_sym (_ + _),inn_add,spin_zero,add_zero,two_mul]

theorem magSquare_reg (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) :
    ContDiffOn ℝ 1 (magSquare (dev.pullbackMetric Φ)) (windowAdmOpen4 W) :=
  fun _ hp => ((window_region dev W).magSquare_rate hp 0).regular.contDiffWithinAt

theorem mag_direction (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) {x : Vec3} (hx : x ∈ ballAt t) (a : Idx) :
    let g := dev.pullbackMetric Φ
    |derivAlong g (point t x) a (magSquare g)| ≤
      2 * (9 * fieldB g t x * (curv g 1 t x + 4 * high g t * curv g 0 t x)) := by
  intro g
  have h := window_region dev W
  have hp := slice_sub W ht hx
  rw [(h.magSquare_rate hp a).rate,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hm : cap (magSlope g (point t x) a) (curv g 1 t x + 4 * high g t * curv g 0 t x) :=
    fun i j => bound_sub ((h.cap_D hp a).right i j)
      ((h.cap_X hp).left.spin_le (pushes W ht hx a) i j)
  exact mul_le_mul_of_nonneg_left ((cap_magnitude _).inn_le hm) (by norm_num)

theorem magnetic_gradient (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    SquareGradient (sectionAt (windowAdmOpen4 W) t) t (fieldB g t) (gradientData Λ g t) := by
  intro g
  refine ⟨section_open W t,slice_sub W ht,fun x _ => fieldB_nn _ _ x,fieldB_cont W ht,
    grad_cont W ht,_,section_reg (magSquare_reg W) t,fun x hx =>
      ⟨(mag_squared _).symm,fun i => ?_⟩⟩
  have hd := ((window_region dev W).magSquare_rate (slice_sub W ht hx) 0).diff
  rw [pderiv3_mkSpacetimePt4_slice t hd]
  refine (coord_le hΛ W (cone_pt ht hx) _ _ (mag_direction W ht hx)).trans ?_
  have h₀ := fieldB_nn g t x
  have h₁ := curv_nn g 1 t x
  unfold gradientData
  have he : 0 ≤ Λ^2 * fieldB g t x * curv g 1 t x := by positivity
  unfold g at *
  linarith only [he]

end TruthMines.Results.VacuumCumulativeContinuation
