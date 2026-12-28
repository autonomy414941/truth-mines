module

public import TruthMines.Results.VacuumCurvatureContinuation.Comparable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Favorable face and spacelike slices seen from the parallel observer -/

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

structure Context (g : Tensor) (E : Tetrad) (R Λ : ℝ) extends Data g E R Λ where
  mass_le : ∀ p ∈ cone R, mass g p ∈ Icc (Λ^2)⁻¹ (Λ^2)
  volume_le : ∀ p ∈ cone R, density g p ≤ Λ^3
  normal_unit : ∀ p ∈ cone R,
    Frame.inner g p (admObserverVec4 g p) (admObserverVec4 g p) = -1
  time : ∀ p ∈ cone R, ∀ J : Col,
    density g p * J 0 = mass g p * flux g p J (admObserverVec4 g p)
  lateral_nn : ∀ t ∈ Time.span R, ∀ o : Sphere, ∀ J : Col,
    IsFutureCausalRel4 g (face t o) (admObserverVec4 g (face t o)) J → 0 ≤ lateral o J

variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
    {Φ : V → M} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem normal_flux (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hp : p ∈ cone R)
    (J : Col) :
    let g := dev.pullbackMetric Φ
    flux g p J (admObserverVec4 g p) = admLapse4 g p * J 0 := by
  intro g
  have ha := adm_pt W hp
  have he := (admObserverCovec4_eq_and_unit g p
    ((window_region dev W).vacuum.lorentzian.symm p ha) ha.2 (lapse_pos W hp)).1
  change -dotProduct J (admObserverCovec4 g p) = _
  simp [dotProduct,he]
  ring

theorem normal_out (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) {t : ℝ}
    (ht : t ∈ Time.span R) (o : Sphere) (J : Col) :
    let g := dev.pullbackMetric Φ
    let q := face t o
    IsFutureCausalRel4 g q (admObserverVec4 g q) J → 0 ≤ lateral o J := by
  intro g q hj
  by_cases he : J = 0
  · simp [he,lateral]
  have hp := face_pt ht o
  have hq := adm_pt W hp
  have hu := ((windowAdmOpen4_props dev W).2.2.2.2.2.2 q hq).2.1
  have hn := (isFutureCausalRel4_strict_and_covec_nonneg
    (window_region dev W).vacuum.lorentzian hq hu hj).1 he
  have hf : 0 < flux g q J (admObserverVec4 g q) := neg_pos.mpr hn
  rw [normal_flux W hp] at hf
  have hj₀ := pos_of_mul_pos_right hf (lapse_pos W hp).le
  exact face_out W ht o J hj.1 ((futureCausal_pullbackTimePairing_neg_iff_zero_pos dev
    W.compatible_chart W.chart.open_target Subset.rfl W.eq_symm_on_target hq.1
    (W.spatial_posDef q hp) (W.t_future_increasing q hp) hj.1).mpr hj₀)

def context (hR : 0 < R) (hl : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (h : Transport (dev.pullbackMetric Φ) E R Λ) :
    Context (dev.pullbackMetric Φ) E R Λ where
  toData := chartData hR hl W h
  mass_le := fun _ hp => mass_bounds hl W hp
  volume_le := fun _ hp => (volume_bounds hl W hp).2
  normal_unit := fun p hp => ((windowAdmOpen4_props dev W).2.2.2.2.2.2 p (adm_pt W hp)).2.1
  time := fun p hp J => by
    rw [volume_factor W (adm_pt W hp),normal_flux W hp]
    ring
  lateral_nn := fun _ ht => normal_out W ht

end Energy

end TruthMines.Results.VacuumCurvatureContinuation
