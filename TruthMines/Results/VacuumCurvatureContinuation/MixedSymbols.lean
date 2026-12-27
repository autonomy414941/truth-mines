module

public import TruthMines.Results.VacuumCurvatureContinuation.InducedConnection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform connection bounds with at least one spatial lower index -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

namespace Setup

variable {X : Type*} [TopologicalSpace X] {dev : VacuumDevelopment4 X}
  {Φ : V → X} {E : Tetrad} {R Λ M r A T d S : ℝ} {q : V}
  {c : Setup (dev.pullbackMetric Φ) E R Λ M r} (w : c.Width A T)
  (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)

include w W

theorem Width.covariant (hd : dilation r d) (hq : q ∈ wedge T r) (a b : Idx) :
    let g := dev.pullbackMetric Φ
    let J := jac g E (c.patch d)
    let m := dev.pullbackMetric (Φ ∘ c.patch d)
    flat (J q (coefficients m q a b)) =
      flat (fderiv ℝ (fun x => J x (Frame.d b)) q (Frame.d a)) +
      gauge g E (c.patch d q) (column (c.patch d) (Frame.d a) q) (flat (J q (Frame.d b))) := by
  intro g J m
  have hx : MapsTo (c.patch d) (wedge T r) (cone R) :=
    fun _ hp => interior_subset (c.patch_at hd (w.full hp))
  have he : m =ᶠ[𝓝 q] pullbackSym2Field4 g (c.patch d) :=
    ((wedge_open _ _).eventually_mem hq).mono fun _ hp => w.agree W hd hp
  change co g E (c.patch d q) (fderiv ℝ (c.patch d) q (coefficients m q a b)) = _
  rw [pulled_coefficients c.ctrl.data (w.change hd) hx hq he]
  have hh := acceleration_frame (F := c.patch d) (q := q) c.ctrl.data
    (c.patch_smooth hd (w.full hq)) (hx hq) (Frame.d a) (Frame.d b)
  dsimp only [J,g]
  exact hh

theorem Width.mixed_bound (hd : dilation r d) (he : slopeCost Λ M*T ≤ r/256) :
    ∃ B : ℝ, 0 < B ∧ ∀ q ∈ wedge T r, ∀ a : Idx, ∀ i : Fin 3,
      |christoffel4 (dev.pullbackMetric (Φ ∘ c.patch d)) q 0 a i.succ| ≤ B := by
  obtain ⟨C,hc,hh⟩ := c.spatial_bound d hd
  have hm := c.ctrl.positive
  refine ⟨2*(2*(C + (M*(3*M))*3)),by positivity,?_⟩
  intro q hq a i
  let g := dev.pullbackMetric Φ
  let J := jac g E (c.patch d)
  let m := dev.pullbackMetric (Φ ∘ c.patch d)
  let v := coefficients m q a i.succ
  have hs := w.model W hd he hq
  have ha := d_len a
  have hb := d_len i.succ
  have hx : Frame.d i.succ 0 = 0 := by simp [Ne.symm (Fin.succ_ne_zero i)]
  have hv : ‖J q v‖ ≤ 2*(C + M*(3*M)*3) := by
    conv_lhs => rw [← vec_flat (J q v)]
    refine (vec_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [show flat (J q v) = _ from w.covariant W hd hq a i.succ]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (flat_le _).trans ((op_le (hh _ (w.full hq) _ hb.le hx) ha.le).trans_eq (mul_one _))
    · have hp := interior_subset (c.patch_at hd (w.full hq))
      have hl : ‖column (c.patch d) (Frame.d a) q‖ ≤ 3*M :=
        (op_le (w.rate hd hq) ha.le).trans_eq (mul_one _)
      exact op_le (op_le (c.ctrl.connection _ hp) hl) ((flat_le _).trans
        ((w.jac_le hd hq _).trans_eq (by rw [hb,mul_one])))
  exact (time_le v).trans ((hs.lower v).trans (mul_le_mul_of_nonneg_left hv (by norm_num)))

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
