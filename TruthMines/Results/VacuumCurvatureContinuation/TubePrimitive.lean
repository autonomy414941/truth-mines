module

public import TruthMines.Results.VacuumCurvatureContinuation.AffinePotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Differentiating on compact subcones only -/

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

variable {a p : V} {R : ℝ} {B : Sheet}

theorem pot_local (h : ∀ x ∈ cone R, ContDiffAt ℝ 1 B x)
    (ha : a ∈ cone R) (hp : p ∈ deeper R 0) :
    ContDiffAt ℝ 1 (potential a B) p ∧ ∀ v,
      fderiv ℝ (potential a B) p v = B p v +
        ∫ s in Icc (0:ℝ) 1, Average.curl B (rayTo a p s) (Average.path 0 s v) (p-a) := by
  let b := max (a 0) (p 0) / 2
  have hm := max_lt ha.2.1 hp.2.1
  have hb : b < 0 := by unfold b; linarith
  have hh : a ∈ strip R b :=
    ⟨ha,by unfold b; linarith [le_max_left (a 0) (p 0)]⟩
  have he : p ∈ deeper R b :=
    ⟨hp.1,by unfold b; linarith [le_max_right (a 0) (p 0)],hp.2.2⟩
  obtain ⟨H,hH,hq⟩ := Average.extend (strip_compact R hb)
    (A := B) (fun x hx => h x hx.1)
  have hw : potential a B =ᶠ[𝓝 p] potential a H := by
    filter_upwards [(deeper_open R b).mem_nhds he] with q hu
    exact potential_eq hh (deeper_strip R hb hu) (fun _ hz => (hq _ hz).eq_of_nhds)
  refine ⟨(pot_smooth hH a).contDiffAt.congr_of_eventuallyEq hw,?_⟩
  intro v
  have hz := deeper_strip R hb he
  rw [hw.fderiv_eq (𝕜 := ℝ),pot_rate hH,(hq _ hz).eq_of_nhds]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  dsimp only [Average.curl]
  rw [(hq _ (ray_strip hh hz hs)).fderiv_eq (𝕜 := ℝ)]

theorem curl_bound {g : Tensor} {E : Tetrad} {M Λ : ℝ} (c : Control g E R Λ M)
    (hp : p ∈ cone R) (v w : V) :
    ‖Average.curl (co g E) p v w‖ ≤ 2*M^2*‖v‖*‖w‖ := by
  have he : Average.curl (co g E) p v w =
      gauge g E p w (co g E p v) - gauge g E p v (co g E p w) := by
    rw [Average.curl]
    exact sub_eq_sub_iff_add_eq_add.mpr ((torsion c.data hp v w).trans (add_comm _ _))
  have aux (x y : V) : ‖gauge g E p x (co g E p y)‖ ≤ M*‖x‖*(M*‖y‖) :=
    op_le (op_le (c.connection _ hp) le_rfl) (op_le (c.dual _ hp) le_rfl)
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (aux w v) (aux v w)).trans_eq (by ring))

theorem chord {A : ℝ} (hp : p ∈ cone A) :
    ‖p-center (-A)‖ ≤ 3*A := by
  have hx : 0 < -p 0 := neg_pos.mpr hp.2.1
  have he := norm_add_le (p 0 • timeUnit) (includeSpace (space p))
  rw [← event_sum,reassemble,norm_smul,Real.norm_eq_abs,abs_of_neg hp.2.1,
    show ‖timeUnit‖ = 1 from d_len 0,norm_includeSpace] at he
  have hA : 0 < A := by linarith [hp.1]
  have hc : ‖center (-A)‖ = A := by
    change ‖(-A) • timeUnit‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hA,show ‖timeUnit‖ = 1 from d_len 0,mul_one]
  linarith [norm_sub_le p (center (-A)),hp.1,hp.2.2]

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
