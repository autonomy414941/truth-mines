module

public import TruthMines.Results.WeakNullPatchEnergy.CutEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Recovering the physical tidal curvature from the optical connection -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical

variable {g : Optical} {p : Event} {i j : Plane}

lemma small_box_open {r : ℝ} (hr : r < 1) (hp : p ∈ box r) : p ∈ interior slab := by
  have hn := (box_norm hp).trans_lt hr
  have hu := abs_lt.mp ((abs_u p).trans_lt hn)
  rw [mem_interior_iff_mem_nhds]
  exact prod_mem_nhds (Ico_mem_nhds ((neg_lt_neg hr).trans_le hp.1.1) hp.1.2)
    (prod_mem_nhds (closedBall_mem_nhds_of_mem (by simpa using (norm_x p).trans_lt hn))
      (Icc_mem_nhds hu.1 hu.2))

lemma metric_symm (hr : g.RegularAt p) (X Y : Event) :
    g.metric p X Y = g.metric p Y X := by
  unfold metric
  rw [hr.symm]
  ring

lemma metric_compatible (hr : g.regular) (hp : p ∈ interior slab) (X Y Z : Event) :
    g.dg p X Y Z = g.metric p (g.Γ p X Y) Z + g.metric p (g.Γ p X Z) Y := by
  have h := hr _ (interior_subset hp)
  have he : (fun q => g.metric q Y Z) =ᶠ[𝓝 p] fun q => g.metric q Z Y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hp] with q hq
    exact metric_symm (hr _ hq) _ _
  have hs : g.dg p X Y Z = g.dg p X Z Y :=
    DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) X
  linarith only [hs, h.koszul X Y Z, h.koszul X Z Y]

lemma metric_ang (g : Optical) (p Z : Event) (j : Plane) :
    g.metric p Z (ang j) = g.γ p (g.screen p Z) j := by
  simp [metric,screen,ang]

lemma dg_ang (h : g.RegularAt p) (X : Event) (i j : Plane) :
    g.dg p X (ang i) (ang j) = fderiv ℝ g.γ p X i j := by
  have he : (fun z => g.metric z (ang i) (ang j)) = fun z => g.γ z i j := by
    funext z
    simp [metric,screen,ang]
  have hd := (((h.gamma.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const i p)).clm_apply (hasFDerivAt_const j p)).fderiv
  rw [dg,he,hd]
  simp

lemma dg_shift (h : g.RegularAt p) (X : Event) (j : Plane) :
    g.dg p X (g.L p) (ang j) = -g.γ p (fderiv ℝ g.b p X) j := by
  have he : (fun z => g.metric z (g.L p) (ang j)) =
      fun z => g.γ z (g.b p - g.b z) j := by
    funext z
    simp [metric,screen,ang,L]
  have hb := (hasFDerivAt_const (g.b p) p (𝕜 := ℝ)).sub
    (h.shift.differentiableAt (by simp)).hasFDerivAt
  have hd := (((h.gamma.differentiableAt (by simp)).hasFDerivAt.clm_apply hb).clm_apply
    (hasFDerivAt_const j p)).fderiv
  rw [dg,he]
  refine (DFunLike.congr_fun hd X).trans ?_
  simp

/-- The angular part of ∇ᵢL is the raised incoming form times 2a. -/
lemma raised_Q (hr : g.regular) (hp : p ∈ interior slab) (i j : Plane) :
    g.γ p (g.screen p (g.Γ p (g.L p) (ang i))) j =
      2 * g.a p * g.Q p i j - g.γ p (fderiv ℝ g.b p (ang i)) j := by
  have h := hr p (interior_subset hp)
  have he := metric_compatible hr hp (ang i) (g.L p) (ang j)
  rw [dg_shift h, metric_ang, metric_L, h.torsion (ang i) (g.L p)] at he
  unfold Q
  linarith only [he]

lemma gamma_transport (hr : g.regular) (hp : p ∈ interior slab) (i j : Plane) :
    fderiv ℝ g.γ p (g.L p) i j =
      4 * g.a p * g.Q p i j - g.γ p (fderiv ℝ g.b p (ang i)) j -
        g.γ p (fderiv ℝ g.b p (ang j)) i := by
  have h := hr p (interior_subset hp)
  have he := metric_compatible hr hp (g.L p) (ang i) (ang j)
  rw [dg_ang h, metric_ang, metric_ang, raised_Q hr hp, raised_Q hr hp, h.q_symm j i] at he
  linarith only [he]

lemma q_derivative (h : g.RegularAt p) (i j : Plane) (X : Event) :
    fderiv ℝ (fun z => g.Q z i j) p X =
      (fderiv ℝ g.Γ p X (ang i) (ang j)).2.2 := by
  have hd := (((h.christ.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (ang i) p)).clm_apply (hasFDerivAt_const (ang j) p)).snd.snd
  refine (DFunLike.congr_fun hd.fderiv X).trans ?_
  simp

lemma dL (h : g.RegularAt p) (X : Event) :
    fderiv ℝ (L g) p X = ang (fderiv ℝ g.b p X) := by
  have hd := (hasFDerivAt_const (1:ℝ) p (𝕜 := ℝ)).prodMk
    ((h.shift.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const (0:ℝ) p))
  exact DFunLike.congr_fun hd.fderiv X

lemma null_derivative (hr : g.regular) (hl : g.nullIdentities)
    (hp : p ∈ interior slab) (i j : Plane) :
    (fderiv ℝ g.Γ p (ang i) (g.L p) (ang j)).2.2 =
      -g.Q p (fderiv ℝ g.b p (ang i)) j := by
  have h := hr p (interior_subset hp)
  have he : (fun z => (g.Γ z (g.L z) (ang j)).2.2) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hp] with z hz
    rw [(hr z hz).torsion, (hl z hz).alongL]
  have hL : ContDiffAt ℝ ∞ (L g) p :=
    contDiffAt_const.prodMk (h.shift.prodMk contDiffAt_const)
  have hd := (((h.christ.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hL.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hasFDerivAt_const (ang j) p)).snd.snd
  have hh := DFunLike.congr_fun (hd.fderiv.symm.trans (he.fderiv_eq (𝕜 := ℝ))) (ang i)
  simp [dL h] at hh
  exact eq_neg_of_add_eq_zero_right hh


lemma christ_mixed (h : g.RegularAt p) (hl : g.NullAt p) (i j : Plane) :
    (g.Γ p (ang i) (g.Γ p (g.L p) (ang j))).2.2 =
      g.Q p i (g.screen p (g.Γ p (g.L p) (ang j))) := by
  have hz : (g.Γ p (g.L p) (ang j)).2.2 = 0 := by rw [h.torsion, hl.alongL]
  conv_lhs => rw [split_event g p (g.Γ p (g.L p) (ang j))]
  simp [hz, hl.alongL, Q]

/-- The coordinate Riccati equation for each component including the trace.
All curvature here is computed from Γ and its derivatives. -/
lemma tidal_Riccati (hr : g.regular) (hl : g.nullIdentities)
    (hp : p ∈ interior slab) (i j : Plane) :
    (g.curvature p (g.L p) (ang i) (ang j)).2.2 =
      fderiv ℝ (fun z => g.Q z i j) p (g.L p) +
        g.Q p (fderiv ℝ g.b p (ang i)) j -
        g.Q p i (g.screen p (g.Γ p (g.L p) (ang j))) := by
  have h := hr _ (interior_subset hp)
  have hl' := hl _ (interior_subset hp)
  have hz : (g.Γ p (g.L p) (g.Γ p (ang i) (ang j))).2.2 = 0 := by
    rw [h.torsion, hl'.alongL]
  simp only [curvature, Prod.snd_sub, Prod.snd_add, null_derivative hr hl hp,
    q_derivative h, hz, christ_mixed h hl', sub_neg_eq_add, add_zero]
end TruthMines.Results.WeakNullPatchEnergy

