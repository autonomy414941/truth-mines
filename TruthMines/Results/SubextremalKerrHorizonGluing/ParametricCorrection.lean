module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarContraction
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Local nonlinear correction in the given Sobolev scale
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Metric

variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : X × E → F} (L : E ≃L[ℝ] F) {D : X × E →L[ℝ] F}

lemma local_estimate (hd : HasStrictFDerivAt R D 0) :
    ∀ᶠ z in 𝓝 (0 : (X × E) × (X × E)),
      ‖L.symm (R z.1 - R z.2 - D (z.1-z.2))‖ ≤ ‖z.1-z.2‖ / 2 := by
  let C := ‖L.symm.toContinuousLinearMap‖
  have hC : 0 ≤ C := norm_nonneg _
  have hε : 0 < 1 / (2 * (C+1)) := by positivity
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hd
  filter_upwards [hd hε] with z hz
  let e := R z.1 - R z.2 - D (z.1-z.2)
  change ‖e‖ ≤ 1 / (2 * (C+1)) * ‖z.1-z.2‖ at hz
  refine (L.symm.toContinuousLinearMap.le_opNorm e).trans ?_
  change C * ‖e‖ ≤ _
  calc
    _ ≤ (C+1) * (1 / (2 * (C+1)) * ‖z.1-z.2‖) :=
      mul_le_mul (by linarith) hz (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

lemma small_residual (hd : HasStrictFDerivAt R D 0) (h₀ : R 0 = 0)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p in 𝓝 (0 : X), ‖L.symm (R (p,0))‖ ≤ r/2 := by
  have hp : Tendsto (fun p : X => (p,(0:E))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hs := (L.symm.continuous.tendsto (R 0)).comp (hd.continuousAt.tendsto.comp hp)
  rw [h₀,map_zero] at hs
  exact (hs.norm.eventually (ge_mem_nhds (by simpa using half_pos hr)))

variable [CompleteSpace E]

/-- The residual is allowed to depend on the neck length through any number
of parameters. The off-diagonal part of its differential need not be small. -/
theorem correct (hd : HasStrictFDerivAt R D 0) (h₀ : R 0 = 0) (he : ∀ x, D (0,x) = L x)
    {S : Set (X × E)} (hS : S ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : X),
      ∃ x ∈ closedBall (0:E) r, (p,x) ∈ S ∧ R (p,x) = 0 ∧
        ‖x‖ ≤ 2 * ‖L.symm (R (p,0))‖ ∧
        Tendsto (fun n : ℕ => (collarStep L (fun y => R (p,y)))^[n] 0) atTop (𝓝 x) ∧
        ∀ y ∈ closedBall (0:E) r, R (p,y) = 0 → y = x := by
  obtain ⟨a,ha,ha'⟩ := nhds_basis_closedBall.mem_iff.mp hS
  obtain ⟨b,hb,hb'⟩ := nhds_basis_closedBall.mem_iff.mp (local_estimate L hd)
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  refine ⟨r,hr,?_⟩
  filter_upwards [closedBall_mem_nhds (0:X) hr, small_residual L hd h₀ hr] with p hp hs
  have hpair (x) (hx : x ∈ closedBall (0:E) r) : (p,x) ∈ closedBall (0:X × E) r := by
    simpa [mem_closedBall,Prod.norm_def] using And.intro
      (show ‖p‖ ≤ r by simpa [mem_closedBall] using hp)
      (show ‖x‖ ≤ r by simpa [mem_closedBall] using hx)
  have herr (x) (hx : x ∈ closedBall (0:E) r) (y) (hy : y ∈ closedBall (0:E) r) :
      ‖L.symm (R (p,x) - R (p,y) - L (x-y))‖ ≤ ‖x-y‖/2 := by
    have hh : ((p,x),(p,y)) ∈ closedBall (0 : (X × E) × (X × E)) r := by
      simpa only [mem_closedBall, dist_zero_right, Prod.norm_def,max_le_iff] using
        And.intro (hpair x hx) (hpair y hy)
    have hk := hb' (closedBall_subset_closedBall (min_le_right a b) hh)
    change ‖L.symm (R (p,x) - R (p,y) - D ((p,x)-(p,y)))‖ ≤ ‖(p,x)-(p,y)‖/2 at hk
    rw [show (p,x)-(p,y) = ((0:X),x-y) by ext <;> simp,he] at hk
    simpa [Prod.norm_def] using hk
  obtain ⟨x,hx,hz,hsize,ht,hu⟩ :=
    collarCorrection L (fun y => R (p,y)) hr.le hs herr
  exact ⟨x,hx,ha' (closedBall_subset_closedBall (min_le_left a b) (hpair x hx)),
    hz,hsize,ht,hu⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction
