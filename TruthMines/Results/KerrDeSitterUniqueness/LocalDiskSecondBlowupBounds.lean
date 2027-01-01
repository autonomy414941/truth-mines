/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupSequence
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonCompactExhaustion
import Mathlib.Tactic

/-! # Quantitative local bounds on the normalized half-plane sequence

The exact energy bound controls p's gradient and the orthonormal Y
gradient. The normalized origin and convex disks control values;
then the Y coordinate gradient and both true Poisson sources are
locally bounded. The existing bounded Poisson compactness theorem
can therefore be applied without a new compactness hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem hyperbolicEnergy_component_bound {p Y : Plane→ℝ} {z : Plane}
    (h : hyperbolicEnergy p Y z≤4) (i : Fin 2) :
    |partialDeriv i p z|≤2∧|hyperbolicZ p Y i z|≤2 := by
  have hP := Finset.single_le_sum (f:=fun j : Fin 2=>(partialDeriv j p z)^2)
    (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  have hZ := Finset.single_le_sum (f:=fun j : Fin 2=>(hyperbolicZ p Y j z)^2)
    (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  have hN : 0≤∑ j : Fin 2,(hyperbolicZ p Y j z)^2 :=
    Finset.sum_nonneg fun _ _=>sq_nonneg _
  change (partialDeriv i p z)^2≤gradSq p z at hP
  unfold hyperbolicEnergy at h
  have hp : (partialDeriv i p z)^2≤4 := by linarith
  have hz : (hyperbolicZ p Y i z)^2≤4 := by linarith [gradSq_nonneg p z]
  exact ⟨abs_le.mpr ⟨by nlinarith,by nlinarith⟩,abs_le.mpr ⟨by nlinarith,by nlinarith⟩⟩

theorem planar_fderiv_norm_le_of_components {u : Plane→ℝ} {z : Plane} {B : ℝ}
    (hB : 0≤B) (h : ∀i:Fin 2,|partialDeriv i u z|≤B) :
    ‖fderiv ℝ u z‖≤2*B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
  intro v
  rw [directional_eq_sum,Fin.sum_univ_two,Real.norm_eq_abs]
  have hb (i : Fin 2) : |v i*partialDeriv i u z|≤‖v‖*B := by
    rw [abs_mul]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
      (h i) (abs_nonneg _) (norm_nonneg _)
  calc
    _≤|v 0*partialDeriv 0 u z|+|v 1*partialDeriv 1 u z| := abs_add_le _ _
    _≤‖v‖*B+‖v‖*B := add_le_add (hb 0) (hb 1)
    _=_ := by ring

theorem hyperbolicZ_to_derivative (p Y : Plane→ℝ) (z : Plane) (i : Fin 2) :
    partialDeriv i Y z=2*Real.exp (2*p z)*hyperbolicZ p Y i z := by
  unfold hyperbolicZ
  calc
    _= (Real.exp (2*p z)*Real.exp (-2*p z))*partialDeriv i Y z := by
      rw [←Real.exp_add,show 2*p z + -2*p z=0 by ring,Real.exp_zero,one_mul]
    _=_ := by ring

/-- Literal scalar values, coordinate gradients, and operator-norm
bounds on a normalized disk from the genuine hyperbolic energy bound. -/
theorem normalized_halfPlane_value_bounds {p Y : Plane→ℝ} {L : ℝ} (hL : 0<L)
    (hp : ContDiffOn ℝ ∞ p (ball 0 (2*L))) (hY : ContDiffOn ℝ ∞ Y (ball 0 (2*L)))
    (hp₀ : p 0=0) (hY₀ : Y 0=0)
    (hE : ∀ z∈closedBall (0:Plane) L,hyperbolicEnergy p Y z≤4) :
    ∀ z∈closedBall (0:Plane) L,
      |p z|≤4*L ∧ ‖fderiv ℝ p z‖≤4 ∧
      (∀ i : Fin 2,|partialDeriv i Y z|≤4*Real.exp (8*L))∧
      |Y z|≤8*Real.exp (8*L)*L ∧ ‖fderiv ℝ Y z‖≤8*Real.exp (8*L) := by
  have hK : closedBall (0:Plane) L⊆ball 0 (2*L) := closedBall_subset_ball (by linarith)
  have hpNorm (z : Plane) (hz : z∈closedBall 0 L) : ‖fderiv ℝ p z‖≤4 := by
    have h := planar_fderiv_norm_le_of_components (u:=p) (z:=z) (B:=2)
      (by norm_num) (fun i=>(hyperbolicEnergy_component_bound (hE z hz) i).1)
    norm_num at h
    exact h
  have hpVal (z : Plane) (hz : z∈closedBall 0 L) : |p z|≤4*L := by
    have h := (convex_closedBall (0:Plane) L).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(hp.contDiffAt (isOpen_ball.mem_nhds (hK hx))).differentiableAt (by simp))
      hpNorm (mem_closedBall_self hL.le) hz
    rw [hp₀,sub_zero,sub_zero,Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_eq_norm] using hz) (by norm_num))
  have hDY (z : Plane) (hz : z∈closedBall 0 L) (i : Fin 2) :
      |partialDeriv i Y z|≤4*Real.exp (8*L) := by
    rw [hyperbolicZ_to_derivative p Y z i,abs_mul,
      abs_of_nonneg (by positivity : 0≤2*Real.exp (2*p z))]
    have he : Real.exp (2*p z)≤Real.exp (8*L) :=
      Real.exp_le_exp.mpr (by linarith [le_abs_self (p z),hpVal z hz])
    have hB := mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : 0≤(2:ℝ)))
      (hyperbolicEnergy_component_bound (hE z hz) i).2 (abs_nonneg _)
      (by positivity : 0≤2*Real.exp (8*L))
    exact hB.trans_eq (by ring)
  have hYNorm (z : Plane) (hz : z∈closedBall 0 L) :
      ‖fderiv ℝ Y z‖≤8*Real.exp (8*L) := by
    have h := planar_fderiv_norm_le_of_components (by positivity : 0≤4*Real.exp (8*L)) (hDY z hz)
    exact h.trans_eq (by ring)
  intro z hz
  refine ⟨hpVal z hz,hpNorm z hz,hDY z hz,?_,hYNorm z hz⟩
  have h := (convex_closedBall (0:Plane) L).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx=>(hY.contDiffAt (isOpen_ball.mem_nhds (hK hx))).differentiableAt (by simp))
    hYNorm (mem_closedBall_self hL.le) hz
  rw [hY₀,sub_zero,sub_zero,Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_eq_norm] using hz) (by positivity))

private theorem driftDot_bound {d : Plane→Fin 2→ℝ} {u : Plane→ℝ} {z : Plane} {C : ℝ}
    (_hC : 0≤C) (hd : ∀ i,|d z i|≤1) (hu : ∀ i,|partialDeriv i u z|≤C) :
    |halfPlaneDriftDot d u z|≤2*C := by
  have hs (i : Fin 2) : |d z i*partialDeriv i u z|≤1*C := by
    rw [abs_mul]
    exact mul_le_mul (hd i) (hu i) (abs_nonneg _) (by norm_num)
  unfold halfPlaneDriftDot
  simp only [Fin.sum_univ_two]
  exact (abs_add_le _ _).trans ((add_le_add (hs 0) (hs 1)).trans_eq (by ring))

private theorem physicalGradientDot_bound {p Y : Plane→ℝ} {z : Plane} {C D : ℝ}
    (_hD : 0≤D) (hp : ∀i,|partialDeriv i p z|≤C) (hY : ∀i,|partialDeriv i Y z|≤D) :
    |physicalGradientDot p Y z|≤2*C*D := by
  have hC : 0≤C := (abs_nonneg _).trans (hp 0)
  have hs (i : Fin 2) : |partialDeriv i p z*partialDeriv i Y z|≤C*D := by
    rw [abs_mul]
    exact mul_le_mul (hp i) (hY i) (abs_nonneg _) hC
  unfold physicalGradientDot
  simp only [Fin.sum_univ_two]
  exact (abs_add_le _ _).trans ((add_le_add (hs 0) (hs 1)).trans_eq (by ring))

theorem halfPlane_sources_bounded {p Y : Plane→ℝ} {d : Plane→Fin 2→ℝ} {V : Plane→ℝ}
    {z : Plane} {C : ℝ} (hC : 0≤C) (hE : hyperbolicEnergy p Y z≤4)
    (hd : ∀i,|d z i|≤1) (hV : |V z|≤1) (hY : ∀i,|partialDeriv i Y z|≤C) :
    |halfPlanePSource p Y d V z|≤13∧|halfPlaneYSource p Y d z|≤18*C := by
  have hp := fun i=>(hyperbolicEnergy_component_bound hE i).1
  have hdp := abs_le.mp (driftDot_bound (by norm_num : (0:ℝ)≤2) hd hp)
  have hdY := abs_le.mp (driftDot_bound hC hd hY)
  have hG := abs_le.mp (physicalGradientDot_bound hC hp hY)
  have hV' := abs_le.mp hV
  have hZ0 : 0≤∑ i : Fin 2,(hyperbolicZ p Y i z)^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hZ4 : (∑ i : Fin 2,(hyperbolicZ p Y i z)^2)≤4 := by
    unfold hyperbolicEnergy at hE
    linarith [gradSq_nonneg p z]
  constructor
  · unfold halfPlanePSource
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · unfold halfPlaneYSource
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem NormalizedHalfPlaneSequence.local_bounds {M : ℝ} (A : NormalizedHalfPlaneSequence M)
    (L : ℝ) (hL : 0<L) : ∀ᶠ n in atTop,∀ z∈closedBall (0:Plane) L,
      |A.p n z|≤4*L ∧ |A.Y n z|≤8*Real.exp (8*L)*L ∧
      |Δ (A.p n) z|≤13 ∧ |Δ (A.Y n) z|≤72*Real.exp (8*L) := by
  filter_upwards [A.smooth L hL,A.equations L hL,A.energy_bound L hL,
    A.coefficients_vanish L 1 hL (by norm_num)] with n hs he hE hc z hz
  have hsub : ball (0:Plane) (2*L)⊆ball 0 (4*L) := ball_subset_ball (by linarith)
  have hv := normalized_halfPlane_value_bounds hL (hs.1.mono hsub) (hs.2.mono hsub)
    (A.origin n).1 (A.origin n).2 hE z hz
  have hw := closedBall_subset_ball (by linarith : L<4*L) hz
  have hPDE := he z hw
  have hsource := halfPlane_sources_bounded (by positivity : 0≤4*Real.exp (8*L))
    (hE z hz) (hc z hz).1 (hc z hz).2 hv.2.2.1
  refine ⟨hv.1,hv.2.2.2.1,?_,?_⟩
  · rw [hPDE.1]
    exact hsource.1
  · rw [hPDE.2]
    exact hsource.2.trans_eq (by ring)

/-- On a bounded disk a genuine bounded smooth Laplacian has finite
fourth norm bounded by the norm of a constant. -/
theorem poisson_memLp_of_bound {R B : ℝ} (hR : 0<R) (_hB : 0≤B)
    {u : Plane→ℝ} (hu : ContDiffOn ℝ ∞ u (ball 0 (4*R)))
    (hΔ : ∀x∈ball (0:Plane) (3*R),|Δ u x|≤B) :
    MemLp (Δ u) 4 (volume.restrict (ball (0:Plane) (3*R)))∧
    lpNorm (Δ u) 4 (volume.restrict (ball (0:Plane) (3*R)))≤
      lpNorm (fun _ : Plane=>B) 4 (volume.restrict (ball (0:Plane) (3*R))) := by
  let D := ball (0:Plane) (3*R)
  obtain ⟨v,hv,_,he⟩ := exists_smooth_disk_extension
    (by positivity : 0<7*R/2) (by linarith : 7*R/2<4*R) hu
  have hcont : ContinuousOn (Δ u) D :=
    (laplacian_continuous hv).continuousOn.congr
      (fun z hz=>(he (ball_subset_ball (by linarith : 3*R≤7*R/2) hz)).symm)
  have hmeas := hcont.aestronglyMeasurable (μ:=volume) measurableSet_ball
  let : IsFiniteMeasure ((volume : Measure Plane).restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩
  have hAE : ∀ᵐ x∂(volume : Measure Plane).restrict D,‖Δ u x‖≤B := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_ball] with x hx
    simpa [Real.norm_eq_abs] using hΔ x hx
  refine ⟨MemLp.of_bound hmeas B hAE,?_⟩
  have hconst : MemLp (fun _ : Plane=>B) 4 ((volume : Measure Plane).restrict D) := memLp_const _
  rw [←toReal_eLpNorm,←toReal_eLpNorm]
  exact ENNReal.toNNReal_mono hconst.eLpNorm_ne_top (eLpNorm_mono_ae_real hmeas hAE)

/-- Inputs of the existing bounded Poisson C¹ compactness theorem. -/
def BoundedPoissonInputs (q : ℕ→Plane→ℝ) : Prop :=
  ∀ R:ℝ,0<R→∃ M N:ℝ,0≤M∧0≤N∧∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (q n) (ball 0 (4*R))∧
      (∀ x∈closedBall (0:Plane) (3*R),|q n x|≤M)∧
      MemLp (Δ (q n)) 4 (volume.restrict (ball (0:Plane) (3*R)))∧
      lpNorm (Δ (q n)) 4 (volume.restrict (ball (0:Plane) (3*R)))≤N

theorem NormalizedHalfPlaneSequence.poissonInputs {M : ℝ} (A : NormalizedHalfPlaneSequence M) :
    BoundedPoissonInputs A.p ∧ BoundedPoissonInputs A.Y := by
  constructor
  · intro R hR
    refine ⟨4*(3*R),lpNorm (fun _ : Plane=>(13:ℝ)) 4 (volume.restrict (ball (0:Plane) (3*R))),
      by positivity,lpNorm_nonneg,?_⟩
    filter_upwards [A.smooth R hR,A.local_bounds (3*R) (by positivity)] with n hs hb
    exact ⟨hs.1,fun x hx=>(hb x hx).1,
      poisson_memLp_of_bound hR (by norm_num) hs.1 (fun x hx=>(hb x (ball_subset_closedBall hx)).2.2.1)⟩
  · intro R hR
    refine ⟨8*Real.exp (8*(3*R))*(3*R),
      lpNorm (fun _ : Plane=>72*Real.exp (8*(3*R))) 4 (volume.restrict (ball (0:Plane) (3*R))),
      by positivity,lpNorm_nonneg,?_⟩
    filter_upwards [A.smooth R hR,A.local_bounds (3*R) (by positivity)] with n hs hb
    exact ⟨hs.2,fun x hx=>(hb x hx).2.1,
      poisson_memLp_of_bound hR (by positivity) hs.2 (fun x hx=>(hb x (ball_subset_closedBall hx)).2.2.2)⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
