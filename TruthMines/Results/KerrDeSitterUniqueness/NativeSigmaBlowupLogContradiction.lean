/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSigmaBlowupEstimates
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskLiouville
import Mathlib.Tactic

/-! # Logarithmic obstruction to the first interior sigma blow-up

The last mean-value argument of §5.1 can be applied before taking a
limit. A fixed positive amount of negative Laplacian on the unit
disk forces the boundary circle mean to decrease logarithmically.
Since every rescaled disk eventually lies in the physical interior,
where the normalized lapse is positive, this contradicts its value
one at the origin whenever sigma has a bounded lower value on the
unit disk.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators Laplacian ENNReal NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- The exact finite-radius version of the nonnegative superharmonic
Liouville contradiction, using the actual planar Green integral. -/
theorem nonnegative_superharmonic_disk_mass_bound {u : Plane→ℝ} {R m : ℝ}
    (hR : 1<R)
    (hu : ContDiffOn ℝ ∞ u (ball 0 (2*R))) (h0 : u 0=1)
    (hpos : ∀x∈closedBall (0:Plane) R,0≤u x)
    (hlap : ∀x∈ball (0:Plane) R,Δ u x≤0)
    (hsource : ∀x∈ball (0:Plane) 1,m≤ -Δ u x) :
    Real.log R*(m*(surfaceMass/2))≤surfaceMass := by
  have hr : 0<R := by linarith
  obtain ⟨v,hv,he,hl⟩ := exists_smooth_disk_extension hr (show R<2*R by linarith) hu
  have hV0 : v 0=1 := (he (mem_closedBall_self hr.le)).trans h0
  have hVpos (x : Plane) (hx : x∈closedBall 0 R) : 0≤v x := by rw [he hx]; exact hpos x hx
  have hS : 0≤sphereIntegral v R := by
    unfold sphereIntegral
    apply integral_nonneg
    intro w
    apply hVpos
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have hw : ‖(w:Plane)‖=1 := by exact mem_sphere_zero_iff_norm.mp w.property
    rw [hw,mul_one]
  let f (x : Plane) := -Δ v x
  have hf : Continuous f := (laplacian_continuous hv).neg
  have hfn (x : Plane) (hx : x∈ball 0 R) : 0≤f x := by
    unfold f
    rw [hl hx]
    exact neg_nonneg.mpr (hlap x hx)
  have hfm (x : Plane) (hx : x∈ball 0 1) : m≤f x := by
    unfold f
    rw [hl (ball_subset_ball hR.le hx)]
    exact hsource x hx
  have hLog : 0≤Real.log R := Real.log_nonneg hR.le
  have hI := continuous_mul_diskLog_integrableOn hr hf
  have hsmall : ball (0:Plane) 1⊆ball 0 R := ball_subset_ball hR.le
  have hM : Real.log R*(m*(surfaceMass/2))≤
      ∫ x in ball (0:Plane) 1,f x*diskLog R x := by
    have hi : IntegrableOn (fun _ : Plane=>Real.log R*m) (ball 0 1) :=
      continuous_integrableOn_ball continuous_const 0 1
    have hh : ∀ᵐ x ∂volume.restrict (ball (0:Plane) 1),
        Real.log R*m≤f x*diskLog R x := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae ((volume:Measure Plane).ae_ne 0)] with x hx hn
      have hnorm : 0<‖x‖ := norm_pos_iff.mpr hn
      have hnorm' : ‖x‖<1 := mem_ball_zero_iff.mp hx
      have hlogx : Real.log R≤diskLog R x := by
        unfold diskLog
        apply Real.log_le_log hr
        exact (le_div_iff₀ hnorm).2 (by nlinarith)
      calc
        Real.log R*m≤Real.log R*f x := mul_le_mul_of_nonneg_left (hfm x hx) hLog
        _≤f x*diskLog R x := by rw [mul_comm (Real.log R)]; exact
          mul_le_mul_of_nonneg_left hlogx (hfn x (hsmall hx))
    have H := integral_mono_ae hi (hI.mono_set hsmall) hh
    rw [setIntegral_const,diskVolume_real _ (by norm_num : (0:ℝ)≤1),smul_eq_mul] at H
    nlinarith only [H]
  have hmon :
      (∫ x in ball (0:Plane) 1,f x*diskLog R x)≤∫ x in ball (0:Plane) R,f x*diskLog R x := by
    exact setIntegral_mono_set hI (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact mul_nonneg (hfn x hx) (diskLog_nonneg hr hx)) hsmall.eventuallySubset
  have H := sphereIntegral_sub_center_eq_log hv hr
  rw [hV0,mul_one] at H
  have hIeq : (∫ x in ball (0:Plane) R,f x*diskLog R x)=
      -(∫ x in ball (0:Plane) R,Δ v x*diskLog R x) := by
    simp only [f,neg_mul,integral_neg]
  rw [hIeq,←H] at hmon
  linarith [hM,hmon,hS]

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift.NativeSigmaBlowup

variable {Λ J L c d : ℝ} (B : NativeSigmaBlowup Λ J L c d)

/-- Once the first-scale Ernst gradients are locally bounded, the
actual conformal factor has bounded Laplacian on every fixed disk. -/
theorem sigma_laplacian_bound (hΛ : 0<Λ)
    (hgrad : ∀R>0,∃K≥0,∀ᶠ n in atTop,∀z∈ball (0:E₂) R,
      hyperbolicEnergy (B.p n) (B.Y n) z≤K) :
    ∀R>0,∃M≥0,∀ᶠ n in atTop,∀z∈ball (0:E₂) R,|Δ (B.σ n) z|≤M := by
  intro R hR
  obtain ⟨K,hK,hg⟩ := hgrad R hR
  obtain ⟨D,hD,hd⟩ := B.local_drift_force hΛ hR
  refine ⟨2*K+2*D*(K+1),by positivity,?_⟩
  filter_upwards [hg,hd,B.windows R hR] with n hn hdn hw
  intro z hz
  have hi := hw.1 (blowupAffine_mem_ball (B.scalePos n) hz)
  obtain ⟨_,hp,hq,_,_⟩ := B.fields_smoothAt n z hi
  have H := B.equations n z hi
  have he := hn z hz
  simp only [hyperbolicEnergy,gradSq,Fin.sum_univ_two] at he
  have he0 : |partialDeriv 0 (B.p n) z|≤K+1 := by
    have H0 : partialDeriv 0 (B.p n) z^2≤K := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (partialDeriv 0 (B.p n) z-1),
      sq_nonneg (partialDeriv 0 (B.p n) z+1)]
  have he1 : |partialDeriv 1 (B.p n) z|≤K+1 := by
    have H1 : partialDeriv 1 (B.p n) z^2≤K := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (partialDeriv 1 (B.p n) z-1),
      sq_nonneg (partialDeriv 1 (B.p n) z+1)]
  have hsum0 : 0≤physicalGradientDot (B.p n) (B.p n) z := by
    unfold physicalGradientDot
    exact Finset.sum_nonneg fun i _=>mul_self_nonneg _
  have hsum1 : physicalGradientDot (B.p n) (B.p n) z≤K := by
    simp only [physicalGradientDot,Fin.sum_univ_two]
    nlinarith
  have hz0 : 0≤∑ i : Fin 2,(hyperbolicZ (B.p n) (B.Y n) i z)^2 :=
    Finset.sum_nonneg fun i _=>sq_nonneg _
  have hz1 : (∑ i : Fin 2,(hyperbolicZ (B.p n) (B.Y n) i z)^2)≤K := by
    simp only [Fin.sum_univ_two]
    nlinarith
  have hd0 : |B.drift n z 0*partialDeriv 0 (B.p n) z|≤D*(K+1) := by
    rw [abs_mul]
    exact mul_le_mul ((hdn z hz).1 0) he0 (abs_nonneg _) hD
  have hd1 : |B.drift n z 1*partialDeriv 1 (B.p n) z|≤D*(K+1) := by
    rw [abs_mul]
    exact mul_le_mul ((hdn z hz).1 1) he1 (abs_nonneg _) hD
  have hdr : |∑ i : Fin 2,B.drift n z i*partialDeriv i (B.p n) z|≤2*D*(K+1) := by
    simp only [Fin.sum_univ_two]
    exact (abs_add_le _ _).trans (by linarith only [hd0,hd1])
  have hσ : Δ (B.σ n) z=Δ (B.q n) z-Δ (B.p n) z := by
    exact (hq.of_le (by simp)).laplacian_sub (hp.of_le (by simp))
  rw [hσ,H.2.1,H.2.2.1]
  have hrw : -physicalGradientDot (B.p n) (B.p n) z-
      (∑ i : Fin 2,(hyperbolicZ (B.p n) (B.Y n) i z)^2)-B.potential n z-
      (-(∑ i : Fin 2,B.drift n z i*partialDeriv i (B.p n) z)-
      2*(∑ i : Fin 2,(hyperbolicZ (B.p n) (B.Y n) i z)^2)-B.potential n z) =
      -physicalGradientDot (B.p n) (B.p n) z+
      (∑ i : Fin 2,(hyperbolicZ (B.p n) (B.Y n) i z)^2)+
      ∑ i : Fin 2,B.drift n z i*partialDeriv i (B.p n) z := by ring
  rw [hrw]
  calc
    _≤|(-physicalGradientDot (B.p n) (B.p n) z)+
        (∑ i : Fin 2,(hyperbolicZ (B.p n) (B.Y n) i z)^2)|+
        |∑ i : Fin 2,B.drift n z i*partialDeriv i (B.p n) z| := abs_add_le _ _
    _≤_ := by
      have H1 := abs_add_le (-physicalGradientDot (B.p n) (B.p n) z)
        (∑ i : Fin 2,(hyperbolicZ (B.p n) (B.Y n) i z)^2)
      rw [abs_neg,abs_of_nonneg hsum0,abs_of_nonneg hz0] at H1
      linarith only [H1,hsum1,hz1,hdr]

/-- A bounded lower sigma on one fixed disk already contradicts a
nonnegative normalized lapse on all expanding physical disks. -/
theorem impossible_of_sigma_lower (hΛ : 0<Λ)
    (hσ : ∃C≥0,∀ᶠ n in atTop,∀z∈closedBall (0:E₂) 1,-C≤B.σ n z) : False := by
  obtain ⟨C,hC,hC'⟩ := hσ
  obtain ⟨D,hD,hD'⟩ := B.lapse_harnack hΛ (by norm_num : (0:ℝ)<1)
  have hDp : 0<D := by linarith
  let m := (2*Λ*Real.exp (-2*C))/D
  have hm : 0<m := by dsimp [m]; positivity
  let R := Real.exp ((surfaceMass+1)/(m*(surfaceMass/2)))
  have hR : 1<R := Real.one_lt_exp_iff.mpr (by positivity [surfaceMass_pos])
  have hR' : 0<2*R := by positivity
  have H : ∀ᶠ _n : ℕ in atTop,Real.log R*(m*(surfaceMass/2))≤surfaceMass := by
    filter_upwards [hC',hD',B.windows (2*R) hR'] with n hcn hdn hn
    have hs := B.fields_smoothOn n hn.1
    have hi (z : E₂) (hz : z∈ball 0 (2*R)) :=
      hn.1 (blowupAffine_mem_ball (B.scalePos n) hz)
    have hsub : closedBall (0:E₂) R⊆ball 0 (2*R) :=
      closedBall_subset_ball (by linarith)
    have hpos (z : E₂) (hz : z∈closedBall 0 R) : 0≤B.ρ n z :=
      (blowupRho_pos (B.space n) (B.twist n) (B.centerInterior n) (hi z (hsub hz))).le
    have hEq (z : E₂) (hz : z∈ball 0 R) :=
      (B.equations n z (hi z (hsub (ball_subset_closedBall hz)))).1
    have hlap (z : E₂) (hz : z∈ball 0 R) : Δ (B.ρ n) z≤0 := by
      rw [hEq z hz]
      have hh := hpos z (ball_subset_closedBall hz)
      have hp : 0≤B.potential n z := by unfold potential; positivity
      nlinarith only [mul_nonneg hp hh]
    have hsource (z : E₂) (hz : z∈ball 0 1) : m≤ -Δ (B.ρ n) z := by
      have hz' := ball_subset_closedBall hz
      have hp : Real.exp (-2*C)≤Real.exp (2*B.σ n z) :=
        Real.exp_le_exp.mpr (by linarith [hcn z hz'])
      have hρ := (hdn z hz').1
      have hρpos : 0≤B.ρ n z := (one_div_pos.mpr hDp).le.trans hρ
      have hmul := mul_le_mul hp hρ (one_div_pos.mpr hDp).le (Real.exp_pos _).le
      rw [hEq z (ball_subset_ball hR.le hz)]
      unfold potential m
      calc
        _= (2*Λ)*(Real.exp (-2*C)*(1/D)) := by ring
        _≤ (2*Λ)*(Real.exp (2*B.σ n z)*B.ρ n z) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
        _=_ := by ring
    exact nonnegative_superharmonic_disk_mass_bound hR hs.1
      (B.center_values n).1 hpos hlap hsource
  have h := H.exists
  obtain ⟨_,H'⟩ := h
  dsimp only [R] at H'
  rw [Real.log_exp] at H'
  have hne : m*(surfaceMass/2)≠0 := by positivity [surfaceMass_pos]
  rw [div_mul_cancel₀ _ hne] at H'
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift.NativeSigmaBlowup
end
