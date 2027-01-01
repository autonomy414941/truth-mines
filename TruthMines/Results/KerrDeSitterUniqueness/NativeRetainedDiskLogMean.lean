/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRetainedDiskScaling
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOddBoundaryDensityMean
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskRetainedPotential

/-! # Conditional retained-disc logarithmic normal comparison

The actual odd reflected density and its even potential are rescaled
to the existing local boundary comparison. The output concerns the
mean of the logarithm on the actual affine reference disk, not the
logarithm of a density mean.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- Actual local conditions on the density and potential before the affine
rescaling. The observation disk has radius h/2 and centre (0,y). -/
structure RetainedOddDensityData (f Q : E₂ → ℝ) (y h : ℝ) : Prop where
  density_smooth : ContDiffOn ℝ ∞ f (ball (microscopicEuclidean (0,y)) h)
  potential_smooth : ContDiffOn ℝ ∞ Q (ball (microscopicEuclidean (0,y)) h)
  density_odd : ∀ x t, microscopicEuclidean (x,t) ∈ ball (microscopicEuclidean (0,y)) (h/2) →
    f (microscopicEuclidean (-x,t)) = -f (microscopicEuclidean (x,t))
  potential_even : ∀ x t, microscopicEuclidean (x,t) ∈ ball (microscopicEuclidean (0,y)) (h/2) →
    Q (microscopicEuclidean (-x,t)) = Q (microscopicEuclidean (x,t))
  density_pos : ∀ z ∈ ball (microscopicEuclidean (0,y)) (h/2), 0<z 0 → 0<f z
  edge_pos : ∀ z ∈ ball (microscopicEuclidean (0,y)) (h/2), z 0=0 → 0<partialDeriv 0 f z
  equation : ∀ z ∈ ball (microscopicEuclidean (0,y)) (h/2), 0<z 0 →
    Laplacian.laplacian f z = -(Q z*f z)
  potential_nonneg : ∀ z ∈ ball (microscopicEuclidean (0,y)) (h/2), 0≤Q z

private theorem retainedReference_geometry {h r y : ℝ} (hh : 0<h) (hr : 0<r) (hr₁ : r≤1/8)
    {z : E₂} (hz : z ∈ closedBall (microscopicEuclidean (h*r/4,y)) (h*r/8)) :
    z ∈ ball (microscopicEuclidean (0,y)) (h/2) ∧ 0<z 0 := by
  let d := microscopicEuclidean (h*r/4,y)
  let c := microscopicEuclidean (0,y)
  have hnorm : ‖z-d‖ ≤ h*r/8 := by simpa [d,mem_closedBall,dist_eq_norm] using hz
  have hd₀ : d 0=h*r/4 := rfl
  have hdc : d-c=microscopicEuclidean (h*r/4,0) := by
    ext i
    fin_cases i <;> simp [d,c,microscopicEuclidean,PiLp.sub_apply]
  have hnormc : ‖d-c‖ ≤ h*r/4 := by
    rw [hdc]
    simpa [abs_of_pos (by positivity : 0<h*r/4)] using microscopicEuclidean_norm_le
      ((h*r/4,0):OrbitPlane)
  have htri := norm_add_le (z-d) (d-c)
  rw [sub_add_sub_cancel] at htri
  have hrh := mul_le_mul_of_nonneg_left hr₁ hh.le
  have hcoord := (microscopic_coordinate_abs_le (z-d) 0).trans hnorm
  change |z 0-d 0|≤_ at hcoord
  rw [hd₀] at hcoord
  have hl := (abs_le.mp hcoord).1
  have hprod : 0 < h*r := mul_pos hh hr
  constructor
  · change z∈ball c (h/2)
    rw [mem_ball,dist_eq_norm]
    linarith
  · linarith

/-- A uniform reference disk and genuine logarithmic comparison from the
actual normalized cubic moment of the physical potential. -/
theorem retainedOddDensity_log_mean_concentric {M : ℝ} (hM : 0≤M) :
    ∃ r>0, r≤1/8 ∧ ∀ (f Q : E₂ → ℝ) (y h : ℝ), 0<h →
      RetainedOddDensityData f Q y h →
      (∫ z in ball (0:E₂) (1/2), |retainedScaledPotential Q y h z|^3)≤M →
      ∀ d : ℝ, 0<d → d≤r/4 →
      let c:=microscopicEuclidean (h*r/4,y)
      let a:=partialDeriv 0 f (microscopicEuclidean (0,y))
      IntegrableOn (fun z=>Real.log (f z)) (ball c ((h/2)*d)) ∧
      |diskMean (fun z=>Real.log (f z)) c ((h/2)*d)-Real.log ((h*r/2)*a)| ≤ Real.log 2048 := by
  obtain ⟨r,hr,hr₁,H⟩ := oddDensity_boundary_log_mean_comparison_concentric
    (M:=M/16) (by positivity)
  refine ⟨r,hr,hr₁,?_⟩
  intro f Q y h hh data hMom d hd hdR
  dsimp only
  let c:=microscopicEuclidean (0,y)
  let s:=h/2
  have hs : 0<s := by dsimp [s]; positivity
  let g:=blowupScalar f c s 1 0
  let V:=retainedScaledPotential Q y s
  let G:=g∘microscopicEuclidean
  let W:=V∘microscopicEuclidean
  have hmap1 (z:E₂) (hz:z∈ball (0:E₂) 1) :
      blowupAffine c s z∈ball c (h/2) := by
    simpa [s] using blowupAffine_mem_ball (z₀:=c) hs hz
  have hmap2 (z:E₂) (hz:z∈ball (0:E₂) 2) :
      blowupAffine c s z∈ball c h := by
    have H' := blowupAffine_mem_ball (z₀:=c) hs hz
    simpa [s] using H'
  have hmap1' (z:E₂) (hz:z∈ball (0:E₂) 1) :
      blowupAffine c s z∈ball c h :=
    ball_subset_ball (by linarith : h/2≤h) (hmap1 z hz)
  have hg : ContDiffOn ℝ ∞ g (ball (0:E₂) 2) := by
    intro z hz
    exact (blowupScalar_smoothAt (data.density_smooth.contDiffAt
      (isOpen_ball.mem_nhds (hmap2 z hz)))).contDiffWithinAt
  have hVeq : V=blowupScalar Q c s (s^2) 0 := by funext z; simp [V,retainedScaledPotential,blowupScalar,c]
  have hv : ContDiffOn ℝ ∞ V (ball (0:E₂) 2) := by
    rw [hVeq]
    intro z hz
    exact (blowupScalar_smoothAt (data.potential_smooth.contDiffAt
      (isOpen_ball.mem_nhds (hmap2 z hz)))).contDiffWithinAt
  have hgO : ContDiffOn ℝ ∞ G (microscopicEuclidean ⁻¹' ball (0:E₂) 2) :=
    hg.comp microscopicEuclidean_smooth.contDiffOn (fun _ hz=>hz)
  have hvO : ContDiffOn ℝ ∞ W (microscopicEuclidean ⁻¹' ball (0:E₂) 2) :=
    hv.comp microscopicEuclidean_smooth.contDiffOn (fun _ hz=>hz)
  have hcoords (x t : ℝ) :
      blowupAffine c s (microscopicEuclidean (x,t))=microscopicEuclidean (s*x,s*t+y) :=
    retainedEdgeAffine_coords y s x t
  have hnormal (z : E₂) : (blowupAffine c s z) 0 = s*z 0 := by
    simp [blowupAffine,c,microscopicEuclidean,PiLp.smul_apply,PiLp.add_apply]
  have hgval (z : E₂) : g z=f (blowupAffine c s z) := by simp [g,blowupScalar]
  have hvval (z : E₂) : V z=s^2*Q (blowupAffine c s z) := rfl
  have hodd (x t : ℝ) (hz : microscopicEuclidean (x,t)∈ball (0:E₂) 1) :
      G (-x,t)= -G (x,t) := by
    have hp:=hmap1 _ hz
    rw [hcoords] at hp
    change g (microscopicEuclidean (-x,t)) = -g (microscopicEuclidean (x,t))
    rw [hgval,hgval,hcoords,hcoords,show s*(-x)=-(s*x) by ring]
    exact data.density_odd (s*x) (s*t+y) hp
  have heven (x t : ℝ) (hz : microscopicEuclidean (x,t)∈ball (0:E₂) 1) :
      W (-x,t)=W (x,t) := by
    have hp:=hmap1 _ hz
    rw [hcoords] at hp
    change V (microscopicEuclidean (-x,t))=V (microscopicEuclidean (x,t))
    rw [hvval,hvval,hcoords,hcoords,show s*(-x)=-(s*x) by ring,data.potential_even (s*x) (s*t+y) hp]
  have hpos (p : OrbitPlane) (hp : 0<p.1) (hz : microscopicEuclidean p∈ball (0:E₂) 1) :
      0<G p := by
    change 0<g (microscopicEuclidean p)
    rw [hgval]
    apply data.density_pos _ (hmap1 _ hz)
    rw [hnormal]
    exact mul_pos hs hp
  have hD (p : OrbitPlane) (hz : microscopicEuclidean p∈ball (0:E₂) 1) :
      orbD 0 G p = s*partialDeriv 0 f (blowupAffine c s (microscopicEuclidean p)) := by
    have hs' := (hg.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num : (1:ℝ)≤2) hz))).differentiableAt
      (by simp)
    rw [retainedPacked_orbD_at hs' 0]
    change partialDeriv 0 (blowupScalar f c s 1 0) (microscopicEuclidean p) = _
    rw [blowupScalar_partial
      ((data.density_smooth.contDiffAt (isOpen_ball.mem_nhds (hmap1' _ hz))).differentiableAt (by simp))]
    ring
  have hedge (t : ℝ) (hz : microscopicEuclidean (0,t)∈ball (0:E₂) 1) :
      0<orbD 0 G (0,t) := by
    rw [hD _ hz]
    exact mul_pos hs (data.edge_pos _ (hmap1 _ hz) (by rw [hnormal]; change s*0=0; ring))
  have hPDE (p : OrbitPlane) (hp : 0<p.1) (hz : microscopicEuclidean p∈ball (0:E₂) 1) :
      conformalLaplacian 1 G p = -(W p*G p) := by
    rw [retainedPacked_laplacianOn isOpen_ball hg (ball_subset_ball (by norm_num : (1:ℝ)≤2) hz)]
    change Δ (blowupScalar f c s 1 0) (microscopicEuclidean p) = _
    rw [blowupScalar_laplacian isOpen_ball data.density_smooth (hmap1' _ hz),
      data.equation _ (hmap1 _ hz) (by rw [hnormal]; exact mul_pos hs hp)]
    change 1*s^2*-(Q (blowupAffine c s (microscopicEuclidean p))*
      f (blowupAffine c s (microscopicEuclidean p))) =
        -(V (microscopicEuclidean p)*g (microscopicEuclidean p))
    rw [hvval,hgval]
    ring
  have hnon (z : E₂) (hz : z∈ball (0:E₂) 1) : 0≤W (euclideanPlane z) := by
    change 0≤V (microscopicEuclidean (euclideanPlane z))
    rw [microscopicEuclidean_leftInv,hvval]
    exact mul_nonneg (sq_nonneg _) (data.potential_nonneg _ (hmap1 _ hz))
  have hMom' : (∫ z in ball (0:E₂) 1, |W (euclideanPlane z)|^(3:ℝ))≤M/16 := by
    have E : (∫ z in ball (0:E₂) 1, |W (euclideanPlane z)|^(3:ℝ)) =
        ∫ z in ball (0:E₂) 1, |retainedScaledPotential Q y s z|^(3:ℝ) := by
      apply setIntegral_congr_fun measurableSet_ball
      intro z hz
      change |V (microscopicEuclidean (euclideanPlane z))|^(3:ℝ)=_
      rw [microscopicEuclidean_leftInv]
    rw [E,show s=h/2 from rfl,retainedScaledPotential_half_cubic]
    linarith
  obtain ⟨_,hmean⟩ := H G W hgO hodd hvO heven hpos hedge hPDE hnon hMom' d hd hdR
  let c₀ := microscopicEuclidean (r/2,0)
  let u (z : E₂) := Real.log (f z)
  have hGlog : (fun z:E₂=>Real.log (G (euclideanPlane z))) =
      fun z=>u (blowupAffine c s z) := by
    funext z
    change Real.log (g (microscopicEuclidean (euclideanPlane z)))=_
    simp [microscopicEuclidean_leftInv,hgval,u]
  have hc₀ : blowupAffine c s c₀=microscopicEuclidean (h*r/4,y) := by
    unfold c c₀
    rw [retainedEdgeAffine_coords]
    congr 1
    ext <;> simp [s]
    ring
  have hzero : microscopicEuclidean (0,0)=(0:E₂) := by ext i; fin_cases i <;> rfl
  have hzeroBall : microscopicEuclidean (0,0)∈ball (0:E₂) 1 := by rw [hzero]; simp
  have hDN : r*orbD 0 G (0,0) =
      (h*r/2)*partialDeriv 0 f (microscopicEuclidean (0,y)) := by
    rw [hD _ hzeroBall,hzero,blowupAffine_zero]
    unfold c s
    ring
  change |diskMean (fun z:E₂=>Real.log (G (euclideanPlane z))) c₀ d-
    Real.log (r*orbD 0 G (0,0))|≤Real.log 2048 at hmean
  rw [hGlog,retainedDiskMean_affine u c c₀ hs hd,hc₀,hDN] at hmean
  have hradius : (h/2)*d ≤ h*r/8 := by
    have H := mul_le_mul_of_nonneg_left hdR (by positivity : 0≤h/2)
    nlinarith only [H]
  have hcsub : closedBall (microscopicEuclidean (h*r/4,y)) ((h/2)*d) ⊆ ball c h :=
    fun z hz => ball_subset_ball (by linarith : h/2≤h)
      (retainedReference_geometry hh hr hr₁ (closedBall_subset_closedBall hradius hz)).1
  have hcont : ContinuousOn u (closedBall (microscopicEuclidean (h*r/4,y)) ((h/2)*d)) := by
    apply (data.density_smooth.continuousOn.mono hcsub).log
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := retainedReference_geometry hh hr hr₁ (closedBall_subset_closedBall hradius hz)
    exact (data.density_pos _ hz₁ hz₂).ne'
  exact ⟨(hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall,hmean⟩

/-- The original radius is the maximal concentric choice. -/
theorem retainedOddDensity_log_mean {M : ℝ} (hM : 0≤M) :
    ∃ r>0, r≤1/8 ∧ ∀ (f Q : E₂ → ℝ) (y h : ℝ), 0<h →
      RetainedOddDensityData f Q y h →
      (∫ z in ball (0:E₂) (1/2), |retainedScaledPotential Q y h z|^3)≤M →
      let c:=microscopicEuclidean (h*r/4,y)
      let a:=partialDeriv 0 f (microscopicEuclidean (0,y))
      IntegrableOn (fun z=>Real.log (f z)) (ball c (h*r/8)) ∧
      |diskMean (fun z=>Real.log (f z)) c (h*r/8)-Real.log ((h*r/2)*a)| ≤ Real.log 2048 := by
  obtain ⟨r,hr,hr₁,H⟩ := retainedOddDensity_log_mean_concentric hM
  refine ⟨r,hr,hr₁,?_⟩
  intro f Q y h hh data hm
  have H' := H f Q y h hh data hm (r/4) (by positivity) le_rfl
  simpa only [show (h/2)*(r/4)=h*r/8 by ring] using H'

/-- The preceding cubic-moment proof supplies the genuine local
comparison when all its retained-centre inputs have been established.
The potential identity is the actual physical affine rescaling. -/
theorem retainedDiskPotential_log_normal_reference_concentric {A B : ℝ} (hA : 0≤A) (hB : 0≤B) :
    ∃ ε>0, ∃ r>0, r≤1/8 ∧ ∀ (W a F : Plane → ℝ) (k : ℝ)
        (f Q : E₂ → ℝ) (y h : ℝ), 0<h → 0≤k →
      ContDiffOn ℝ ∞ W (ball (0:Plane) 4) →
      ContDiffOn ℝ ∞ a (ball (0:Plane) 4) →
      (∀ x∈ball (0:Plane) 3, |F x|≤B) →
      (∀ x∈ball (0:Plane) 3, Laplacian.laplacian W x≤0) →
      (∫ x in ball (0:Plane) 3, -Laplacian.laplacian W x)≤ε →
      (∫ x in ball (0:Plane) 3, gradientMagnitude W x)≤1 →
      (∫ x in ball (0:Plane) 3, (gradientMagnitude a x)^2)≤ε →
      IntegrableOn (retainedDiskPotential W a F k) (ball (0:Plane) 3) →
      (∫ x in ball (0:Plane) 3, retainedDiskPotential W a F k x)≤A*ε →
      RetainedOddDensityData f Q y h →
      (∀ z∈ball (0:E₂) 3, retainedScaledPotential Q y h z=retainedDiskPotential W a F k z) →
      ∀ b : ℝ, 0<b → b≤r/4 →
      let c:=microscopicEuclidean (h*r/4,y)
      let d:=partialDeriv 0 f (microscopicEuclidean (0,y))
      IntegrableOn (fun z=>Real.log (f z)) (ball c ((h/2)*b)) ∧
      |diskMean (fun z=>Real.log (f z)) c ((h/2)*b)-Real.log ((h*r/2)*d)|≤Real.log 2048 := by
  obtain ⟨ε,hε,C,hC,H⟩ := retainedDiskPotential_cubic_bound hA hB
  obtain ⟨r,hr,hr₁,Hr⟩ := retainedOddDensity_log_mean_concentric hC
  refine ⟨ε,hε,r,hr,hr₁,?_⟩
  intro W a F k f Q y h hh hk hW ha hF hneg hsource hgrad hEa hQI hQ data he
  obtain ⟨_,hbound⟩ := H W a F k hk hW ha hF hneg hsource hgrad hEa hQI hQ
  apply Hr f Q y h hh data
  refine (setIntegral_congr_fun measurableSet_ball ?_).trans_le hbound
  intro z hz
  change |retainedScaledPotential Q y h z|^3=retainedDiskPotential W a F k z^3
  have hnon : 0≤retainedDiskPotential W a F k z :=
    mul_nonneg hk (Real.exp_pos _).le
  rw [he z (ball_subset_ball (by norm_num : (1/2:ℝ)≤3) hz),abs_of_nonneg hnon]

/-- The original maximal reference-disk conclusion, with its original hypotheses. -/
theorem retainedDiskPotential_log_normal_reference {A B : ℝ} (hA : 0≤A) (hB : 0≤B) :
    ∃ ε>0, ∃ r>0, r≤1/8 ∧ ∀ (W a F : Plane → ℝ) (k : ℝ)
        (f Q : E₂ → ℝ) (y h : ℝ), 0<h → 0≤k →
      ContDiffOn ℝ ∞ W (ball (0:Plane) 4) →
      ContDiffOn ℝ ∞ a (ball (0:Plane) 4) →
      (∀ x∈ball (0:Plane) 3, |F x|≤B) →
      (∀ x∈ball (0:Plane) 3, Laplacian.laplacian W x≤0) →
      (∫ x in ball (0:Plane) 3, -Laplacian.laplacian W x)≤ε →
      (∫ x in ball (0:Plane) 3, gradientMagnitude W x)≤1 →
      (∫ x in ball (0:Plane) 3, (gradientMagnitude a x)^2)≤ε →
      IntegrableOn (retainedDiskPotential W a F k) (ball (0:Plane) 3) →
      (∫ x in ball (0:Plane) 3, retainedDiskPotential W a F k x)≤A*ε →
      RetainedOddDensityData f Q y h →
      (∀ z∈ball (0:E₂) 3, retainedScaledPotential Q y h z=retainedDiskPotential W a F k z) →
      let c:=microscopicEuclidean (h*r/4,y)
      let d:=partialDeriv 0 f (microscopicEuclidean (0,y))
      IntegrableOn (fun z=>Real.log (f z)) (ball c (h*r/8)) ∧
      |diskMean (fun z=>Real.log (f z)) c (h*r/8)-Real.log ((h*r/2)*d)|≤Real.log 2048 := by
  obtain ⟨ε,hε,r,hr,hr₁,H⟩ := retainedDiskPotential_log_normal_reference_concentric hA hB
  refine ⟨ε,hε,r,hr,hr₁,?_⟩
  intro W a F k f Q y h hh hk hW ha hF hneg hsource hgrad hEa hQI hQ data he
  have H' := H W a F k f Q y h hh hk hW ha hF hneg hsource hgrad hEa hQI hQ data he
    (r/4) (by positivity) le_rfl
  simpa only [show (h/2)*(r/4)=h*r/8 by ring] using H'

/-- The reference disk of radius one sixty-fourth of its height,
matching the actual Whitney reference disk. -/
theorem retainedDiskPotential_log_normal_reference_whitney {A B : ℝ} (hA : 0≤A) (hB : 0≤B) :
    ∃ ε>0, ∃ r>0, r≤1/8 ∧ ∀ (W a F : Plane → ℝ) (k : ℝ)
        (f Q : E₂ → ℝ) (y h : ℝ), 0<h → 0≤k →
      ContDiffOn ℝ ∞ W (ball (0:Plane) 4) →
      ContDiffOn ℝ ∞ a (ball (0:Plane) 4) →
      (∀ x∈ball (0:Plane) 3, |F x|≤B) →
      (∀ x∈ball (0:Plane) 3, Laplacian.laplacian W x≤0) →
      (∫ x in ball (0:Plane) 3, -Laplacian.laplacian W x)≤ε →
      (∫ x in ball (0:Plane) 3, gradientMagnitude W x)≤1 →
      (∫ x in ball (0:Plane) 3, (gradientMagnitude a x)^2)≤ε →
      IntegrableOn (retainedDiskPotential W a F k) (ball (0:Plane) 3) →
      (∫ x in ball (0:Plane) 3, retainedDiskPotential W a F k x)≤A*ε →
      RetainedOddDensityData f Q y h →
      (∀ z∈ball (0:E₂) 3, retainedScaledPotential Q y h z=retainedDiskPotential W a F k z) →
      let c:=microscopicEuclidean (h*r/4,y)
      let d:=partialDeriv 0 f (microscopicEuclidean (0,y))
      IntegrableOn (fun z=>Real.log (f z)) (ball c (h*r/256)) ∧
      |diskMean (fun z=>Real.log (f z)) c (h*r/256)-Real.log ((h*r/2)*d)|≤Real.log 2048 := by
  obtain ⟨ε,hε,r,hr,hr₁,H⟩ := retainedDiskPotential_log_normal_reference_concentric hA hB
  refine ⟨ε,hε,r,hr,hr₁,?_⟩
  intro W a F k f Q y h hh hk hW ha hF hneg hsource hgrad hEa hQI hQ data he
  have H' := H W a F k f Q y h hh hk hW ha hF hneg hsource hgrad hEa hQI hQ data he
    (r/128) (by positivity) (by linarith)
  simpa only [show (h/2)*(r/128)=h*r/256 by ring] using H'

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
