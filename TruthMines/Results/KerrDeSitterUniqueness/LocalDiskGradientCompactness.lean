/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientAreaDefect
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic

/-! # Strong local L¹ compactness of planar Poisson gradients

The radius-dependent smooth gradient means approximate the actual
gradients in L¹, uniformly under a Laplacian mass bound. For each
fixed radius their values and translation modulus are controlled by
the local gradient mass. Arzelà–Ascoli and completeness of L¹ give
the claimed strong subsequence, with no imposed boundary data. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal BoundedContinuousFunction
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem plane_norm_le (v : Plane) : ‖v‖≤|v 0|+|v 1| := by
  rw [PiLp.norm_eq_of_L2,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs]
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity,by nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]⟩

def radialGradientMean (r : ℝ) (u : Plane→ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 (fun j : Fin 2=>radialSmoothMean r (partialDeriv j u) x)

theorem radialGradientMean_continuous {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u)
    {r : ℝ} (hr : 0<r) : Continuous (radialGradientMean r u) := by
  unfold radialGradientMean
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2=>ℝ)).symm.continuous.comp
  exact continuous_pi fun j=>radialSmoothMean_continuous hr (partialDeriv_smooth hu j).continuous

theorem radialGradientMean_area_defect {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u)
    {r R : ℝ} (hr : 0<r) (hrR : r≤R) (c : Plane) :
    (∫ x in ball c R,‖planarGradient u x-radialGradientMean r u x‖) ≤
      2*r*(∫ y in ball c (3*R),|Laplacian.laplacian u y|) := by
  let f (j : Fin 2) (x : Plane) := |partialDeriv j u x-radialSmoothMean r (partialDeriv j u) x|
  have hf (j : Fin 2) : Continuous (f j) :=
    ((partialDeriv_smooth hu j).continuous.sub
      (radialSmoothMean_continuous hr (partialDeriv_smooth hu j).continuous)).abs
  have hF : Continuous (fun x=>‖planarGradient u x-radialGradientMean r u x‖) :=
    ((planarGradient_smooth hu).continuous.sub (radialGradientMean_continuous hu hr)).norm
  calc
    _ ≤ ∫ x in ball c R,f 0 x+f 1 x := by
      apply setIntegral_mono_on (continuous_integrableOn_ball hF _ _)
        (continuous_integrableOn_ball ((hf 0).add (hf 1)) _ _) measurableSet_ball
      intro x _
      exact plane_norm_le (planarGradient u x-radialGradientMean r u x)
    _ = (∫ x in ball c R,f 0 x)+∫ x in ball c R,f 1 x := by
      rw [integral_add (continuous_integrableOn_ball (hf 0) _ _) (continuous_integrableOn_ball (hf 1) _ _)]
    _ ≤ _ := by
      have h0 := partial_radialMean_area_defect hu 0 hr hrR c
      have h1 := partial_radialMean_area_defect hu 1 hr hrR c
      change (∫ x in ball c R,f 0 x)≤_ at h0
      change (∫ x in ball c R,f 1 x)≤_ at h1
      linarith

private theorem planar_continuous_integrable {g : Plane→Plane} (hg : Continuous g)
    (c : Plane) (R : ℝ) : IntegrableOn g (ball c R) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall

private theorem L1dist_of_functions {μ : Measure Plane} {f g : Plane→Plane}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    dist (hf.toL1 f) (hg.toL1 g)=∫ x,dist (f x) (g x) ∂μ := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1,hg.coeFn_toL1] with x hfx hgx
  rw [hfx,hgx]

private theorem gradientMean_compact {q : ℕ→Plane→ℝ} (hq : ∀ n,ContDiff ℝ ∞ (q n))
    {r R N : ℝ} (hr : 0<r) (hrR : r≤R) (hN : 0≤N) (c : Plane)
    (hmass : ∀ n,(∫ y in ball c (3*R),‖planarGradient (q n) y‖)≤N) :
    ∃ F : ℕ→(closedBall c R→ᵇPlane),
      (∀ n x,F n x=radialGradientMean r (q n) x) ∧ IsCompact (closure (range F)) := by
  let K := closedBall c R
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall c R)
  let s := 3*R/2
  have hR : 0<R := hr.trans_le hrR
  have hs : 0<s := by dsimp [s]; positivity
  have hsr : r≤s := by dsimp [s]; linarith
  have hK : K⊆ball c s := closedBall_subset_ball (by dsimp [s]; linarith)
  have hsupport := (radialMeanKernel_tsupport hr).trans (closedBall_subset_closedBall hsr)
  obtain ⟨C,hC,hb⟩ := diskConvolution_uniform_bound (radialMeanKernel_smooth r).continuous hs hsupport
  have hpart (n : ℕ) (j : Fin 2) :
      (∫ y in ball c (2*s),|partialDeriv j (q n) y|)≤N := by
    have H : 2*s=3*R := by dsimp [s]; ring
    rw [H]
    refine (setIntegral_mono_on
      (continuous_integrableOn_ball (partialDeriv_smooth (hq n) j).continuous.abs _ _)
      (continuous_integrableOn_ball (planarGradient_smooth (hq n)).continuous.norm _ _)
      measurableSet_ball (fun y _=>?_)).trans (hmass n)
    exact (show |partialDeriv j (q n) y|≤‖planarGradient (q n) y‖ by
      simpa [Real.norm_eq_abs,planarGradient] using PiLp.norm_apply_le (planarGradient (q n) y) j)
  let F₀ (n : ℕ) : C(K,Plane) := ⟨fun x=>radialGradientMean r (q n) x,
    (radialGradientMean_continuous (hq n) hr).continuousOn.domRestrict⟩
  let F (n : ℕ) : K→ᵇPlane := BoundedContinuousFunction.mkOfCompact (F₀ n)
  let A := range F
  have hrange : ∀ f : K→ᵇPlane,∀ x : K,f∈A→f x∈closedBall 0 (2*C*N) := by
    intro f x hf
    obtain ⟨n,rfl⟩:=hf
    change radialGradientMean r (q n) x∈closedBall 0 (2*C*N)
    rw [mem_closedBall_zero_iff]
    have H (j : Fin 2) : |radialSmoothMean r (partialDeriv j (q n)) x|≤C*N := by
      rw [radialSmoothMean_eq_convolution,←Real.norm_eq_abs]
      exact (hb _ (partialDeriv_smooth (hq n) j).continuous c x (hK x.property)).trans
        (mul_le_mul_of_nonneg_left (hpart n j) hC)
    refine (plane_norm_le _).trans ?_
    change |radialSmoothMean r (partialDeriv 0 (q n)) x|+
      |radialSmoothMean r (partialDeriv 1 (q n)) x|≤_
    linarith [H 0,H 1]
  have hequi : Equicontinuous ((↑) : A→K→Plane) := by
    apply UniformEquicontinuous.equicontinuous
    apply (Filter.HasBasis.uniformEquicontinuous_iff
      (Metric.uniformity_basis_dist (α:=K)) (Metric.uniformity_basis_dist (α:=Plane))).2
    intro ε hε
    obtain ⟨δ,hδ,hmod⟩ := diskConvolution_uniform_modulus
      (radialMeanKernel_smooth r).continuous hs hN hsupport (ε/2) (half_pos hε)
    refine ⟨δ,hδ,?_⟩
    intro x z hd a
    obtain ⟨n,hn⟩ := a.property
    change dist (a.val x) (a.val z)<ε
    rw [←hn]
    change dist (radialGradientMean r (q n) x) (radialGradientMean r (q n) z)<ε
    rw [dist_eq_norm]
    refine (plane_norm_le _).trans_lt ?_
    have H (j : Fin 2) : |radialSmoothMean r (partialDeriv j (q n)) x-
        radialSmoothMean r (partialDeriv j (q n)) z|<ε/2 := by
      simp only [radialSmoothMean_eq_convolution,←Real.dist_eq]
      exact hmod _ c x z (partialDeriv_smooth (hq n) j).continuous (hpart n j)
        (hK x.property) (hK z.property) hd
    change |radialSmoothMean r (partialDeriv 0 (q n)) x-
        radialSmoothMean r (partialDeriv 0 (q n)) z|+
      |radialSmoothMean r (partialDeriv 1 (q n)) x-
        radialSmoothMean r (partialDeriv 1 (q n)) z|<ε
    linarith [H 0,H 1]
  have hcompact := BoundedContinuousFunction.arzela_ascoli (closedBall (0:Plane) (2*C*N))
    (isCompact_closedBall _ _) A hrange hequi
  exact ⟨F,fun _ _=>rfl,hcompact⟩

/-- Global smooth representatives, restricted to the actual inner disk. -/
theorem gradient_local_L1_compact_global {q : ℕ→Plane→ℝ} (hq : ∀ n,ContDiff ℝ ∞ (q n))
    {R M N : ℝ} (hR : 0<R) (hM : 0≤M) (hN : 0≤N) (c : Plane)
    (hsource : ∀ n,(∫ y in ball c (3*R),|Laplacian.laplacian (q n) y|)≤M)
    (hgrad : ∀ n,(∫ y in ball c (3*R),‖planarGradient (q n) y‖)≤N) :
    ∃ ψ : ℕ→ℕ,StrictMono ψ∧∃ g : Plane→Plane,
      IntegrableOn g (ball c R) ∧
      (∀ n,IntegrableOn (fun y=>‖planarGradient (q (ψ n)) y-g y‖) (ball c R)) ∧
      Tendsto (fun n=>∫ y in ball c R,‖planarGradient (q (ψ n)) y-g y‖) atTop (𝓝 0) := by
  classical
  let μ := (volume:Measure Plane).restrict (ball c R)
  let K := closedBall c R
  let A := Plane→₁[μ]Plane
  let hI (n : ℕ) : Integrable (planarGradient (q n)) μ :=
    planar_continuous_integrable (planarGradient_smooth (hq n)).continuous c R
  let G (n : ℕ) : A := (hI n).toL1 (planarGradient (q n))
  let ext (f : K→ᵇPlane) (x : Plane) := if hx:x∈K then f ⟨x,hx⟩ else 0
  have hext (f : K→ᵇPlane) : ContinuousOn (ext f) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have E : K.domRestrict (ext f) = (f : K→Plane) := by
      funext x
      exact dite_eq_left x.property
    rw [E]
    exact f.continuous
  let hi (f : K→ᵇPlane) : Integrable (ext f) μ :=
    ((hext f).integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  let L (f : K→ᵇPlane) : A := (hi f).toL1 (ext f)
  have hL : Continuous L := by
    apply LipschitzWith.continuous (K:=⟨volume.real (ball c R),measureReal_nonneg⟩)
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro f g
    change dist ((hi f).toL1 (ext f)) ((hi g).toL1 (ext g)) ≤ _
    rw [L1dist_of_functions]
    change (∫ x,dist (ext f x) (ext g x) ∂μ)≤volume.real (ball c R)*dist f g
    have hdi : Integrable (fun x=>dist (ext f x) (ext g x)) μ := by simpa only [dist_eq_norm,Pi.sub_apply] using ((hi f).sub (hi g)).norm
    calc
      _ ≤ ∫ x,dist f g ∂μ := by
        apply integral_mono_ae hdi (integrableOn_const measure_ball_lt_top.ne)
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_ball] with x hx
        have hxK : x∈K:=ball_subset_closedBall hx
        simp only [ext,dite_eq_left hxK]
        exact BoundedContinuousFunction.dist_coe_le_dist (f:=f) (g:=g) (⟨x,hxK⟩ : K)
      _ = _ := by simp [μ,integral_const,smul_eq_mul,measureReal_def]
  have htb : TotallyBounded (range G) := by
    apply Metric.totallyBounded_iff.2
    intro ε hε
    let r := min R (ε/(8*(M+1)))
    have hr : 0<r := lt_min hR (by positivity)
    have hrR : r≤R := min_le_left _ _
    have hsmall : 2*r*M<ε/2 := by
      have hle := min_le_right R (ε/(8*(M+1)))
      have hh := (le_div_iff₀ (by positivity : 0<8*(M+1))).mp hle
      nlinarith
    obtain ⟨F,hF,hcomp⟩ := gradientMean_compact hq hr hrR hN c hgrad
    have hsub : range (L∘F)⊆L '' closure (range F) := by
      rintro x ⟨n,rfl⟩
      exact ⟨F n,subset_closure (mem_range_self n),rfl⟩
    have htot := ((hcomp.image hL).totallyBounded).subset hsub
    obtain ⟨t,ht,htcov⟩ := Metric.totallyBounded_iff.1 htot (ε/2) (half_pos hε)
    refine ⟨t,ht,?_⟩
    rintro x ⟨n,rfl⟩
    have hd : dist (G n) (L (F n))≤2*r*M := by
      change dist ((hI n).toL1 _) ((hi (F n)).toL1 _)≤_
      rw [L1dist_of_functions]
      have E : (∫ x,dist (planarGradient (q n) x) (ext (F n) x) ∂μ)=
          ∫ x in ball c R,‖planarGradient (q n) x-radialGradientMean r (q n) x‖ := by
        apply setIntegral_congr_fun measurableSet_ball
        intro x hx
        have hxK : x∈K:=ball_subset_closedBall hx
        simp only [ext,dite_eq_left hxK,dist_eq_norm]
        rw [hF n ⟨x,hxK⟩]
      rw [E]
      exact (radialGradientMean_area_defect (hq n) hr hrR c).trans
        (mul_le_mul_of_nonneg_left (hsource n) (by positivity))
    have H := htcov (mem_range_self n)
    simp only [mem_iUnion,mem_ball] at H ⊢
    obtain ⟨y,hy,hdy⟩:=H
    change dist (L (F n)) y<ε/2 at hdy
    exact ⟨y,hy,(dist_triangle _ (L (F n)) _).trans_lt (by linarith)⟩
  have hcompact : IsCompact (closure (range G)) :=
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨htb.closure,isClosed_closure.isComplete⟩
  obtain ⟨g,_,ψ,hψ,hlim⟩ := hcompact.tendsto_subseq (x:=G)
    (fun n=>subset_closure (mem_range_self n))
  have hg : Integrable (g : Plane→Plane) μ := L1.integrable_coeFn g
  refine ⟨ψ,hψ,g,hg,fun n=>( (hI (ψ n)).sub hg).norm,?_⟩
  have E (n : ℕ) : dist (G (ψ n)) g=
      ∫ y in ball c R,‖planarGradient (q (ψ n)) y-g y‖ := by
    calc
      _ = dist (G (ψ n)) (hg.toL1 (g : Plane→Plane)) :=
        congrArg (dist (G (ψ n))) (Integrable.toL1_coeFn g hg).symm
      _ = _ := by
        change dist ((hI (ψ n)).toL1 _) (hg.toL1 _) = _
        rw [L1dist_of_functions]
        simp [dist_eq_norm,μ]
  have hd := hlim.dist (tendsto_const_nhds : Tendsto (fun _ : ℕ=>g) atTop (𝓝 g))
  simpa only [Function.comp_def,dist_self,E] using hd

/-- Strong local L¹ gradient compactness under actual local source and
gradient mass bounds. The limit is an integrable vector field. -/
theorem gradient_local_L1_compact (q : ℕ→Plane→ℝ) (c : Plane)
    {R M N : ℝ} (hR : 0<R) (hM : 0≤M) (hN : 0≤N)
    (hq : ∀ n,ContDiffOn ℝ ∞ (q n) (ball c (4*R)))
    (hsource : ∀ n,(∫ y in ball c (3*R),|Laplacian.laplacian (q n) y|)≤M)
    (hgrad : ∀ n,(∫ y in ball c (3*R),‖planarGradient (q n) y‖)≤N) :
    ∃ ψ : ℕ→ℕ,StrictMono ψ∧∃ g : Plane→Plane,
      IntegrableOn g (ball c R) ∧
      (∀ n,IntegrableOn (fun y=>‖planarGradient (q (ψ n)) y-g y‖) (ball c R)) ∧
      Tendsto (fun n=>∫ y in ball c R,‖planarGradient (q (ψ n)) y-g y‖) atTop (𝓝 0) := by
  choose v hv he hlap using fun n=>exists_smooth_disk_extension
    (by positivity : 0<3*R) (by linarith : 3*R<4*R) (hq n)
  have hge (n : ℕ) : EqOn (planarGradient (v n)) (planarGradient (q n)) (ball c (3*R)) := by
    intro x hx
    have H : v n=ᶠ[𝓝 x]q n := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact he n (ball_subset_closedBall hy)
    unfold planarGradient partialDeriv
    rw [H.fderiv_eq]
  have hsource' (n : ℕ) : (∫ y in ball c (3*R),|Laplacian.laplacian (v n) y|)≤M := by
    convert hsource n using 1
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    exact congrArg abs (hlap n hy)
  have hgrad' (n : ℕ) : (∫ y in ball c (3*R),‖planarGradient (v n) y‖)≤N := by
    convert hgrad n using 1
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    exact congrArg norm (hge n hy)
  obtain ⟨ψ,hψ,g,hgi,hdi,hlim⟩ := gradient_local_L1_compact_global hv hR hM hN c hsource' hgrad'
  have E (n : ℕ) : EqOn (fun y=>‖planarGradient (v (ψ n)) y-g y‖)
      (fun y=>‖planarGradient (q (ψ n)) y-g y‖) (ball c R) := by
    intro y hy
    exact congrArg (fun a=>‖a-g y‖) (hge (ψ n) (ball_subset_ball (by linarith) hy))
  refine ⟨ψ,hψ,g,hgi,fun n=>(hdi n).congr_fun (E n) measurableSet_ball,?_⟩
  have H (n : ℕ) : (∫ y in ball c R,‖planarGradient (v (ψ n)) y-g y‖)=
      ∫ y in ball c R,‖planarGradient (q (ψ n)) y-g y‖ :=
    setIntegral_congr_fun measurableSet_ball (E n)
  simpa only [H] using hlim

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
