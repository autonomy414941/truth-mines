/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonCompactTranslation
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskMollifiedCompactness

/-! # Local C¹ precompactness for bounded signed Poisson data

The actual value/first derivative maps are uniformly bounded and
equicontinuous by the translation-difference estimates. Arzelà–Ascoli
on the inner closed disk and the derivative-of-uniform-limit theorem
identify the limiting derivative on its interior. Smooth disk extension
then gives the same statement for data defined smoothly only locally.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff ENNReal BoundedContinuousFunction
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem global_smooth_bounded_poisson_C1_subseq {R M N : ℝ}
    (hR : 0<R) (hM : 0≤M) (hN : 0≤N) (c : Plane) (q : ℕ→Plane→ℝ)
    (hq : ∀ n,ContDiff ℝ ∞ (q n))
    (hsup : ∀ n x,x∈closedBall c (3*R)→|q n x|≤M)
    (hsrc : ∀ n,diskFourthNorm (Laplacian.laplacian (q n)) c (3*R)≤N) :
    ∃ ψ:ℕ→ℕ,StrictMono ψ∧∃ h:Plane→ℝ,
      ContDiffOn ℝ 1 h (ball c R)∧
      TendstoUniformlyOn (fun n=>q (ψ n)) h atTop (closedBall c R)∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) (fderiv ℝ h) atTop (closedBall c (R/2)) := by
  classical
  let K := closedBall c R
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall c R)
  let : FiniteDimensional ℝ DiskJet1 := ContinuousLinearMap.finiteDimensional
  let : ProperSpace DiskJet1 := FiniteDimensional.proper_real DiskJet1
  let Y := ℝ×DiskJet1
  have hfd (n : ℕ) : ContDiff ℝ ∞ (fderiv ℝ (q n)) := (hq n).fderiv_right (by simp)
  let F₀ (n : ℕ) : C(K,Y) := ⟨fun x=>(q n x,fderiv ℝ (q n) x),
    ((hq n).continuous.prodMk (hfd n).continuous).continuousOn.domRestrict⟩
  let F (n : ℕ) : K→ᵇY := BoundedContinuousFunction.mkOfCompact (F₀ n)
  let E : Set (K→ᵇY) := range F
  obtain ⟨D,hD,hb⟩ := bounded_poisson_fderiv_inner hR hM hN
  have hrange : ∀ f : K→ᵇY,∀ x:K,f∈E→f x∈closedBall 0 (max M D) := by
    intro f x hf
    obtain ⟨n,rfl⟩ := hf
    change dist (q n x,fderiv ℝ (q n) x) (0:Y)≤max M D
    rw [dist_zero_right]
    change max ‖q n x‖ ‖fderiv ℝ (q n) x‖≤max M D
    rw [Real.norm_eq_abs,max_le_iff]
    exact ⟨(hsup n x (closedBall_subset_closedBall (by linarith : R≤3*R) x.property)).trans (le_max_left _ _),
      (hb c (q n) (hq n) (hsup n) (hsrc n) x
        (closedBall_subset_closedBall (by linarith : R≤2*R) x.property)).trans (le_max_right _ _)⟩
  have hequi : Equicontinuous ((↑):E→K→Y) := by
    apply UniformEquicontinuous.equicontinuous
    apply (Filter.HasBasis.uniformEquicontinuous_iff
      (Metric.uniformity_basis_dist (α:=K)) (Metric.uniformity_basis_dist (α:=Y))).2
    intro ε he
    obtain ⟨δ,hδ,hmod⟩ := bounded_poisson_firstjet_uniform_modulus hR hM hN ε he
    refine ⟨δ,hδ,?_⟩
    intro x z hd a
    obtain ⟨n,hn⟩ := a.property
    change dist (a.val x) (a.val z)<ε
    rw [←hn]
    change dist (q n x,fderiv ℝ (q n) x) (q n z,fderiv ℝ (q n) z)<ε
    rw [Prod.dist_eq,max_lt_iff]
    exact hmod c (q n) (hq n) (hsup n) (hsrc n) x z x.property z.property hd
  have hc := BoundedContinuousFunction.arzela_ascoli (closedBall (0:Y) (max M D))
    (isCompact_closedBall _ _) E hrange hequi
  obtain ⟨L,_,ψ,hψ,hlim⟩ := hc.tendsto_subseq (x:=F) (fun n=>subset_closure (mem_range_self n))
  let H (x : Plane) : Y := if hx:x∈K then L ⟨x,hx⟩ else 0
  have hH : ContinuousOn H K := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (K.domRestrict H)
    have he : K.domRestrict H = (L:K→Y) := by
      funext x; exact dite_eq_left x.property
    rw [he]; exact L.continuous
  have hunif : TendstoUniformlyOn (fun n x=>(q (ψ n) x,fderiv ℝ (q (ψ n)) x)) H atTop K := by
    have ht := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
    rw [Metric.tendstoUniformly_iff] at ht
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [ht ε he] with n hn x hx
    have heq : H x=L ⟨x,hx⟩ := dite_eq_left hx
    rw [heq]
    exact hn ⟨x,hx⟩
  let h (x : Plane) := (H x).1
  let d (x : Plane) := (H x).2
  have hv : TendstoUniformlyOn (fun n=>q (ψ n)) h atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε he] with n hn x hx
    have Hn := hn x hx
    rw [Prod.dist_eq,max_lt_iff] at Hn
    exact Hn.1
  have hd : TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) d atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε he] with n hn x hx
    have Hn := hn x hx
    rw [Prod.dist_eq,max_lt_iff] at Hn
    exact Hn.2
  have hder (x : Plane) (hx : x∈ball c R) : HasFDerivAt h (d x) x :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hd.mono ball_subset_closedBall)
      (fun n y _=>(hq (ψ n)).differentiable (by simp) y |>.hasFDerivAt)
      (fun y hy=>hv.tendsto_at (ball_subset_closedBall hy)) hx
  have hcd : ContDiffOn ℝ 1 h (ball c R) := by
    rw [show (1:ℕ∞ω)=0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx=>(hder x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (contDiffOn_zero.mpr (hH.snd.mono ball_subset_closedBall)).congr
      (fun x hx=>(hder x hx).fderiv)
  refine ⟨ψ,hψ,h,hcd,hv,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hd ε he] with n hn x hx
  rw [(hder x (closedBall_subset_ball (by linarith) hx)).fderiv]
  exact hn x (closedBall_subset_closedBall (by linarith) hx)

/-- Local C¹ subsequence compactness for actual smooth signed Poisson
fields with bounded local fourth-power source norms. The limit need not
be harmonic: no convergence or sign of the source is required. -/
theorem local_bounded_poisson_C1_precompact {R M N : ℝ}
    (hR : 0<R) (hM : 0≤M) (hN : 0≤N) (c : Plane) (q : ℕ→Plane→ℝ)
    (hq : ∀ n,ContDiffOn ℝ ∞ (q n) (ball c (4*R)))
    (hsup : ∀ n x,x∈closedBall c (3*R)→|q n x|≤M)
    (hsrc : ∀ n,MemLp (Laplacian.laplacian (q n)) 4 (volume.restrict (ball c (3*R)))∧
      lpNorm (Laplacian.laplacian (q n)) 4 (volume.restrict (ball c (3*R)))≤N) :
    ∃ ψ:ℕ→ℕ,StrictMono ψ∧∃ h:Plane→ℝ,
      ContDiffOn ℝ 1 h (ball c R)∧
      TendstoUniformlyOn (fun n=>q (ψ n)) h atTop (closedBall c (R/2))∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) (fderiv ℝ h) atTop (closedBall c (R/2)) := by
  choose v hv heq hlap using fun n=>exists_smooth_disk_extension
    (by positivity : 0<3*R) (by linarith : 3*R<4*R) (hq n)
  have hvs (n : ℕ) (x : Plane) (hx : x∈closedBall c (3*R)) : |v n x|≤M := by
    rw [heq n hx]; exact hsup n x hx
  have he (n : ℕ) : diskFourthNorm (Laplacian.laplacian (v n)) c (3*R)=
      lpNorm (Laplacian.laplacian (q n)) 4 (volume.restrict (ball c (3*R))) := by
    rw [←diskFourthNorm_eq_lpNorm (hsrc n).1.aestronglyMeasurable]
    unfold diskFourthNorm
    congr 1
    exact setIntegral_congr_fun measurableSet_ball (fun x hx=>by rw [hlap n hx])
  obtain ⟨ψ,hψ,h,hcd,hval,hder⟩ := global_smooth_bounded_poisson_C1_subseq
    hR hM hN c v hv hvs (fun n=>(he n).trans_le (hsrc n).2)
  have es (n : ℕ) (x : Plane) (hx : x∈closedBall c (R/2)) :
      v (ψ n)=ᶠ[𝓝 x] q (ψ n) := by
    have hx' : x∈ball c (3*R) := closedBall_subset_ball (by linarith) hx
    filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
    exact heq (ψ n) (ball_subset_closedBall hy)
  refine ⟨ψ,hψ,h,hcd,?_,?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hp
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hval ε hp] with n hn x hx
    rw [←(es n x hx).eq_of_nhds]
    exact hn x (closedBall_subset_closedBall (by linarith) hx)
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hp
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hder ε hp] with n hn x hx
    rw [←(es n x hx).fderiv_eq]
    exact hn x hx

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
