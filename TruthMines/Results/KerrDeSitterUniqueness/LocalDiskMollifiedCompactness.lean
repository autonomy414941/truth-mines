/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskMollifiedDerivatives
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Compactness of the local radial means and their actual two-jets

For a sequence bounded in L¹ on the double disk, translation continuity of
the compact smooth kernel and its first two derivatives gives one common
modulus of continuity for the means and their actual Fréchet two-jets.
Arzelà–Ascoli and the derivative-of-uniform-limit theorem identify the
limiting two-jet without an assumed PDE compactness theorem.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff BoundedContinuousFunction
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem diskConvolution_diff_bound {g : Plane → F} {f : Plane → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    {R ε : ℝ} (hs : tsupport g ⊆ closedBall (0:Plane) R)
    {c x z : Plane} (hx : x∈ball c R) (hz : z∈ball c R)
    (hb : ∀ y∈ball c (2*R), ‖g (x-y)-g (z-y)‖≤ε) :
    dist (diskConvolution f g x) (diskConvolution f g z) ≤
      ε*(∫ y in ball c (2*R),|f y|) := by
  have hc : HasCompactSupport g := (isCompact_closedBall (0:Plane) R).of_isClosed_subset
    isClosed_closure hs
  have hi := diskConvolution_integrable hf hg hc x
  have hj := diskConvolution_integrable hf hg hc z
  have hzero (a : Plane) (ha : a∈ball c R) (y : Plane) (hy : y∉ball c (2*R)) :
      g (a-y)=0 := by
    by_contra hn
    have hxy := mem_closedBall_zero_iff.mp (hs (subset_tsupport g hn))
    have ha' := mem_ball.mp ha
    apply hy
    rw [mem_ball]
    calc
      dist y c ≤ dist y a+dist a c := dist_triangle _ _ _
      _ < 2*R := by rw [dist_comm y a,dist_eq_norm];linarith
  have he : diskConvolution f g x-diskConvolution f g z =
      ∫ y in ball c (2*R), f y • (g (x-y)-g (z-y)) := by
    unfold diskConvolution
    rw [← integral_sub hi hj,← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y∈ball c (2*R)
    · rw [indicator_of_mem hy,smul_sub]
    · rw [indicator_of_notMem hy,hzero x hx y hy,hzero z hz y hy]
      simp
  rw [dist_eq_norm,he]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  have hij : Integrable (fun y => f y • (g (x-y)-g (z-y))) := by
    simp only [smul_sub]
    exact hi.sub hj
  apply setIntegral_mono_on hij.norm.integrableOn
    ((hf.abs.continuousOn.integrableOn_compact (isCompact_closedBall c (2*R))).mono_set
      ball_subset_closedBall |>.const_mul ε) measurableSet_ball
  intro y hy
  rw [norm_smul,Real.norm_eq_abs,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hb y hy) (abs_nonneg _)

theorem diskConvolution_uniform_modulus {g : Plane → F} (hg : Continuous g)
    {R M : ℝ} (_hR : 0<R) (hM : 0≤M) (hs : tsupport g ⊆ closedBall (0:Plane) R) :
    ∀ ε>0, ∃ δ>0, ∀ (f : Plane → ℝ) (c x z : Plane), Continuous f →
      (∫ y in ball c (2*R), |f y|)≤M →
      x∈ball c R → z∈ball c R → dist x z<δ →
      dist (diskConvolution f g x) (diskConvolution f g z)<ε := by
  intro ε hε
  have hsmall : 0<ε/(M+1) := by positivity
  have hu := (isCompact_closedBall (0:Plane) (3*R)).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp hu _ hsmall
  refine ⟨δ,hδ,?_⟩
  intro f c x z hf hmass hx hz hd
  have haux (a : Plane) (ha : a∈ball c R) (y : Plane) (hy : y∈ball c (2*R)) :
      a-y∈closedBall (0:Plane) (3*R) := by
    rw [mem_closedBall_zero_iff,show a-y=(a-c)-(y-c) by abel]
    have h₁ := mem_ball.mp ha
    have h₂ := mem_ball.mp hy
    rw [dist_eq_norm] at h₁ h₂
    exact (norm_sub_le _ _).trans (by linarith)
  have hb (y : Plane) (hy : y∈ball c (2*R)) : ‖g (x-y)-g (z-y)‖≤ε/(M+1) := by
    have hdist : dist (x-y) (z-y)=dist x z := by
      simp [dist_eq_norm,sub_sub_sub_cancel_right]
    have hh := hmod (x-y) (haux x hx y hy) (z-y) (haux z hz y hy) (by rw [hdist]; exact hd)
    exact le_of_lt (by simpa [dist_eq_norm] using hh)
  refine (diskConvolution_diff_bound hf hg hs hx hz hb).trans_lt ?_
  calc
    ε/(M+1)*(∫ y in ball c (2*R),|f y|) ≤ ε/(M+1)*M :=
      mul_le_mul_of_nonneg_left hmass hsmall.le
    _ < ε := by
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ (by positivity : 0<M+1)).2 (by nlinarith)

abbrev DiskJet1 := Plane →L[ℝ] ℝ
abbrev DiskJet2 := Plane →L[ℝ] DiskJet1
abbrev DiskTwoJet := ℝ × DiskJet1 × DiskJet2

def diskTwoJet (u : Plane → ℝ) (x : Plane) : DiskTwoJet :=
  (u x, fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x)

theorem diskTwoJet_continuousOn {u : Plane → ℝ} {s : Set Plane}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) : ContinuousOn (diskTwoJet u) s := by
  have hu₁ := (contDiffOn_infty_iff_fderiv_of_isOpen hs).mp hu |>.2
  have hu₂ := (contDiffOn_infty_iff_fderiv_of_isOpen hs).mp hu₁ |>.2
  exact hu.continuousOn.prodMk (hu₁.continuousOn.prodMk hu₂.continuousOn)

theorem radialSmoothMean_jet_uniform_modulus {R M : ℝ} (hR : 0<R) (hM : 0≤M) :
    ∀ ε>0, ∃ δ>0, ∀ (q : Plane → ℝ) (c x z : Plane),
      ContDiffOn ℝ ∞ q (ball c (3*R)) →
      (∫ y in ball c (2*R),|q y|)≤M →
      x∈ball c R → z∈ball c R → dist x z<δ →
      dist (diskTwoJet (radialSmoothMean R q) x) (diskTwoJet (radialSmoothMean R q) z)<ε := by
  let g := radialMeanKernel R
  have hg : ContDiff ℝ ∞ g := radialMeanKernel_smooth R
  have hg₁ : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hg₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)) := hg₁.fderiv_right (by simp)
  have hs := radialMeanKernel_tsupport hR
  have hs₁ := (tsupport_fderiv_subset ℝ (f:=g)).trans hs
  have hs₂ := (tsupport_fderiv_subset ℝ (f:=fderiv ℝ g)).trans hs₁
  intro ε hε
  obtain ⟨δ₀,hδ₀,h₀⟩ := diskConvolution_uniform_modulus hg.continuous hR hM hs ε hε
  obtain ⟨δ₁,hδ₁,h₁⟩ := diskConvolution_uniform_modulus hg₁.continuous hR hM hs₁ ε hε
  obtain ⟨δ₂,hδ₂,h₂⟩ := diskConvolution_uniform_modulus hg₂.continuous hR hM hs₂ ε hε
  refine ⟨min δ₀ (min δ₁ δ₂),by positivity,?_⟩
  intro q c x z hq hmass hx hz hd
  obtain ⟨v,hv,hev,_⟩ := exists_smooth_disk_extension (by positivity : 0<2*R)
    (by linarith : 2*R<3*R) hq
  have hm := radialSmoothMean_eqOn hR hev.symm
  have hc := radialMeanKernel_compact hR
  have hrepr (y : Plane) (hy : y∈ball c R) :
      diskTwoJet (radialSmoothMean R q) y =
        (diskConvolution v g y, diskConvolution v (fderiv ℝ g) y,
          diskConvolution v (fderiv ℝ (fderiv ℝ g)) y) := by
    have he : radialSmoothMean R q =ᶠ[𝓝 y] radialSmoothMean R v := by
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw
      exact hm hw
    unfold diskTwoJet
    rw [hm hy,(he.fderiv (𝕜:=ℝ)).eq_of_nhds,((he.fderiv (𝕜:=ℝ)).fderiv (𝕜:=ℝ)).eq_of_nhds,
      radialSmoothMean_eq_convolution,diskConvolution_fderiv hv.continuous hg hc,
      diskConvolution_fderiv hv.continuous hg₁ (hc.fderiv ℝ)]
  have hvm : (∫ y in ball c (2*R),|v y|)≤M := by
    convert hmass using 1
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    change |v y|=|q y|
    rw [hev (ball_subset_closedBall hy)]
  rw [hrepr x hx,hrepr z hz,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
  exact ⟨h₀ v c x z hv.continuous hvm hx hz (lt_of_lt_of_le hd (min_le_left _ _)),
    h₁ v c x z hv.continuous hvm hx hz (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))),
    h₂ v c x z hv.continuous hvm hx hz (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _)))⟩

/-- A genuine two-jet subsequence limit on a strictly smaller closed disk. -/
theorem radialSmoothMean_local_jet_subseq {R M : ℝ} (hR : 0<R) (hM : 0≤M)
    (c : Plane) (q : ℕ → Plane → ℝ)
    (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball c (3*R)))
    (hmass : ∀ n, (∫ y in ball c (2*R), |q n y|)≤M) :
    ∃ ψ : ℕ→ℕ, StrictMono ψ ∧
      ∃ H : Plane→DiskTwoJet, ContinuousOn H (closedBall c (R/2)) ∧
        TendstoUniformlyOn (fun n => diskTwoJet (radialSmoothMean R (q (ψ n))))
          H atTop (closedBall c (R/2)) := by
  classical
  let K := closedBall c (R/2)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall c (R/2))
  have hK : K⊆ball c R := closedBall_subset_ball (by linarith)
  obtain ⟨C,hC,hb⟩ := radialSmoothMean_local_derivative_bounds hR
  let : FiniteDimensional ℝ DiskJet1 := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ DiskJet2 := ContinuousLinearMap.finiteDimensional
  let : ProperSpace DiskJet1 := FiniteDimensional.proper_real DiskJet1
  let : ProperSpace DiskJet2 := FiniteDimensional.proper_real DiskJet2
  let F₀ (n : ℕ) : C(K,DiskTwoJet) :=
    ⟨fun x => diskTwoJet (radialSmoothMean R (q n)) x,
      ((diskTwoJet_continuousOn isOpen_ball (hb _ _ (hq n)).1).mono hK).domRestrict⟩
  let F (n : ℕ) : K→ᵇDiskTwoJet := BoundedContinuousFunction.mkOfCompact (F₀ n)
  let A : Set (K→ᵇDiskTwoJet) := range F
  have hrange : ∀ f : K→ᵇDiskTwoJet, ∀ x : K, f∈A→f x∈closedBall 0 (C*M) := by
    intro f x hf
    obtain ⟨n,rfl⟩ := hf
    have hh := (hb _ _ (hq n)).2 x (hK x.property)
    change dist (diskTwoJet (radialSmoothMean R (q n)) x) 0 ≤ C*M
    simp only [diskTwoJet,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,dist_zero_right,max_le_iff]
    exact ⟨hh.1.trans (mul_le_mul_of_nonneg_left (hmass n) hC),
      hh.2.1.trans (mul_le_mul_of_nonneg_left (hmass n) hC),
      by
        have he (a : DiskJet2) : dist a 0 = ‖a‖ := dist_zero_right a
        rw [he]
        exact hh.2.2.trans (mul_le_mul_of_nonneg_left (hmass n) hC)⟩
  have hequi : Equicontinuous ((↑) : A→K→DiskTwoJet) := by
    apply UniformEquicontinuous.equicontinuous
    apply (Filter.HasBasis.uniformEquicontinuous_iff
      (Metric.uniformity_basis_dist (α:=K)) (Metric.uniformity_basis_dist (α:=DiskTwoJet))).2
    intro ε hε
    obtain ⟨δ,hδ,hmod⟩ := radialSmoothMean_jet_uniform_modulus hR hM ε hε
    refine ⟨δ,hδ,?_⟩
    intro x z hd a
    obtain ⟨n,hn⟩ := a.property
    change dist (a.val x) (a.val z)<ε
    rw [← hn]
    exact hmod (q n) c x z (hq n) (hmass n) (hK x.property) (hK z.property) hd
  have hcompact := BoundedContinuousFunction.arzela_ascoli (closedBall (0:DiskTwoJet) (C*M))
    (isCompact_closedBall _ _) A hrange hequi
  obtain ⟨L,_,ψ,hψ,hlim⟩ := hcompact.tendsto_subseq (x:=F)
    (fun n => subset_closure (mem_range_self n))
  let H (x : Plane) : DiskTwoJet := if hx : x∈K then L ⟨x,hx⟩ else 0
  refine ⟨ψ,hψ,H,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (K.domRestrict H)
    have he : K.domRestrict H = (L : K→DiskTwoJet) := by
      funext x
      exact dite_eq_left x.property
    rw [he]
    exact L.continuous
  · have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
    rw [Metric.tendstoUniformly_iff] at hu
    apply (Metric.tendstoUniformlyOn_iff (α:=DiskTwoJet)).2
    intro ε hε
    filter_upwards [hu ε hε] with n hn x hx
    have hx' : x∈K := hx
    have hxx : H x = L ⟨x,hx'⟩ := dite_eq_left hx'
    rw [hxx]
    exact hn ⟨x,hx'⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
