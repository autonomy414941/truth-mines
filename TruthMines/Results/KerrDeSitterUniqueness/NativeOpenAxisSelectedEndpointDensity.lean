/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalComparison
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisSmallSourceExponential
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonGradient
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisSmallSourceExponential

/-! # Actual matched density at the two selected ordinary-axis endpoints

The true reflected density solves the signed physical equation.
A local value bound and a fourth potential moment give its first-jet
bound. The established small-source endpoint selection and actual
exponential estimate supply these inputs for a pair of opposite
endpoints. This supplies only the endpoint disks, not an annular
density or current bound.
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
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The genuine signed ordinary-axis normal density admits a uniform
conditional first-derivative bound from the actual fourth moment and
value bound. Its full reflected-plane PDE is already established. -/
theorem nativeOpenAxisMatched_normal_density_gradient_bound {a D N : ℝ}
    (ha : 0<a) (hD : 0≤D) (hN : 0≤N) :
    ∃C≥0,∀ (S : Space) (T : GlobalTwist S) (north : Bool) (c m s : ℝ),
      let z₀:=microscopicEuclidean (0,s)
      let u:=nativeOpenAxisNormalMatchedDensity S north c m
      let Q:=nativeOpenAxisNormalPotential S north c
      (∀z∈closedBall z₀ a,|u z|≤D) → IntegrableOn (fun z=>|Q z|^(4:ℝ)) (ball z₀ a) → (∫z in ball z₀ a,|Q z|^(4:ℝ))≤N →
      IntegrableOn (fun z=>|Δ u z|^(4:ℝ)) (ball z₀ a) ∧
      (∫z in ball z₀ a,|Δ u z|^(4:ℝ))≤D^(4:ℝ)*N ∧
      IntegrableOn (fun z=>‖fderiv ℝ u z‖) (closedBall z₀ (a/2)) ∧
      ∀z∈closedBall z₀ (a/2),‖fderiv ℝ u z‖≤C := by
  let r:=a/4
  have hr:0<r:=by dsimp [r];positivity
  let B:=(D^(4:ℝ)*N)^(1/4:ℝ)
  have hB:0≤B:=Real.rpow_nonneg (by positivity) _
  let C:=2*((surfaceMass*D/r+2*Real.sqrt r*(surfaceMass/2)^(3/4:ℝ)*B)/(surfaceMass/2))
  refine ⟨C,by have H:=surfaceMass_pos;positivity,?_⟩
  intro S T north c m s z₀ u Q hval hQ hQmoment
  have us:ContDiff ℝ ∞ u:=nativeOpenAxisNormalMatchedDensity_smooth S north c m
  have hL:Continuous (Δ u):=laplacian_continuous us
  have hi:IntegrableOn (fun z=>|Δ u z|^(4:ℝ)) (ball z₀ a):=
    continuous_integrableOn_ball (hL.abs.rpow_const (fun _=>Or.inr (by norm_num))) _ _
  have hE(z:E₂):Δ u z=-(Q z*u z):=nativeOpenAxisNormalMatchedDensity_equation S T north c m z
  have hP:(∫z in ball z₀ a,|Δ u z|^(4:ℝ))≤D^(4:ℝ)*N:=by
    calc
      _≤∫z in ball z₀ a,D^(4:ℝ)*|Q z|^(4:ℝ):=by
        apply setIntegral_mono_on hi (hQ.const_mul _) measurableSet_ball
        intro z hz
        rw [hE z,abs_neg,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hval z (ball_subset_closedBall hz)) (by norm_num))
          (Real.rpow_nonneg (abs_nonneg _) _)
      _≤_:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hQmoment (Real.rpow_nonneg hD _)
  have hnorm:diskFourthNorm (Δ u) z₀ a≤B:=
    Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball
      (fun z hz=>Real.rpow_nonneg (abs_nonneg _) _)) hP (by norm_num)
  have hgi:IntegrableOn (fun z=>‖fderiv ℝ u z‖) (closedBall z₀ (a/2)):=
    ((us.continuous_fderiv (by simp)).norm).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ (a/2))
  refine ⟨hi,hP,hgi,?_⟩
  intro z hz
  have hzc:dist z z₀≤a/2:=mem_closedBall.mp hz
  have hsub:closedBall z r⊆closedBall z₀ a:=by
    intro y hy
    have hyz:=mem_closedBall.mp hy
    have H:=dist_triangle y z z₀
    exact mem_closedBall.mpr (by dsimp [r] at hyz;linarith)
  have hsub':ball z r⊆ball z₀ a:=by
    intro y hy
    have hyz:=mem_ball.mp hy
    have H:=dist_triangle y z z₀
    exact mem_ball.mpr (by dsimp [r] at hyz;linarith)
  have hgrad:=signed_poisson_fderiv_bound hr (by linarith:r<2*r) us.contDiffOn
    (fun y hy=>hval y (hsub hy))
  have hf:=(diskFourthNorm_mono_of_continuous hL hsub').trans hnorm
  have hA:0≤2*Real.sqrt r*(surfaceMass/2)^(3/4:ℝ):=by have H:=surfaceMass_pos;positivity
  have hS:0≤surfaceMass/2:=by have H:=surfaceMass_pos;positivity
  exact hgrad.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hf hA) _) hS) (by norm_num))

/-- At both genuinely selected small-source endpoints the normalized
density and its first derivative have a bound uniform in the solution.
All fields and the reference logarithmic mean are the actual ones. -/
theorem nativeOpenAxis_matched_selected_endpoint_density {Λ J A r0 δ B Mmax : ℝ}
    (hΛ : 0<Λ) (hJ : J≠0) (hr : 0<r0) (hry : r0≤Real.pi/2)
    (hrδ : r0≤δ) (hδ : 0<δ) (hδπ : δ<Real.pi) (hB : 0≤B) (hMmax : 0≤Mmax) :
    ∃a>0,a≤(r0/2048)/64∧∃C≥0,
      ∀ (S : Space) (T : GlobalTwist S) (north : Bool) (c : ℝ),
      S.Λ=Λ → T.J=J → S.horizonAreaLeft≤A → S.horizonAreaRight≤A →
      r0≤S.μ*Real.pi/2 → r0/4≤c → c≤S.μ*Real.pi-r0/4 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B (r0/4)≤Mmax →
      let R:=r0/2048
      ∃s∈Icc (5*R/4) (7*R/4), ∀e:ℝ,e=s∨e= -s →
      let D:=nativeOpenAxisReferenceDisk (r0/4)
      let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
      let m:=(∫z in D,f z)/volume.real D
      let u:=nativeOpenAxisNormalMatchedDensity S north c m
      ∀z∈closedBall (microscopicEuclidean (0,e)) (a/2),|u z|≤C∧‖fderiv ℝ u z‖≤C := by
  let R:=r0/2048
  have hR:0<R:=by dsimp [R];positivity
  let ε:=surfaceMass/(2*8)
  have hε:0<ε:=div_pos surfaceMass_pos (by norm_num)
  obtain ⟨h,hh,hhR,H0⟩:=nativeOpenAxis_matched_select_endpoint_small_mass (A:=A)
    hΛ hJ hr hry hrδ hδ hδπ hB hMmax hε
  change h≤R/32 at hhR
  obtain ⟨N,hN,H1⟩:=nativeOpenAxis_matched_small_source_exponential (A:=A)
    hΛ hJ hr hry hrδ hδ hδπ hB hMmax hh hhR (k:=8) (by norm_num)
  obtain ⟨a,ha,ha8,L,hL,D,hD,H2⟩:=nativeOpenAxis_matched_normal_comparison_of_lp
    hΛ hJ hr hry hh hhR hN (pExp:=4) (by norm_num)
  have haR:a≤R/64:=by linarith
  obtain ⟨G,hG,HG⟩:=nativeOpenAxisMatched_normal_density_gradient_bound ha hD hN
  obtain ⟨_,_,Hsrc⟩:=nativeOpenAxis_matched_source_mass_bound (A:=A)
    hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  refine ⟨a,ha,haR,max D G,hD.trans (le_max_left _ _),?_⟩
  intro S T north c hS hT hAL hAR hrx hc hc' hb hM
  dsimp only
  obtain ⟨s,hs,Hp,Hm⟩:=H0 S T north c hS hT hAL hAR hrx hc hc' hb hM
  refine ⟨s,hs,?_⟩
  intro e he
  let Dref:=nativeOpenAxisReferenceDisk (r0/4)
  let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
  let m:=(∫z in Dref,f z)/volume.real Dref
  let u:=nativeOpenAxisNormalMatchedDensity S north c m
  let q:=fun z=>nativeOpenAxisReflectedW S T north c B z-m
  let Q:=fun z=>2*S.Λ*Real.exp (2*nativeOpenAxisReflectedSigma S north c z)
  let V:=nativeOpenAxisNormalPotential S north c
  let x:=microscopicEuclidean (e,0)
  let y:=microscopicEuclidean (0,e)
  have hsabs:|s|≤2*R:=by
    change s∈Icc (5*R/4) (7*R/4) at hs
    rw [abs_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  have heR:|e|≤2*R:=by
    rcases he with rfl|rfl
    · exact hsabs
    · simpa only [abs_neg] using hsabs
  have h4:IntegrableOn (fun z=>-Δ q z) (ball x (4*h))∧
      (∫z in ball x (4*h),-Δ q z)≤ε:=by
    rcases he with rfl|rfl
    · exact Hp
    · exact Hm
  have hsigned:∀z∈ball (0:E₂) (3*R),0≤-Δ q z:=
    (Hsrc S T north c hS hT hAL hAR hrx hc hc' hb hM).2.1
  have hsub:ball x (4*h)⊆ball (0:E₂) (3*R):=
    ball_subset_closedBall.trans (axis_endpoint_ball_subset hR hhR heR)
  have hnon:∀ᵐ z ∂volume.restrict (ball x (4*h)),0≤-Δ q z:=
    (ae_restrict_mem measurableSet_ball).mono (fun z hz=>hsigned z (hsub hz))
  have hmass:(∫z in ball x (2*h),-Δ q z)≤ε:=
    (setIntegral_mono_set h4.1 hnon (Eventually.of_forall (ball_subset_ball (by linarith)))).trans h4.2
  have hExp:=H1 S T north c hS hT hAL hAR hrx hc hc' hb hM e heR hmass
  have hQmom:IntegrableOn (fun z=>|Q z|^(4:ℝ)) (ball x h)∧
      (∫z in ball x h,|Q z|^(4:ℝ))≤N:=by
    simpa only [show (8:ℝ)/2=4 by norm_num] using hExp.2.2
  have hComp:=H2 S T north c hS hT hrx hc hc' e heR hQmom.2
  have hval:∀z∈closedBall y a,|u z|≤D:=fun z hz=>hComp.1 z hz
  have hVm:(∫z in ball y a,|V z|^(4:ℝ))≤N:=by
    rw [nativeOpenAxis_normalPotential_moment]
    exact (setIntegral_mono_set hQmom.1 (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall (ball_subset_ball (by linarith)))).trans hQmom.2
  have hVi:IntegrableOn (fun z=>|V z|^(4:ℝ)) (ball y a):=
    continuous_integrableOn_ball ((nativeOpenAxisNormalPotential_smooth S north c).continuous.abs.rpow_const
      (fun _=>Or.inr (by norm_num))) _ _
  have Gfinal:∀z∈closedBall y (a/2),‖fderiv ℝ u z‖≤G:=
    (HG S T north c m e hval hVi hVm).2.2.2
  change ∀z∈closedBall y (a/2),|u z|≤max D G∧‖fderiv ℝ u z‖≤max D G
  intro z hz
  exact ⟨(hval z (closedBall_subset_closedBall (by linarith) hz)).trans (le_max_left _ _),
    (Gfinal z hz).trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
