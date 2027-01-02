/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeAllOrdersUniform
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeNormalComparison
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedDensityHolder

/-! # Uniform positive density comparison and first jet at the actual edge -/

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

/-- Uniform true density divided by inward distance, and native signed
first derivative bounds, on a common edge-centered disk. -/
theorem nativeCornerMatchedEdge_density_uniform {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north upper:Bool):
    ∃tmin≥2,∃a>0,a≤(Real.pi/64)/64∧∃m₀>0,∃C≥0,∃H:NNReal,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 → 
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) → 
      nativePolarNormalization S T r0 δ B d≤Mmax → 
      let m:=nativeCornerRetainedReference S T left north r0 t
      let u:=cornerNormalMatchedDensity S T left north upper r0 m
      let c:=microscopicEuclidean (0,t)
      (∀z∈closedBall c (a/2), |u z|≤C∧‖fderiv ℝ u z‖≤C)∧
      (∀x v:ℝ,0<x → microscopicEuclidean (x,v)∈closedBall c (a/2) → 
        m₀*x≤u (microscopicEuclidean (x,v))∧u (microscopicEuclidean (x,v))≤C*x)∧
      HolderOnWith H (1/3:NNReal) (fderiv ℝ u) (closedBall c (a/3)):=by
  let R:=Real.pi/64
  have hR:0<R:=by dsimp [R];positivity
  obtain ⟨t0,ht0,r,hrr,N,hN,H0⟩:=nativeCornerMatchedEdge_all_orders_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax
    (k:=8) (by norm_num) left north upper
  let ρ:=min r (R/8)
  have hρ:0<ρ:=lt_min hrr.1 (by positivity)
  have hρr:ρ≤r:=min_le_left _ _
  have hρR:ρ≤R/8:=min_le_right _ _
  obtain ⟨t1,ht1,a,ha,ha8,m₀,hm₀,D,hD,H1⟩:=nativeCornerMatchedEdge_normal_comparison_of_lp
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hρ hρR hN (pExp:=4) (by norm_num)
  have haR:a≤R/64:=by linarith
  obtain ⟨G,hG,HG⟩:=nativeCornerMatched_normal_density_gradient_bound (h:=4*a) (by positivity) hD hN
  obtain ⟨H,HH⟩:=nativeCornerMatched_normal_density_holder_bound (h:=4*a) (by positivity) hD hN
  let tmin:=max t0 t1
  refine ⟨tmin,ht0.trans (le_max_left _ _),a,ha,haR,m₀,hm₀,max D G,hD.trans (le_max_left _ _),H,?_⟩
  intro S T t ht hS hrx hb hM m u c
  let Q:=cornerMatchedEdgePull upper t (logCornerQ S left north r0)
  let V:=cornerNormalPotential S left north upper r0
  have H:=H0 S T t ((le_max_left _ _).trans ht) hS hrx hb hM
  have hQmom:IntegrableOn (fun z=>|Q z|^(4:ℝ)) (ball 0 r)∧(∫z in ball 0 r,|Q z|^(4:ℝ))≤N:=by
    simpa only [show (8:ℝ)/2=4 by norm_num] using H.2.2
  have hQb:(∫z in ball 0 ρ,|Q z|^(4:ℝ))≤N:=
    (setIntegral_mono_set hQmom.1 (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall (ball_subset_ball hρr))).trans hQmom.2
  have hzero:microscopicEuclidean (0,0)=(0:E₂):=by ext i;fin_cases i<;>rfl
  have Hcomp:=H1 S T left north upper t ((le_max_right _ _).trans ht) hS hrx hb hM
    0 (by rw [abs_zero];positivity) (by simpa only [hzero] using hQb)
  have hval:∀z∈closedBall c a, |u z|≤D:=by
    intro z hz
    change |cornerNormalDensity S T left north upper r0 z/Real.exp m|≤D
    exact Hcomp.1 z (by simpa only [add_zero] using hz)
  have hVm:(∫z in ball c a,|V z|^(4:ℝ))≤N:=by
    have E:=cornerEndpoint_normalPotential_moment S left north upper r0 t 0 a 4
    rw [add_zero,hzero] at E
    change (∫z in ball (microscopicEuclidean (0,t)) a,|V z|^(4:ℝ))≤N
    rw [E]
    exact (setIntegral_mono_set hQmom.1 (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall (ball_subset_ball (by linarith)))).trans hQmom.2
  have hVi:IntegrableOn (fun z=>|V z|^(4:ℝ)) (ball c a):=
    continuous_integrableOn_ball ((cornerNormalPotential_smooth S left north upper hr).continuous.abs.rpow_const
      (fun _=>Or.inr (by norm_num))) _ _
  have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have ht2:2≤t:=ht0.trans ((le_max_left _ _).trans ht)
  have hgt:4*a<t:=by linarith [Real.pi_lt_four,show R=Real.pi/64 from rfl]
  have hgπ:4*a≤Real.pi/4:=by dsimp [R] at haR;linarith [Real.pi_pos]
  have Hgrad:=HG S T left north upper r0 m t hr hx hy hgt hgπ
  have Gbound:=Hgrad (by simpa only [show 4*a/4=a by ring] using hval)
    (by simpa only [show 4*a/4=a by ring] using hVi)
    (by simpa only [show 4*a/4=a by ring] using hVm)
  have Gfinal:∀z∈closedBall c (a/2),‖fderiv ℝ u z‖≤G:=by
    simpa only [show 4*a/8=a/2 by ring] using Gbound.2.2.2
  have hComp' : ∀x v:ℝ,0<x → microscopicEuclidean (x,v)∈closedBall c a → 
      m₀*x≤u (microscopicEuclidean (x,v))∧u (microscopicEuclidean (x,v))≤D*x:=by
    intro x v hx hz
    change m₀*x≤cornerNormalDensity S T left north upper r0 (microscopicEuclidean (x,v))/Real.exp m ∧
      cornerNormalDensity S T left north upper r0 (microscopicEuclidean (x,v))/Real.exp m≤D*x
    exact Hcomp.2.1 x v hx (by simpa only [add_zero] using hz)
  refine ⟨?_,?_,?_⟩
  · intro z hz
    exact ⟨(hval z (closedBall_subset_closedBall (by linarith) hz)).trans (le_max_left _ _),
      (Gfinal z hz).trans (le_max_right _ _)⟩
  · intro x v hx hz
    obtain ⟨hlo,hup⟩:=hComp' x v hx (closedBall_subset_closedBall (by linarith) hz)
    exact ⟨hlo,hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le)⟩
  · have J:=HH S T left north upper r0 m t hr hx hy hgt hgπ
      (by simpa only [show 4*a/4=a by ring] using hval)
      (by simpa only [show 4*a/4=a by ring] using hVi)
      (by simpa only [show 4*a/4=a by ring] using hVm)
    simpa only [show 4*a/12=a/3 by ring] using J

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
