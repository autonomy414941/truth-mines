/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDistanceEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSignedRelativeMean
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDistanceEnergy
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerHalfPlaneSmallEnergy
import Mathlib.Tactic

/-! # The pointwise distance-weighted true source estimate (5.5). -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Function Filter
open scoped ContDiff ENNReal NNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem fourth_add_bound {a b:ℝ}(ha:0≤a)(hb:0≤b):
    (a+b)^4≤16*(a^4+b^4):=by
  rcases le_total a b with h|h
  · have H:=pow_le_pow_left₀ (show 0≤a+b by positivity) (show a+b≤2*b by linarith) 4
    nlinarith only [H,pow_nonneg ha 4]
  · have H:=pow_le_pow_left₀ (show 0≤a+b by positivity) (show a+b≤2*a by linarith) 4
    nlinarith only [H,pow_nonneg hb 4]

private theorem abs_le_one_add_fourth (x:ℝ):|x|≤1+|x|^4:=by
  by_cases h:|x|≤1
  · linarith [pow_nonneg (abs_nonneg x) 4]
  · have h1:1≤|x|:=le_of_not_ge h
    have h3:1≤|x|^3:=one_le_pow₀ h1
    calc
      _ = |x| * 1 := by ring
      _ ≤ |x| * |x|^3 :=mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _≤1+|x|^4:=by ring_nf;linarith

/-- The literal Q, multiplied by the square of the angular distance
to the nearer physical edge, has a uniform actual pointwise bound.
The signed mean controls w before Jensen is applied to w-p. -/
theorem nativeCorner_halfPlane_distance_potential_bound {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool):
    ∃tmin≥2,∃K≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀θ∈Ioo 0 (Real.pi/2),
      cornerAngularDistance θ^2*logCornerQ S left north r0 (t,θ)≤K:=by
  obtain ⟨t0,ht0,_,_,N,hN,H⟩:=nativeCorner_halfPlane_window_coefficients hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨t1,ht1,E,hE,G⟩:=nativeCorner_halfPlane_distance_energy_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  let N':ℝ:=16*(E^8*Real.pi+N)
  obtain ⟨C,hC,HC⟩:=disk_positive_potential_of_fourth_source (N:=N') (by positivity)
  let K:=1024*Real.exp (2*(C+2*E))*(2*(Real.pi+N))/Real.pi
  refine ⟨max t0 (t1+1),ht0.trans (le_max_left _ _),K,by positivity,?_⟩
  intro S T t ht hS hrx hb hM θ hθ
  let p:=logCornerP S T left north r0∘euclideanPlane
  let Y:=logCornerActualY S T left north r0∘euclideanPlane
  let w:=logCornerw S T left north r0∘euclideanPlane
  let U:=logCornerDifferenceDomain S left north r0
  let V:=fun z:E₂=>logCornerQ S left north r0 (euclideanPlane z)/2
  let A:=cornerPackedRect (t-1/2) (t+1/2) 0 (Real.pi/2)
  let x:=microscopicEuclidean (t,θ)
  let D:=cornerAngularDistance θ
  let r:=D/32
  have ht2:2≤t:=ht0.trans ((le_max_left _ _).trans ht)
  obtain ⟨hD,hD1,hgeom⟩:=corner_center_ball_geometry S left north hr hrx hry ht2 hθ
  have hr':0<r:=by dsimp [r];positivity
  have hr1:r≤1:=by dsimp [r];linarith
  have hrD:2*r≤D/8:=by dsimp [r];linarith
  have hdom(z:E₂)(hz:z∈ball (0:E₂) 2):blowupAffine x r z∈U:=by
    have h:=blowupAffine_mem_ball (z₀:=x) hr' hz
    have hz':blowupAffine x r z∈ball x (D/8):=ball_subset_ball (by linarith) h
    exact (hgeom _ hz').2.1
  have hgeom'(z:E₂)(hz:z∈closedBall (0:E₂) 1):
      blowupAffine x r z∈ball x (D/8):=by
    have h:=blowupAffine_mem_ball (z₀:=x) hr'
      (closedBall_subset_ball (by norm_num : (1:ℝ)<2) hz)
    exact ball_subset_ball (by linarith) h
  have hU:=logCornerDifferenceDomain_open S left north r0
  have hfields:=nativeLogCorner_halfPlane_fields_smooth S T left north hr
  have hp:ContDiffOn ℝ ∞ p U:=hfields.1
  have hw:ContDiffOn ℝ ∞ w U:=by
    have E0:w=fun z=>logCornerSigma S left north r0 (euclideanPlane z)+p z:=by
      funext z
      exact logCornerw_eq S T left north r0 _
    rw [E0]
    exact ((logCornerSigma_smooth_reflected S left north hr).comp euclideanPlane.contDiff).contDiffOn.add hp
  let p':=blowupScalar p x r 1 0
  let w':=blowupScalar w x r 1 (Real.log r)
  let V':=halfPlaneForce V x r
  have hp':ContDiffOn ℝ ∞ p' (ball 0 2):=
    fun z hz=>(blowupScalar_smoothAt (hp.contDiffAt (hU.mem_nhds (hdom z hz)))).contDiffWithinAt
  have hw':ContDiffOn ℝ ∞ w' (ball 0 2):=
    fun z hz=>(blowupScalar_smoothAt (hw.contDiffAt (hU.mem_nhds (hdom z hz)))).contDiffWithinAt
  have hEpoint(z:E₂)(hz:z∈closedBall (0:E₂) 1):
      r*Real.sqrt (hyperbolicEnergy p Y (blowupAffine x r z))≤E:=by
    let y:=blowupAffine x r z
    have hy:=hgeom y (hgeom' z hz)
    have hty:t1≤y 0:=by
      have H0:t1+1≤t:=(le_max_right _ _).trans ht
      linarith [hy.1.1.1]
    have J:=G S T (y 0) hty hS hrx hb hM (y 1) ⟨hy.2.2.1.2.1,hy.2.2.1.2.2⟩
    change cornerAngularDistance (y 1)*Real.sqrt (hyperbolicEnergy p Y (microscopicEuclidean (y 0,y 1)))≤E at J
    rw [←euclideanPlane_apply,microscopicEuclidean_leftInv] at J
    have hrL:r≤cornerAngularDistance (y 1):=(by dsimp [r];linarith : r≤D/8).trans hy.2.2.2
    exact (mul_le_mul_of_nonneg_right hrL (Real.sqrt_nonneg _)).trans J
  have hPcomponent(z:E₂)(hz:z∈closedBall (0:E₂) 1)(i:Fin 2):
      |partialDeriv i p' z|≤E:=by
    have hy:=hdom z (closedBall_subset_ball (by norm_num) hz)
    rw [blowupScalar_partial ((hp.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)),one_mul,abs_mul,abs_of_pos hr']
    let y:=blowupAffine x r z
    have hsum:(partialDeriv i p y)^2≤gradSq p y:=
      Finset.single_le_sum (f:=fun j:Fin 2=>(partialDeriv j p y)^2)
        (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
    have hLE:gradSq p y≤hyperbolicEnergy p Y y:=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _)
    have hs:|partialDeriv i p y|≤Real.sqrt (hyperbolicEnergy p Y y):=by
      apply (Real.le_sqrt (abs_nonneg _) (hyperbolicEnergy_nonneg _ _ _)).2
      rw [sq_abs];exact hsum.trans hLE
    exact (mul_le_mul_of_nonneg_left hs hr'.le).trans (hEpoint z hz)
  have hosc:∀z∈ball (0:E₂) 1,|p' z-p' 0|≤2*E:=by
    intro z hz
    have hC1:closedBall (0:E₂) 1⊆ball 0 2:=closedBall_subset_ball (by norm_num)
    have Hv:=(convex_closedBall (0:E₂) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu=>(hp'.contDiffAt (isOpen_ball.mem_nhds (hC1 hu))).differentiableAt (by simp))
      (fun u hu=>planar_fderiv_norm_le_of_components hE (hPcomponent u hu))
      (mem_closedBall_self (by norm_num)) (ball_subset_closedBall hz)
    rw [sub_zero,Real.norm_eq_abs] at Hv
    have hh:‖z‖≤1:=by simpa [dist_eq_norm] using (mem_ball.mp hz).le
    exact Hv.trans (by simpa using mul_le_mul_of_nonneg_left hh (show 0≤2*E by positivity))
  obtain ⟨_,hVI,hVN⟩:=H S T t ((le_max_left _ _).trans ht) hS hrx hb hM
  have hVA:ball x (r*1)⊆A:=by
    intro z hz
    apply (hgeom z ?_).1
    exact ball_subset_ball (by dsimp [r];linarith) hz
  have hInt:=hVI.mono_set hVA
  have hMom: (∫z in ball x (r*1),|V z|^(4:ℕ))≤N:=
    (setIntegral_mono_set hVI (Eventually.of_forall fun _=>pow_nonneg (abs_nonneg _) _) hVA.eventuallySubset).trans hVN
  obtain ⟨hVI',hVeq⟩:=halfPlaneForce_fourth_moment V x hr' hInt
  have hVbound:(∫z in ball (0:E₂) 1,|V' z|^(4:ℕ))≤N:=by
    change (∫z in ball (0:E₂) 1,|halfPlaneForce V x r z|^(4:ℕ))≤N
    rw [hVeq]
    calc
      _≤r^6*N:=mul_le_mul_of_nonneg_left hMom (by positivity)
      _≤N:=by simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hr'.le hr1 : r^6≤1) hN
  have hLap(z:E₂)(hz:z∈ball (0:E₂) 1):|Δ w' z|^(4:ℕ)≤16*(E^8+|V' z|^(4:ℕ)):=by
    let y:=blowupAffine x r z
    have hy:=hdom z (ball_subset_ball (by norm_num) hz)
    have heq:=packed_horizon_source_exact S T left north hr hy
    change -Δ w y=V y+hyperbolicEnergy p Y y at heq
    have hE0:r^2*hyperbolicEnergy p Y y≤E^2:=by
      have hh:=hEpoint z (ball_subset_closedBall hz)
      rw [←Real.sq_sqrt (hyperbolicEnergy_nonneg _ _ _),←mul_pow]
      exact pow_le_pow_left₀ (by positivity) hh 2
    have hE1:0≤r^2*hyperbolicEnergy p Y y:=mul_nonneg (sq_nonneg _) (hyperbolicEnergy_nonneg _ _ _)
    have hW:Δ w' z= -(r^2*hyperbolicEnergy p Y y+V' z):=by
      rw [blowupScalar_laplacian hU hw hy]
      change 1*r^2*Δ w y=_
      have heq':Δ w y= -(V y+hyperbolicEnergy p Y y):=by linarith
      rw [heq']
      unfold V' halfPlaneForce
      change 1*r^2*-(V y+hyperbolicEnergy p Y y)= -(r^2*hyperbolicEnergy p Y y+r^2*V y)
      ring
    rw [hW,abs_neg]
    have H0:|r^2*hyperbolicEnergy p Y y+V' z|≤E^2+|V' z|:=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg hE1];linarith)
    calc
      _≤(E^2+|V' z|)^4:=pow_le_pow_left₀ (abs_nonneg _) H0 _
      _≤16*((E^2)^4+|V' z|^4):=fourth_add_bound (sq_nonneg _) (abs_nonneg _)
      _=_:=by ring
  obtain ⟨v,hv,_,hlap⟩:=exists_smooth_disk_extension (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ)<2) hw'
  have hI:IntegrableOn (fun z=>|Δ w' z|^(4:ℕ)) (ball 0 1):=by
    have hi:IntegrableOn (fun z:E₂=>|Δ v z|^(4:ℕ)) (ball 0 1) volume:=
      (((laplacian_continuous hv).abs.pow 4).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E₂) 1)).mono_set ball_subset_closedBall
    exact IntegrableOn.congr_fun hi (fun z hz=>by rw [hlap hz]) measurableSet_ball
  have hconst:IntegrableOn (fun _:E₂=>E^8) (ball 0 1):=integrableOn_const measure_ball_lt_top.ne
  have hsum:IntegrableOn (fun z=>16*(E^8+|V' z|^(4:ℕ))) (ball 0 1):=
    (hconst.add hVI').const_mul 16
  have hMOM:=setIntegral_mono_on hI hsum measurableSet_ball hLap
  rw [integral_const_mul,integral_add hconst hVI',setIntegral_const,smul_eq_mul,
    plane_ball_real_volume _ (by norm_num : (0:ℝ)≤1)] at hMOM
  have hDelt:(∫z in ball (0:E₂) 1,|Δ w' z|^(4:ℝ))≤N':=by
    rw [show (4:ℝ)=(4:ℕ) by norm_num]
    simp only [Real.rpow_natCast]
    dsimp [N'];linarith
  let Q':=fun z:E₂=>2*Λ*Real.exp (2*(w' z-p' z))
  have hQeq:∀z:E₂,Q' z=2*V' z:=by
    intro z
    let y:=blowupAffine x r z
    have hwp:w y-p y=logCornerSigma S left north r0 (euclideanPlane y):=by
      change logCornerw S T left north r0 (euclideanPlane y)-logCornerP S T left north r0 (euclideanPlane y)=_
      rw [logCornerw_eq];ring
    change 2*Λ*Real.exp (2*((1*w y+Real.log r)-(1*p y+0)))=2*V' z
    rw [show 2*((1*w y+Real.log r)-(1*p y+0))=2*(w y-p y)+(Real.log r+Real.log r) by ring,
      hwp,Real.exp_add,Real.exp_add,Real.exp_log hr']
    unfold V' halfPlaneForce V logCornerQ
    change 2*Λ*(Real.exp (2*logCornerSigma S left north r0 (euclideanPlane y))*(r*r))=
      2*(r^2*(2*S.Λ*Real.exp (2*logCornerSigma S left north r0 (euclideanPlane y))/2))
    rw [hS];ring
  obtain ⟨hQI,hQ0⟩:=HC (M:=2*E) (lam:=Λ) (by positivity) hΛ w' p' hw' hp' hDelt hosc
  have hQI':IntegrableOn Q' (ball 0 1):=hQI
  have h1:IntegrableOn (fun _:E₂=>(1:ℝ)) (ball 0 1):=integrableOn_const measure_ball_lt_top.ne
  have hQmajor:IntegrableOn (fun z=>2*(1+|V' z|^(4:ℕ))) (ball 0 1):=(h1.add hVI').const_mul 2
  have hQbound:=setIntegral_mono_on hQI' hQmajor measurableSet_ball
    (fun z _=>by rw [hQeq];linarith [abs_le_one_add_fourth (V' z),le_abs_self (V' z)])
  have hRHS:(∫z in ball (0:E₂) 1,2*(1+|V' z|^(4:ℕ)))=2*(Real.pi+(∫z in ball 0 1,|V' z|^(4:ℕ))):=by
    rw [integral_const_mul,integral_add h1 hVI',setIntegral_const,smul_eq_mul,
      plane_ball_real_volume _ (by norm_num : (0:ℝ)≤1)]
    ring
  rw [hRHS] at hQbound
  have hQM:(∫z in ball (0:E₂) 1,Q' z)≤2*(Real.pi+N):=by linarith
  have hQscale:Q' 0=r^2*logCornerQ S left north r0 (t,θ):=by
    rw [hQeq]
    unfold V' halfPlaneForce V
    rw [blowupAffine_zero]
    change 2*(r^2*(logCornerQ S left north r0 (euclideanPlane x)/2))=_
    rw [microscopicEuclidean_plane]
    ring
  change D^2*logCornerQ S left north r0 (t,θ)≤K
  have heq:D^2*logCornerQ S left north r0 (t,θ)=1024*Q' 0:=by
    rw [hQscale]
    dsimp [r];ring
  rw [heq]
  have hQ0':Q' 0≤Real.exp (2*(C+2*E))*(∫z in ball 0 1,Q' z)/Real.pi:=hQ0
  calc
    _≤1024*(Real.exp (2*(C+2*E))*(∫z in ball 0 1,Q' z)/Real.pi):=
      mul_le_mul_of_nonneg_left hQ0' (by norm_num)
    _≤1024*(Real.exp (2*(C+2*E))*(2*(Real.pi+N))/Real.pi):=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQM (Real.exp_nonneg _)) Real.pi_pos.le) (by norm_num)
    _=K:=by dsimp [K];ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
