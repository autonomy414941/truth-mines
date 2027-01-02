/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeAllOrdersUniform
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorAllOrdersExponential
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerReferenceTimeShift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDiskCoverIntegral
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorMatchedDiskInputs
import Mathlib.Tactic

/-! # All finite conformal powers on the full matched corner window -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem translated_disk_moment {F:E₂→ℝ}{r N:ℝ}(c:E₂)
    (hI:IntegrableOn (fun z=>F (horizonAffine (c 0) (c 1) false z)) (ball 0 r))
    (hM:(∫z in ball 0 r,F (horizonAffine (c 0) (c 1) false z))≤N):
    IntegrableOn F (ball c r)∧(∫z in ball c r,F z)≤N:=by
  let A:=horizonAffineEquiv (c 0) (c 1) false
  have hp:MeasurePreserving A volume volume:=horizonAffine_preserving _ _ _
  have hpre:A⁻¹' ball c r=ball 0 r:=by
    ext z
    change dist (horizonAffine (c 0) (c 1) false z) c<r↔dist z 0<r
    rw [center_affine_eq_add,dist_eq_norm,dist_zero_right,show c+z-c=z by abel]
  have hi:IntegrableOn (F∘A) (A⁻¹' ball c r):=by rw [hpre];exact hI
  have hcv:=hp.setIntegral_preimage_emb A.measurableEmbedding F (ball c r)
  rw [hpre] at hcv
  exact ⟨(hp.integrableOn_comp_preimage A.measurableEmbedding).mp hi,hcv.symm.trans_le hM⟩

/-- A finite subcover of compact K can be enumerated by naturals for the
existing finite disk union integral bound. -/
private theorem compact_disk_cover_moments {K:Set E₂}(hK:IsCompact K)
    {ι:Type*}(c:ι→E₂)(r:ι→ℝ)(hc:K⊆⋃i,ball (c i) (r i)):
    ∃n:ℕ,∀(F:E₂→ℝ)(N:ℝ),(∀z,0≤F z)→
      (∀i,IntegrableOn F (ball (c i) (r i))∧(∫z in ball (c i) (r i),F z)≤N)→
      IntegrableOn F K∧(∫z in K,F z)≤(n:ℝ)*N:=by
  classical
  obtain ⟨s,hs⟩:=hK.elim_finite_subcover (fun i=>ball (c i) (r i)) (fun _=>isOpen_ball) hc
  let U(j:ℕ):Set E₂:=if h:j<s.card then ball (c (s.equivFin.symm ⟨j,h⟩)) (r (s.equivFin.symm ⟨j,h⟩)) else ∅
  have hU(j:ℕ):MeasurableSet (U j):=by
    by_cases h:j<s.card <;> simp [U,h,measurableSet_ball]
  have hcover:K⊆⋃j∈Finset.range s.card,U j:=by
    intro z hz
    obtain ⟨i,hi,hzi⟩:=by simpa only [Set.mem_iUnion] using hs hz
    let j:=s.equivFin ⟨i,hi⟩
    refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr j.isLt,?_⟩⟩
    dsimp [U]
    rw [ite_eq_left j.isLt]
    simp only [j,Equiv.symm_apply_apply]
    exact hzi
  refine ⟨s.card,?_⟩
  intro F N hF H
  have hI:∀j∈Finset.range s.card,IntegrableOn F (U j):=by
    intro j hj
    rw [show U j=ball (c (s.equivFin.symm ⟨j,Finset.mem_range.mp hj⟩))
      (r (s.equivFin.symm ⟨j,Finset.mem_range.mp hj⟩)) by simp [U,Finset.mem_range.mp hj]]
    exact (H _).1
  have hM:∀j∈Finset.range s.card,(∫z in U j,F z)≤N:=by
    intro j hj
    rw [show U j=ball (c (s.equivFin.symm ⟨j,Finset.mem_range.mp hj⟩))
      (r (s.equivFin.symm ⟨j,Finset.mem_range.mp hj⟩)) by simp [U,Finset.mem_range.mp hj]]
    exact (H _).2
  have hUI:IntegrableOn F (⋃j∈Finset.range s.card,U j):=integrableOn_finset_iUnion.mpr hI
  refine ⟨hUI.mono_set hcover,?_⟩
  calc
    _≤∫z in ⋃j∈Finset.range s.card,U j,F z:=
      setIntegral_mono_set hUI (Eventually.of_forall hF) hcover.eventuallySubset
    _≤∑j∈Finset.range s.card,∫z in U j,F z:=
      finite_disk_union_integral_le U hU F hF _ hI
    _≤∑j∈Finset.range s.card,N:=Finset.sum_le_sum hM
    _=_:=by simp

/-- One ordinary bound for each finite conformal exponential and
curvature-potential power on the entire retained matched window,
including both physical edges, for the original admissible class. -/
theorem nativeCornerMatchedWindow_all_orders_uniform {Λ r0 δ B d Mmax k:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hk:0<k)
    (left north:Bool):
    ∃tmin≥2,∃C≥0,∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B d≤Mmax→
      let m:=nativeCornerRetainedReference S T left north r0 t
      let σ:=cornerNormalizedPull 1 t (logCornerMatchedSigma S left north r0 m)
      let Q:=cornerNormalizedPull 1 t (logCornerQ S left north r0)
      let K:=cornerPackedRect (-1/2) (1/2) 0 (Real.pi/2)
      IntegrableOn (fun z=>Real.exp (k*σ z)) K∧
      (∫z in K,Real.exp (k*σ z))≤C∧
      IntegrableOn (fun z=>|Q z|^(k/2)) K∧
      (∫z in K,|Q z|^(k/2))≤C:=by
  classical
  obtain ⟨t0,ht0,rL,hrL,C0,hC0,H0⟩:=nativeCornerMatchedEdge_all_orders_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hk left north false
  obtain ⟨t1,ht1,rU,hrU,C1,hC1,H1⟩:=nativeCornerMatchedEdge_all_orders_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hk left north true
  let η:=min rL rU/4
  have hη:0<η:=div_pos (lt_min hrL.1 hrU.1) (by norm_num)
  have hηL:η<rL:=by dsimp [η];linarith [min_le_left rL rU,hrL.1]
  have hηU:η<rU:=by dsimp [η];linarith [min_le_right rL rU,hrU.1]
  have hη':η<Real.pi/4:=by linarith [hrL.2,hηL,Real.pi_pos]
  obtain ⟨t2,ht2,rI,hrI,C2,hC2,_,_,_,H2⟩:=nativeCorner_interior_conformal_exponential_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hη hη' hk
  obtain ⟨L,hL,HL⟩:=nativeCornerRetainedReference_shift_bound (L:=1) (by norm_num)
  let K:=cornerPackedRect (-1/2) (1/2) 0 (Real.pi/2)
  let I:Type:={z:E₂ // z∈K}
  let c(i:I):E₂:=if i.val 1<η then microscopicEuclidean (i.val 0,0)
    else if Real.pi/2-η < i.val 1 then microscopicEuclidean (i.val 0,Real.pi/2) else i.val
  let rad(i:I):ℝ:=if i.val 1<η then rL else if Real.pi/2-η < i.val 1 then rU else rI
  have hcover:K⊆⋃i:I,ball (c i) (rad i):=by
    intro z hz
    let i:I:=⟨z,hz⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    have hθ:0≤z 1∧z 1≤Real.pi/2:=hz.2
    have hdist(a:ℝ):dist z (microscopicEuclidean (z 0,a))=|z 1-a|:=by
      rw [dist_eq_norm,PiLp.norm_eq_of_L2]
      simp [PiLp.sub_apply,Fin.sum_univ_two,microscopicEuclidean,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]
    by_cases h0:z 1<η
    · simp only [c,rad,i,h0,ite_true,mem_ball,hdist,sub_zero]
      rw [abs_of_nonneg hθ.1]
      exact h0.trans hηL
    · by_cases h1:Real.pi/2-η<z 1
      · simp only [c,rad,i,h0,h1,ite_false,ite_true,mem_ball,hdist]
        rw [abs_of_nonpos (sub_nonpos.mpr hθ.2)]
        linarith [hηU]
      · simpa [c,rad,i,h0,h1] using (mem_ball_self hrI: z∈ball z rI)
  obtain ⟨n,Hcover⟩:=compact_disk_cover_moments (cornerPackedRect_compact _ _ _ _) c rad hcover
  let N:=C2+(Real.exp (k*L/2)+1)*(C0+C1)
  have hN:0≤N:=by dsimp [N];positivity
  refine ⟨max t2 (max t0 t1+1),ht2.trans (le_max_left _ _),n*N,by positivity,?_⟩
  intro S T t ht hS hrx hb hM
  dsimp only
  let m:=nativeCornerRetainedReference S T left north r0 t
  let σ:=cornerNormalizedPull 1 t (logCornerMatchedSigma S left north r0 m)
  let Q:=cornerNormalizedPull 1 t (logCornerQ S left north r0)
  let F:=fun z:E₂=>Real.exp (k*σ z)
  let G:=fun z:E₂=>|Q z|^(k/2)
  have hF:∀z,0≤F z:=fun _=>Real.exp_nonneg _
  have hG:∀z,0≤G z:=fun _=>Real.rpow_nonneg (abs_nonneg _) _
  have hB0:∀upper:Bool,∀s∈Icc (-(1:ℝ)/2) (1/2),
      let r:=if upper then rU else rL
      let b:=microscopicEuclidean (s,cornerNormalOffset upper)
      IntegrableOn F (ball b r)∧(∫z in ball b r,F z)≤N∧
      IntegrableOn G (ball b r)∧(∫z in ball b r,G z)≤N:=by
    intro upper s hs r b
    let τ:=t+s
    let m':=nativeCornerRetainedReference S T left north r0 τ
    let σ':=nativeCornerMatchedEdgeSigma S T left north upper r0 τ
    let Q':=cornerMatchedEdgePull upper τ (logCornerQ S left north r0)
    let E:=Real.exp (k*(m'-m)/2)
    have hτ:max t0 t1≤τ:=by have H:=((le_max_right t2 (max t0 t1+1)).trans ht);dsimp [τ];linarith [hs.1]
    have hm:=HL S T left north hr (by linarith [mul_pos S.μ_pos Real.pi_pos])
      (by linarith [Real.pi_pos]) τ t
      (by linarith [ht0.trans ((le_max_left _ _).trans hτ),Real.pi_lt_four])
      (by linarith [ht2.trans ((le_max_left _ _).trans ht),Real.pi_lt_four])
      (by dsimp [τ];rw [show t+s-t=s by ring];apply abs_le.mpr; constructor <;> linarith [hs.1,hs.2])
    have hm':m'-m≤L:=(abs_le.mp hm.1).2
    have hE:E≤Real.exp (k*L/2):=Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hm' hk.le])
    have hE0:0≤E:=Real.exp_nonneg _
    have H':IntegrableOn (fun z=>Real.exp (k*σ' z)) (ball 0 r)∧
      (∫z in ball 0 r,Real.exp (k*σ' z))≤C0+C1∧
      IntegrableOn (fun z=>|Q' z|^(k/2)) (ball 0 r)∧
      (∫z in ball 0 r,|Q' z|^(k/2))≤C0+C1:=by
      cases upper
      · obtain ⟨hi,hb0,hj,hb1⟩:=H0 S T τ ((le_max_left _ _).trans hτ) hS hrx hb hM
        exact ⟨hi,hb0.trans (by linarith),hj,hb1.trans (by linarith)⟩
      · obtain ⟨hi,hb0,hj,hb1⟩:=H1 S T τ ((le_max_right _ _).trans hτ) hS hrx hb hM
        exact ⟨hi,hb0.trans (by linarith),hj,hb1.trans (by linarith)⟩
    have heq(z:E₂):cornerShiftEquiv t (horizonAffine (b 0) (b 1) false z)=cornerMatchedEdgeEquiv upper τ z:=by
      rw [cornerShiftEquiv_apply,cornerMatchedEdgeEquiv_apply,
        (horizonAffine_coords _ _ _ _).1,(horizonAffine_coords _ _ _ _).2]
      change (t+(s+z 0),cornerNormalOffset upper+z 1)=(τ+z 0,cornerNormalOffset upper+z 1)
      dsimp [τ];congr 1; ring
    have hFeq:(fun z=>F (horizonAffine (b 0) (b 1) false z))=fun z=>E*Real.exp (k*σ' z):=by
      funext z
      change Real.exp (k*(logCornerMatchedSigma S left north r0 m
        (cornerShiftEquiv t (horizonAffine (b 0) (b 1) false z))/1))=_
      rw [div_one,heq,logCornerMatchedSigma_shift S left north r0 m' m]
      change Real.exp (k*(σ' z+(m'-m)/2))=_
      rw [show k*(σ' z+(m'-m)/2)=k*(m'-m)/2+k*σ' z by ring,Real.exp_add]
    have hGeq:(fun z=>G (horizonAffine (b 0) (b 1) false z))=fun z=>|Q' z|^(k/2):=by
      funext z
      change |logCornerQ S left north r0 (cornerShiftEquiv t (horizonAffine (b 0) (b 1) false z))/1|^(k/2)=_
      rw [div_one,heq]
      rfl
    have hFb:(∫z in ball 0 r,F (horizonAffine (b 0) (b 1) false z))≤N:=by
      rw [hFeq,integral_const_mul]
      exact (mul_le_mul_of_nonneg_left H'.2.1 hE0).trans
        ((mul_le_mul_of_nonneg_right hE (by linarith)).trans (by dsimp [N];nlinarith))
    have hGb:(∫z in ball 0 r,G (horizonAffine (b 0) (b 1) false z))≤N:=by
      rw [hGeq]
      exact H'.2.2.2.trans (by dsimp [N];nlinarith [mul_nonneg (Real.exp_nonneg (k*L/2)) (add_nonneg hC0 hC1)])
    have hFI:IntegrableOn (fun z=>F (horizonAffine (b 0) (b 1) false z)) (ball 0 r):=by
      rw [hFeq];exact H'.1.const_mul _
    have hGI:IntegrableOn (fun z=>G (horizonAffine (b 0) (b 1) false z)) (ball 0 r):=by
      rw [hGeq];exact H'.2.2.1
    exact ⟨(translated_disk_moment b hFI hFb).1,(translated_disk_moment b hFI hFb).2,
      (translated_disk_moment b hGI hGb).1,(translated_disk_moment b hGI hGb).2⟩
  have hI0:∀b∈cornerPackedRect (-1/2) (1/2) η (Real.pi/2-η),
      IntegrableOn F (ball b rI)∧(∫z in ball b rI,F z)≤N∧
      IntegrableOn G (ball b rI)∧(∫z in ball b rI,G z)≤N:=by
    intro b hb'
    obtain ⟨hi,hb0,_,hj,hb1⟩:=H2 S T left north t ((le_max_left _ _).trans ht) hS hrx hb hM b hb'
    have hQ0(z:E₂):0≤logCornerQ S left north r0 (cornerInteriorCenterEquiv t b z):=
      mul_nonneg (by positivity [S.Λ_pos]) (Real.exp_nonneg _)
    have hFeq:(fun z=>F (horizonAffine (b 0) (b 1) false z))=
        fun z=>Real.exp (k*nativeCornerInteriorSigma S T left north r0 t b z):=by
      funext z
      change Real.exp (k*(_/1))=_
      rw [div_one]
      rfl
    have hGeq:(fun z=>G (horizonAffine (b 0) (b 1) false z))=
        fun z=>(logCornerQ S left north r0 (cornerInteriorCenterEquiv t b z))^(k/2):=by
      funext z
      change |logCornerQ S left north r0 (cornerInteriorCenterEquiv t b z)/1|^(k/2)=_
      rw [div_one,abs_of_nonneg (hQ0 z)]
    have hN2:C2≤N:=by dsimp [N];nlinarith [mul_nonneg (Real.exp_nonneg (k*L/2)) (add_nonneg hC0 hC1)]
    have hFI:IntegrableOn (fun z=>F (horizonAffine (b 0) (b 1) false z)) (ball 0 rI):=by rw [hFeq];exact hi
    have hGI:IntegrableOn (fun z=>G (horizonAffine (b 0) (b 1) false z)) (ball 0 rI):=by rw [hGeq];exact hj
    have hFb:(∫z in ball 0 rI,F (horizonAffine (b 0) (b 1) false z))≤N:=by rw [hFeq];exact hb0.trans hN2
    have hGb:(∫z in ball 0 rI,G (horizonAffine (b 0) (b 1) false z))≤N:=by rw [hGeq];exact hb1.trans hN2
    exact ⟨(translated_disk_moment b hFI hFb).1,(translated_disk_moment b hFI hFb).2,
      (translated_disk_moment b hGI hGb).1,(translated_disk_moment b hGI hGb).2⟩
  have hloc(i:I):IntegrableOn F (ball (c i) (rad i))∧(∫z in ball (c i) (rad i),F z)≤N∧
      IntegrableOn G (ball (c i) (rad i))∧(∫z in ball (c i) (rad i),G z)≤N:=by
    have hi:i.val 0∈Icc (-(1:ℝ)/2) (1/2)∧i.val 1∈Icc 0 (Real.pi/2):=i.property
    by_cases h0:i.val 1<η
    · simpa [c,rad,h0,cornerNormalOffset] using hB0 false (i.val 0) hi.1
    · by_cases h1:Real.pi/2-η < i.val 1
      · simpa [c,rad,h0,h1,cornerNormalOffset] using hB0 true (i.val 0) hi.1
      · have h':i.val∈cornerPackedRect (-1/2) (1/2) η (Real.pi/2-η):=
          ⟨hi.1,le_of_not_gt h0,le_of_not_gt h1⟩
        simpa [c,rad,h0,h1] using hI0 i.val h'
  have hFout:=Hcover F N hF (fun i=>⟨(hloc i).1,(hloc i).2.1⟩)
  have hGout:=Hcover G N hG (fun i=>(hloc i).2.2)
  exact ⟨hFout.1,hFout.2,hGout.1,hGout.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
