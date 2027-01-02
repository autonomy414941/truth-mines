/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0EdgeTraceLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleTraceThreeHalvesModulus
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCutoff
import Mathlib.Tactic

/-! # Real normalized edge-to-slice modulus

The actual D0 shift of W or w does not change its normal derivative.
The true reflected coordinate chart preserves product area. The
already verified raw three-halves moment therefore gives the
ordinary trace-to-slice L1 modulus, uniformly in the actual class.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def cornerEdgeSlicePoint (upper:Bool)(s d:ℝ):E₂ :=
  microscopicEuclidean (s,cornerNormalOffset upper+cornerNormalSign upper*d)

/-- Actual original edge potential at a nonnegative inward
distance in the exact first-density normalization. -/
def nativeCornerD0EdgeSlice (S:Space)(T:GlobalTwist S)(left north upper:Bool)(r0 B t:ℝ)
    (p:OrbitPlane):ℝ :=
  nativeCornerD0NormalizedEdgePotential S T left north upper r0 B t
    (cornerEdgeSlicePoint upper p.1 p.2)

/-- True L1 modulus on a fixed finite edge interval, uniformly
over the actual admissible original solutions and late times. -/
theorem nativeCornerD0Normalized_edge_slice_modulus
    {r0 δ B d Mmax a b:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hab:a<b):
    ∃tmin≥2,∃N≥0,∀(S:Space)(T:GlobalTwist S)(left north upper:Bool)(t:ℝ),
      tmin≤t → r0≤S.μ*Real.pi/2 → 
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) → 
      nativePolarNormalization S T r0 δ B d≤Mmax → 
      let u:=nativeCornerD0EdgeSlice S T left north upper r0 B t
      ∀y∈Icc 0 (Real.pi/8),
        IntegrableOn (fun s=>|u (s,y)-u (s,0)|) (Icc a b)∧
        (∫s in Icc a b,|u (s,y)-u (s,0)|)≤((b-a)*y)^(1/3:ℝ)*N^(2/3:ℝ):=by
  obtain ⟨t₀,ht₀,N,hN,HN⟩:=nativeCorner_uniform_raw_rectangle_anchor
    hr hry hrδ hδ hδπ hB hd hMmax hab
  let tmin:=max 2 (max t₀ (1-a))
  refine ⟨tmin,le_max_left _ _,N,hN,?_⟩
  intro S T left north upper t ht hrx hb hM u
  let r:=Real.pi/8
  let e:=cornerNormalOffset upper
  let P:=cornerRetainedOrbitW S T left north upper r0 B
  let q:=cornerNormalizedPull 1 t P
  let W:=nativeCornerD0NormalizedEdgePotential S T left north upper r0 B t
  let U:Set OrbitPlane:={p|0<t+p.1}∩(univ×ˢIoo (-(Real.pi/4)) (Real.pi/4))
  let E:=microscopicMeasureEquiv.trans (polarAffineEquiv 0 e upper)
  have hE(p:OrbitPlane):E p=cornerEdgeSlicePoint upper p.1 p.2:=by
    have H:=polarAffine_coords 0 e upper (microscopicEuclidean p)
    ext i
    fin_cases i
    · change (polarAffine 0 e upper (microscopicEuclidean p)) 0=p.1
      rw [H.1,zero_add];rfl
    · change (polarAffine 0 e upper (microscopicEuclidean p)) 1=e+cornerNormalSign upper*p.2
      rw [H.2]
      cases upper <;> simp [cornerNormalSign,microscopicEuclidean]
  have hEs:ContDiff ℝ ∞ E:=(polarAffine_smooth 0 e upper).comp microscopicEuclidean_smooth
  have hEp:MeasurePreserving E volume volume:=
    (polarAffine_preserving 0 e upper).comp microscopicMeasureEquiv_preserving
  have hU:IsOpen U:=(isOpen_lt continuous_const (continuous_const.add continuous_fst)).inter
    (isOpen_univ.prod isOpen_Ioo)
  have hrect:rect a b r⊆U:=by
    intro p hp
    have ht':1-a≤t:=(le_max_right _ _).trans ((le_max_right _ _).trans ht)
    exact ⟨by change 0<t+p.1;linarith [hp.1.1],
      mem_univ _,by linarith [hp.2.1,Real.pi_pos],by dsimp [r] at hp;linarith [hp.2.2,Real.pi_pos]⟩
  have hrx':r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hry':r0<Real.pi:=by linarith [Real.pi_pos]
  have hq(p:OrbitPlane)(hp:p∈U):ContDiffAt ℝ ∞ q (E p):=by
    have he:cornerShiftEquiv t (E p)=(t+p.1,e+cornerNormalSign upper*p.2):=by
      rw [hE,cornerShiftEquiv_apply];rfl
    apply cornerNormalizedPull_smoothAt
    rw [he]
    cases upper
    · exact logCornerW_reflected_smoothAt S T left north hr hrx' hry' (axisSquareEta B) hp.1.le
        (by change -(Real.pi/2)<0+1*p.2∧0+1*p.2<Real.pi/2
            constructor <;> linarith [hp.2.2.1,hp.2.2.2,Real.pi_pos])
    · exact logCornerw_reflected_smoothAt S T left north hr hrx' hry' hp.1.le
        (by change 0<Real.pi/2+(-1)*p.2∧Real.pi/2+(-1)*p.2<Real.pi
            constructor <;> linarith [hp.2.2.1,hp.2.2.2,Real.pi_pos])
  have hWs(p:OrbitPlane)(hp:p∈U):ContDiffAt ℝ ∞ W (E p):=
    (hq p hp).sub contDiffAt_const
  have heu:u=W∘E:=funext fun p=>by
    change W (cornerEdgeSlicePoint upper p.1 p.2)=W (E p)
    rw [hE]
  have hu:ContDiffOn ℝ ∞ u U:=by
    intro p hp
    rw [heu]
    exact ((hWs p hp).comp p hEs.contDiffAt).contDiffWithinAt
  have hraw:=HN S T left north upper t ((le_max_left _ _).trans ((le_max_right _ _).trans ht)) hrx hb hM
  let K:=cornerPackedRect a b (cornerAnchorLower upper) (cornerAnchorLower upper+cornerAnchorWidth upper)
  let J:=cornerPackedRect a b (if upper then Real.pi/2-r else 0) (if upper then Real.pi/2 else r)
  have hJK:J⊆K:=by
    intro z hz
    change (z 0∈Icc a b∧z 1∈Icc (cornerAnchorLower upper) (cornerAnchorLower upper+cornerAnchorWidth upper))
    have hθ:=hz.2
    cases upper <;> dsimp [J,K,cornerAnchorLower,cornerAnchorWidth,r] at hθ ⊢
    · exact ⟨hz.1,⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩⟩
    · exact ⟨hz.1,⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2]⟩⟩
  have hEJ:E ⁻¹' J=rect a b r:=by
    ext p
    change (E p) 0∈Icc a b∧(E p) 1∈Icc (if upper then Real.pi/2-r else 0) (if upper then Real.pi/2 else r)↔
      p.1∈Icc a b∧p.2∈Icc 0 r
    rw [hE]
    change p.1∈Icc a b∧e+cornerNormalSign upper*p.2∈Icc (if upper then Real.pi/2-r else 0)
      (if upper then Real.pi/2 else r)↔_
    cases upper
    · change (p.1∈Icc a b∧0+1*p.2∈Icc 0 r)↔_
      simp
    · change (p.1∈Icc a b∧Real.pi/2+(-1)*p.2∈Icc (Real.pi/2-r) (Real.pi/2))↔_
      constructor <;> rintro ⟨hx,hy⟩ <;>
        exact ⟨hx,⟨by linarith [hy.1,hy.2],by linarith [hy.1,hy.2]⟩⟩
  let F:=fun z=>‖planarGradient q z‖^(3/2:ℝ)
  have hF:IntegrableOn F K:=hraw.1.1
  have hFb:(∫z in K,F z)≤N:=hraw.1.2
  have hFi:IntegrableOn (F∘E) (rect a b r):=by
    have H:IntegrableOn (F∘E) (E ⁻¹' J):=
      (hEp.integrableOn_comp_preimage E.measurableEmbedding).mpr (hF.mono_set hJK)
    rwa [hEJ] at H
  have hFm:(∫p in rect a b r,(F∘E) p)≤N:=by
    have HE:=hEp.setIntegral_preimage_emb E.measurableEmbedding F J
    rw [hEJ] at HE
    change (∫p in rect a b r,F (E p))≤N
    rw [HE]
    exact (setIntegral_mono_set hF (Eventually.of_forall fun z=>Real.rpow_nonneg (norm_nonneg _) _) hJK.eventuallySubset).trans hFb
  have hdi:IntegrableOn (fun p=>|orbD 1 u p|^(3/2:ℝ)) (rect a b r):=by
    have hc:ContinuousOn (orbD 1 u) U:=(orbD_locally_smooth hU hu 1).continuousOn
    have hp:Continuous (fun x:ℝ=>|x|^(3/2:ℝ)):=continuous_iff_continuousAt.mpr fun _=>
      (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).comp continuous_abs.continuousAt
    exact ((hp.comp_continuousOn hc).mono hrect).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hle:∀p∈rect a b r,|orbD 1 u p|^(3/2:ℝ)≤(F∘E) p:=by
    intro p hp
    have hdiff:DifferentiableAt ℝ W (E p):=(hWs p (hrect hp)).differentiableAt (by simp)
    have hEdef:E=(polarAffine 0 e upper)∘microscopicEuclidean:=rfl
    have hdiff':DifferentiableAt ℝ W (polarAffine 0 e upper (microscopicEuclidean p)):=hdiff
    have hcomp:DifferentiableAt ℝ (W∘polarAffine 0 e upper) (microscopicEuclidean p):=
      hdiff'.comp _ ((polarAffine_smooth 0 e upper).differentiable (by simp) _)
    have H:orbD 1 u p=polarSign upper 1*partialDeriv 1 W (E p):=by
      rw [heu,hEdef,←Function.comp_assoc]
      calc
        _ = partialDeriv 1 (W∘polarAffine 0 e upper) (microscopicEuclidean p):=
          retainedPacked_orbD_at hcomp 1
        _ = _ := polarAffine_partial 0 e upper hdiff' 1
    have HW:partialDeriv 1 W (E p)=partialDeriv 1 q (E p):=by
      unfold W nativeCornerD0NormalizedEdgePotential partialDeriv q
      rw [fderiv_sub_const]
    rw [H,HW,abs_mul,show |polarSign upper 1|=1 by cases upper <;> simp [polarSign],one_mul]
    change |partialDeriv 1 q (E p)|^(3/2:ℝ)≤‖planarGradient q (E p)‖^(3/2:ℝ)
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
    exact microscopic_coordinate_abs_le (planarGradient q (E p)) 1
  have hm:(∫p in rect a b r,|orbD 1 u p|^(3/2:ℝ))≤N:=
    (setIntegral_mono_on hdi hFi (measurableSet_Icc.prod measurableSet_Icc) hle).trans hFm
  exact rectangle_trace_L1_modulus_of_threeHalves hU hab.le (by positivity:r≥0) hN u hu hrect hdi hm

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
