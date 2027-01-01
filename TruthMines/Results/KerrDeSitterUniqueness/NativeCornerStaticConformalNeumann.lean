/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitDensityRadialC2
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticGlobalDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEvenPotential
import Mathlib.Tactic

/-! # Actual normal derivative of the new conformal extension

The original signed density is now C² in the true edge chart.
The new conformal field and regular field are C¹, and their
positive-side equalities give the actual diagonal constraints
as local derivative equalities. Thus the edge normal derivative
of the new conformal extension is zero. No original axis value or
higher even conformal regularity is asserted. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem inward_affine_involution (upper:Bool)(z:E₂):
    polarAffine 0 (cornerNormalOffset upper) upper (polarAffine 0 (cornerNormalOffset upper) upper z)=z:=by
  ext i
  fin_cases i
  · change (polarAffine 0 (cornerNormalOffset upper) upper (polarAffine 0 (cornerNormalOffset upper) upper z)) 0=z 0
    rw [(polarAffine_coords 0 (cornerNormalOffset upper) upper _).1,
      (polarAffine_coords 0 (cornerNormalOffset upper) upper _).1]
    ring
  · change (polarAffine 0 (cornerNormalOffset upper) upper (polarAffine 0 (cornerNormalOffset upper) upper z)) 1=z 1
    rw [(polarAffine_coords 0 (cornerNormalOffset upper) upper _).2,
      (polarAffine_coords 0 (cornerNormalOffset upper) upper _).2]
    cases upper <;> simp [cornerNormalOffset]

private theorem inward_affine_edge (upper:Bool)(t:ℝ):
    polarAffine 0 (cornerNormalOffset upper) upper (microscopicEuclidean (t,cornerNormalOffset upper))=
      microscopicEuclidean (t,0):=by
  ext i
  fin_cases i
  · change (polarAffine 0 (cornerNormalOffset upper) upper (microscopicEuclidean (t,cornerNormalOffset upper))) 0=t
    rw [(polarAffine_coords 0 (cornerNormalOffset upper) upper _).1]
    simp [microscopicEuclidean]
  · change (polarAffine 0 (cornerNormalOffset upper) upper (microscopicEuclidean (t,cornerNormalOffset upper))) 1=0
    rw [(polarAffine_coords 0 (cornerNormalOffset upper) upper _).2]
    cases upper <;> simp [cornerNormalOffset,microscopicEuclidean]

private theorem inward_affine_line (upper:Bool)(t d:ℝ):
    polarAffine 0 (cornerNormalOffset upper) upper
      (microscopicEuclidean (t,cornerNormalOffset upper+(if upper then -d else d)))=
      microscopicEuclidean (t,d):=by
  ext i
  fin_cases i
  · change (polarAffine 0 (cornerNormalOffset upper) upper _) 0=t
    rw [(polarAffine_coords 0 (cornerNormalOffset upper) upper _).1]
    simp [microscopicEuclidean]
  · change (polarAffine 0 (cornerNormalOffset upper) upper _) 1=d
    rw [(polarAffine_coords 0 (cornerNormalOffset upper) upper _).2]
    cases upper <;> simp [cornerNormalOffset,microscopicEuclidean]

/-- The actual C² density in the normal-first edge chart gives
C² at the corresponding original signed edge point. -/
theorem staticCorner_density_C2At_of_edge_chart {a:ℝ}(ha:0<a)(v:E₂→ℝ)(t:ℝ)(upper:Bool)
    (hq:ContDiffOn ℝ 2 (fun z:E₂=>v (staticEdgeOrbitChart t upper (z 0,z 1))) (ball (0:E₂) a)):
    ContDiffAt ℝ 2 v (microscopicEuclidean (t,cornerNormalOffset upper)):=by
  let E:=polarAffine 0 (cornerNormalOffset upper) upper
  let o:=microscopicEuclidean (t,cornerNormalOffset upper)
  let q:=fun z:E₂=>v (staticEdgeOrbitChart t upper (z 0,z 1))
  let J:=densityRecenter t∘E
  have hJ:ContDiff ℝ ∞ J:=(densityRecenter_contDiff t).comp (polarAffine_smooth _ _ _)
  have hJo:J o=0:=by
    change densityRecenter t (E o)=0
    rw [show E o=microscopicEuclidean (t,0) from inward_affine_edge upper t,densityRecenter_zero]
  have hId:v=q∘J:=by
    funext z
    have H:microscopicEuclidean (t+J z 1,J z 0)=E z:=by
      ext i
      fin_cases i
      · change t+(densityRecenter t (E z)) 1=(E z) 0
        rw [(densityRecenter_coords t _).2];ring
      · exact (densityRecenter_coords t (E z)).1
    change v z=v (staticEdgeOrbitChart t upper (J z 0,J z 1))
    rw [←staticCorner_inward_chart_eq]
    change v z=v (E (microscopicEuclidean (t+J z 1,J z 0)))
    rw [H,show E (E z)=z from inward_affine_involution upper z]
  rw [hId]
  have hmem:J o∈ball (0:E₂) a:=by rw [hJo];exact mem_ball_self ha
  exact (hq.contDiffAt (isOpen_ball.mem_nhds hmem)).comp o (hJ.contDiffAt.of_le (by simp))

/-- The actual new conformal extension has vanishing inward normal
derivative at an arbitrary true edge center. -/
theorem staticCornerSignedConformalExtension_normal_of_density_C2
    {Λ Dstar r R a:ℝ}(hr:0<r)(hrπ:r≤Real.pi/8)(hR:0<R)(hRr:8*R≤r)(ha:0<a)
    (v p σ h Sconf:E₂→ℝ)(t:ℝ)(upper:Bool)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hQ:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z)
    (hP:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift v p z-cornerStaticPotential Λ Dstar σ z/2)
    (hS:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ σ z= -cornerStaticDrift v p z-‖planarGradient p z‖^2)
    (hTF:∀z∈nativeCornerStrip 0 (Real.pi/2),
      tracelessSecond v z=cornerStaticTracelessSource v p σ z)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    (hIn:0<cornerInwardDerivative v upper t)
    (hq:ContDiffOn ℝ 2 (fun z:E₂=>v (staticEdgeOrbitChart t upper (z 0,z 1))) (ball (0:E₂) a))
    (hh:ContDiffOn ℝ 1 h (nativeCornerStrip (-(2*r)) (2*r)))
    (hhn:partialDeriv 1 h (microscopicEuclidean (t,0))=0)
    (heh:∀z∈nativeCornerStrip 0 (2*r),h z=cornerStaticRegularField v p upper
      (polarAffine 0 (cornerNormalOffset upper) upper z))
    (hSc:ContDiffOn ℝ 1 Sconf (nativeCornerStrip (-R/2) (R/2)))
    (heSc:∀z∈nativeCornerStrip 0 (R/2),Sconf z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)):
    partialDeriv 1 Sconf (microscopicEuclidean (t,0))=0:=by
  let e:=cornerNormalOffset upper
  let o:=microscopicEuclidean (t,e)
  let c:=microscopicEuclidean (t,0)
  let E:=polarAffine 0 e upper
  let Ref:=polarAffine 0 (2*e) true
  let hOrig:=h∘E
  let sOrig:=Sconf∘E
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let V:=nativeCornerStrip (-(Real.pi/2)) Real.pi
  let Y:=E⁻¹' nativeCornerStrip 0 (R/2)
  let hRaw:=cornerStaticRegularField v p upper
  have hE:ContDiff ℝ ∞ E:=polarAffine_smooth _ _ _
  have hEo:E o=c:=inward_affine_edge upper t
  have hY:IsOpen Y:=(nativeCornerStrip_open _ _).preimage hE.continuous
  have hV:IsOpen V:=nativeCornerStrip_open _ _
  have ho: o∈V:=by
    change -(Real.pi/2)<e∧e<Real.pi
    cases upper <;> simp [e,cornerNormalOffset] <;> linarith [Real.pi_pos]
  have hRefO:Ref o=o:=by
    ext i
    fin_cases i
    · change (polarAffine 0 (2*e) true o) 0=o 0
      rw [(polarAffine_coords 0 (2*e) true o).1];ring
    · change (polarAffine 0 (2*e) true o) 1=e
      rw [(polarAffine_coords 0 (2*e) true o).2]
      change 2*e-e=e
      ring
  have hOdd:v∘Ref=ᶠ[𝓝 o](fun z=> -v z):=by
    have hRefV:∀ᶠ z in 𝓝 o,Ref z∈V:=by
      apply (polarAffine_smooth 0 (2*e) true).continuous.continuousAt.tendsto.eventually
      change ∀ᶠ y in 𝓝 (Ref o),y∈V
      rw [hRefO]
      exact hV.mem_nhds ho
    filter_upwards [hV.mem_nhds ho,hRefV] with z hz hz'
    have E0:microscopicEuclidean (z 0,z 1)=z:=by ext i;fin_cases i <;> rfl
    have ER:Ref z=microscopicEuclidean (z 0,if upper then Real.pi-z 1 else -z 1):=by
      ext i
      fin_cases i
      · change (polarAffine 0 (2*e) true z) 0=z 0
        rw [(polarAffine_coords 0 (2*e) true z).1];ring
      · change (polarAffine 0 (2*e) true z) 1=(if upper then Real.pi-z 1 else -z 1)
        rw [(polarAffine_coords 0 (2*e) true z).2]
        cases upper <;> simp [e,cornerNormalOffset,sub_eq_add_neg] <;> ring
    change v (Ref z)= -v z
    have hz0:microscopicEuclidean (z 0,z 1)∈V:=by rw [E0];exact hz
    have hzR:microscopicEuclidean (z 0,if upper then Real.pi-z 1 else -z 1)∈V:=by rw [←ER];exact hz'
    calc
      _=v (microscopicEuclidean (z 0,if upper then Real.pi-z 1 else -z 1)):=congrArg v ER
      _= -v (microscopicEuclidean (z 0,z 1)):=by
        cases upper
        · exact hodd₀ (z 0) (z 1) hz0 hzR
        · exact hodd₁ (z 0) (z 1) hz0 hzR
      _= -v z:=by rw [E0]
  have hv2:ContDiffAt ℝ 2 v o:=staticCorner_density_C2At_of_edge_chart ha v t upper hq
  have hcH:c∈nativeCornerStrip (-(2*r)) (2*r):=⟨by change -(2*r)<0;linarith,by change 0<2*r;linarith⟩
  have hcS:c∈nativeCornerStrip (-R/2) (R/2):=⟨by change -R/2<0;linarith,by change 0<R/2;linarith⟩
  have hhA:ContDiffAt ℝ 1 h (E o):=by rw [hEo];exact hh.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hcH)
  have hSA:ContDiffAt ℝ 1 Sconf (E o):=by rw [hEo];exact hSc.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hcS)
  have hhOrig:ContDiffAt ℝ 1 hOrig o:=hhA.comp o (hE.contDiffAt.of_le (by simp))
  have hSOrig:ContDiffAt ℝ 1 sOrig o:=hSA.comp o (hE.contDiffAt.of_le (by simp))
  have hnH:partialDeriv 1 hOrig o=0:=by
    change partialDeriv 1 (h∘polarAffine 0 e upper) o=0
    rw [polarAffine_partial _ _ _ (hhA.differentiableAt (by simp))]
    change polarSign upper 1*partialDeriv 1 h (E o)=0
    rw [hEo,hhn,mul_zero]
  have hnV:partialDeriv 1 v o≠0:=by
    intro hn
    change 0<cornerNormalSign upper*partialDeriv 1 v o at hIn
    rw [hn,mul_zero] at hIn
    exact (lt_irrefl 0) hIn
  have eH:EqOn hOrig hRaw Y:=by
    intro z hz
    change E z∈nativeCornerStrip 0 (R/2) at hz
    have hz':E z∈nativeCornerStrip 0 (2*r):=⟨hz.1,by linarith [hz.2]⟩
    change h (E z)=hRaw z
    rw [heh _ hz',inward_affine_involution]
  have eS:EqOn sOrig σ Y:=by
    intro z hz
    change E z∈nativeCornerStrip 0 (R/2) at hz
    change Sconf (E z)=σ z
    rw [heSc _ hz,inward_affine_involution]
  have hTF'(d:ℝ)(hd:d∈Ioo 0 (R/4)):
      let x:=microscopicEuclidean (t,e+(if upper then -d else d))
      tracelessSecond v x=cornerStaticTracelessSource v hOrig sOrig x:=by
    intro x
    have hxY:x∈Y:=by
      change E x∈nativeCornerStrip 0 (R/2)
      rw [show E x=microscopicEuclidean (t,d) from inward_affine_line upper t d]
      change 0<d∧d<R/2
      exact ⟨hd.1,by linarith [hd.2]⟩
    have hxU:x∈U:=by
      change 0<e+(if upper then -d else d)∧e+(if upper then -d else d)<Real.pi/2
      cases upper <;> simp [e,cornerNormalOffset] <;> constructor <;> linarith [hd.1,hd.2,Real.pi_pos]
    have J:=hTF x hxU
    have H:=cornerStatic_regularFields_energy_traceless (nativeCornerStrip_open _ _) hv hp hσ hpos hQ hP hS x hxU
    have hJ:tracelessSecond v x=cornerStaticTracelessSource v hRaw σ x:=by
      cases upper
      · exact J.trans H.2.2.symm
      · exact J
    have eHn:=eH.eventuallyEq_of_mem (hY.mem_nhds hxY)
    have eSn:=eS.eventuallyEq_of_mem (hY.mem_nhds hxY)
    have eHd(i:Fin 2):partialDeriv i hOrig x=partialDeriv i hRaw x:=by
      unfold partialDeriv
      rw [eHn.fderiv_eq]
    have eSd(i:Fin 2):partialDeriv i sOrig x=partialDeriv i σ x:=by
      unfold partialDeriv
      rw [eSn.fderiv_eq]
    unfold cornerStaticTracelessSource cornerTracelessFirstPair at *
    rw [eHd 0,eHd 1,eSd 0,eSd 1]
    exact hJ
  have H:=cornerStatic_sigma_edge_normal_of_normal_zero (by positivity:0<R/4) upper
    hv2 hhOrig hSOrig hOdd hnH hnV hTF'
  change partialDeriv 1 (Sconf∘polarAffine 0 e upper) o=0 at H
  rw [polarAffine_partial _ _ _ (hSA.differentiableAt (by simp))] at H
  change polarSign upper 1*partialDeriv 1 Sconf (E o)=0 at H
  rw [hEo] at H
  cases upper <;> simpa [polarSign] using H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
