/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitSmoothEdgeProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderTimeProjection
import Mathlib.Tactic

/-! # Actual profiles for the native filled cylinder

The principal packed fields and the actual smooth even signed
profiles are written in the native real-product coordinates by
the exact linear packing map. Their true density factor and
elementary-flat trace are preserved. This is a genuine instance
of the filled-profile structure rather than assumed profiles.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Actual time-normal packed fields give a true native filled
profile, with the genuine normal-first meridians and the original
principal fields. -/
theorem actualFilledStaticProfiles_of_smooth_edges
    {R c C:ℝ}(_hR:0<R)(_hRπ:R≤Real.pi/2)(hc:0<c)
    (v p σ:E₂→ℝ)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (H Snew G:Bool→E₂→ℝ)
    (hSmooth:∀upper:Bool,
      let U:=nativeCornerStrip (-R) R
      ContDiffOn ℝ ∞ (G upper) U∧ContDiffOn ℝ ∞ (H upper) U∧ContDiffOn ℝ ∞ (Snew upper) U∧
      (∀z∈U,4*c/Real.pi≤G upper z∧G upper z≤2*C)∧
      (∀z∈U,G upper (microscopicEuclidean (z 0,-z 1))=G upper z)∧
      (∀s d:ℝ,H upper (microscopicEuclidean (s,-d))=H upper (microscopicEuclidean (s,d))∧
        Snew upper (microscopicEuclidean (s,-d))=Snew upper (microscopicEuclidean (s,d)))∧
      (∀z∈U,v (polarAffine 0 (cornerNormalOffset upper) upper z)=z 1*G upper z)∧
      (∀z∈nativeCornerStrip 0 R,Snew upper z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)∧
        H upper z=cornerStaticRegularField v p upper (polarAffine 0 (cornerNormalOffset upper) upper z))∧
      (∀s:ℝ,Snew upper (microscopicEuclidean (s,0))+H upper (microscopicEuclidean (s,0))=
        Real.log (G upper (microscopicEuclidean (s,0))))):
    ∃F:FilledStaticProfiles R,F.density=v∘microscopicEuclidean∧
      F.pField=p∘microscopicEuclidean∧F.sigmaField=σ∘microscopicEuclidean∧
      (∀upper q,F.edgeSigma upper q=Snew upper (microscopicEuclidean (q.2,q.1)))∧
      (∀upper q,F.edgeRegular upper q=H upper (microscopicEuclidean (q.2,q.1)))∧
      (∀upper q,F.edgeQuotient upper q=G upper (microscopicEuclidean (q.2,q.1))):=by
  let P:=(univ:Set ℝ)×ˢIoo 0 (Real.pi/2)
  let U:=nativeCornerStrip (-R) R
  let E:OrbitPlane→E₂:=fun q=>microscopicEuclidean (q.2,q.1)
  have hE:ContDiff ℝ ∞ E:=microscopicEuclidean_smooth.comp (contDiff_snd.prodMk contDiff_fst)
  have hMap:MapsTo E (signedNormalStrip R) U:=by
    intro q hq
    exact abs_lt.mp hq
  have hP:MapsTo microscopicEuclidean P (nativeCornerStrip 0 (Real.pi/2)):=fun q hq=>hq.2
  have hGpos(upper:Bool)(q:E₂)(hq:q∈U):0<G upper q:=
    (by positivity:0<4*c/Real.pi).trans_le ((hSmooth upper).2.2.2.1 q hq).1
  let F:FilledStaticProfiles R:={
    density:=v∘microscopicEuclidean
    pField:=p∘microscopicEuclidean
    sigmaField:=σ∘microscopicEuclidean
    density_positive:=fun q hq=>hpos _ (hP hq)
    density_smooth:=hv.comp microscopicEuclidean_smooth.contDiffOn hP
    p_smooth:=hp.comp microscopicEuclidean_smooth.contDiffOn hP
    sigma_smooth:=hσ.comp microscopicEuclidean_smooth.contDiffOn hP
    edgeSigma:=fun upper=>Snew upper∘E
    edgeRegular:=fun upper=>H upper∘E
    edgeQuotient:=fun upper=>G upper∘E
    edgeSigma_smooth:=fun upper=>(hSmooth upper).2.2.1.comp hE.contDiffOn hMap
    edgeRegular_smooth:=fun upper=>(hSmooth upper).2.1.comp hE.contDiffOn hMap
    edgeLogQuotient_smooth:=fun upper=>((hSmooth upper).1.log
      (fun z hz=>(hGpos upper z hz).ne')).comp hE.contDiffOn hMap
    edgeSigma_even:=fun upper d t _=>( (hSmooth upper).2.2.2.2.2.1 t d).2
    edgeRegular_even:=fun upper d t _=>( (hSmooth upper).2.2.2.2.2.1 t d).1
    edgeQuotient_even:=fun upper d t hd=>(hSmooth upper).2.2.2.2.1
      (microscopicEuclidean (t,d)) (abs_lt.mp hd)
    edgeQuotient_positive:=fun upper q hq=>hGpos upper _ (hMap hq)
    trace_match:=fun upper t=>((hSmooth upper).2.2.2.2.2.2.2.2 t).symm
    positive_match:=by
      intro upper d t hd hdR q
      let z:=microscopicEuclidean (t,d)
      have hz:z∈nativeCornerStrip 0 R:=⟨hd,hdR⟩
      have hzU:z∈U:=by
        change -R<d∧d<R
        exact ⟨by linarith,hdR⟩
      have hE':polarAffine 0 (cornerNormalOffset upper) upper z=microscopicEuclidean q:=by
        ext i;fin_cases i
        · change (polarAffine 0 (cornerNormalOffset upper) upper z) 0=t
          rw [(polarAffine_coords _ _ _ _).1]
          change 0+t=t;ring
        · change (polarAffine 0 (cornerNormalOffset upper) upper z) 1=(if upper then Real.pi/2-d else d)
          rw [(polarAffine_coords _ _ _ _).2]
          cases upper <;> simp [cornerNormalOffset,z,microscopicEuclidean,sub_eq_add_neg]
      have hM:=(hSmooth upper).2.2.2.2.2.2.2.1 z hz
      have hFact:=(hSmooth upper).2.2.2.2.2.2.1 z hzU
      rw [hE'] at hM hFact
      refine ⟨hM.1,?_,hFact.symm⟩
      change H upper z=(if upper then p (microscopicEuclidean q) else Real.log (v (microscopicEuclidean q))-p (microscopicEuclidean q))
      cases upper <;> simpa [cornerStaticRegularField] using hM.2 }
  exact ⟨F,rfl,rfl,rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
