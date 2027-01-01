/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCylinderWindow
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakEvenStripExtension
public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripPoincare
import Mathlib.Tactic

/-! # Cylinder window bounds for the actual even extension

A principal-strip absolute mass bound transfers to the two-sided
period by the ordinary volume-preserving angular reflection. The
principal-strip bound remains an explicit hypothesis; no periodic
or boundedness conclusion on the input is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Function
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- Actual principal-window mass at most A yields the ordinary
twice-width cylinder-window bound at most 2A for the reflected
extension. Agreement on the principal strip is only almost
everywhere; the other half uses the exact reflection formula. -/
theorem cylinderWindowBound_of_even_extension
    {ell eps A:ℝ}(hell:0<ell)(heps:0<eps)
    (v V:Plane→ℝ)(hV:LocallyIntegrable V volume)
    (hAgree:V=ᵐ[volume.restrict (evenExpandedStrip ell eps)] v)
    (hSecond:∀z:Plane,z 1∈Icc ell (2*ell)→V z=v (angularReflect ell z))
    (hPrincipal:∀s:ℝ,
      IntegrableOn (fun p:OrbitPlane=>v (microscopicEuclidean p)) (NativeStrip.rect s (s+1) ell) volume∧
      (∫p in NativeStrip.rect s (s+1) ell,|v (microscopicEuclidean p)|)≤A):
    CylinderWindowBound V (2*ell) (2*A) := by
  intro s
  let L:=cylinderWindow s 0 ell
  let R:=cylinderWindow s ell (2*ell)
  let U:=cylinderWindow s 0 (2*ell)
  have hi:IntegrableOn V U volume:=
    hV.integrableOn_isCompact (cylinderWindow_compact _ _ _)
  have iP:IntegrableOn (fun p:OrbitPlane=>V (microscopicEuclidean p))
      (Icc s (s+1)×ˢ Icc 0 (2*ell)) volume:=
    (microscopicEuclidean_integrableOn V U).mp hi
  refine ⟨iP,?_⟩
  have hLsub:L⊆evenExpandedStrip ell eps:=by
    intro z hz
    change -eps<z 1∧z 1<ell+eps
    exact ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hL:(∫z in L,|V z|)=(∫z in L,|v z|):=
    integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hLsub hAgree).mono fun _ h=>congrArg abs h)
  have hvbound:(∫z in L,|v z|)≤A:=by
    rw [microscopicEuclidean_integral]
    exact (hPrincipal s).2
  have hLbound:(∫z in L,|V z|)≤A:=hL.trans_le hvbound
  have hpre:angularReflect ell ⁻¹' L=R:=by
    ext z
    change (angularReflect ell z) 0∈Icc s (s+1)∧
      (angularReflect ell z) 1∈Icc 0 ell ↔ z 0∈Icc s (s+1)∧z 1∈Icc ell (2*ell)
    rw [(angularReflect_coords ell z).1,(angularReflect_coords ell z).2]
    constructor <;> rintro ⟨hx,hy⟩ <;> exact ⟨hx,⟨by linarith [hy.1,hy.2],by linarith [hy.1,hy.2]⟩⟩
  have hRI:(∫z in R,|V z|)=(∫z in L,|v z|):=by
    calc
      _=∫z in R,|v (angularReflect ell z)|:=setIntegral_congr_fun
        (cylinderWindow_compact _ _ _).measurableSet
        (fun z hz=>congrArg abs (hSecond z hz.2))
      _=_:=by
        rw [←hpre]
        exact (angularReflect_preserving ell).setIntegral_preimage_emb
          (angularReflect ell).measurableEmbedding (fun z=>|v z|) L
  have hRbound:(∫z in R,|V z|)≤A:=hRI.trans_le hvbound
  rw [microscopicEuclidean_integral] at hLbound hRbound
  change (∫p in Icc s (s+1)×ˢ Icc 0 ell,|V (microscopicEuclidean p)|)≤A at hLbound
  change (∫p in Icc s (s+1)×ˢ Icc ell (2*ell),|V (microscopicEuclidean p)|)≤A at hRbound
  let g:OrbitPlane→ℝ:=fun p=>|V (microscopicEuclidean p)|
  let P:=Icc s (s+1)×ˢ Icc 0 ell
  let Q:=Icc s (s+1)×ˢ Icc ell (2*ell)
  let Q':=Icc s (s+1)×ˢ Ioc ell (2*ell)
  let W:=Icc s (s+1)×ˢ Icc 0 (2*ell)
  change (∫p in W,g p)≤2*A
  have iW:IntegrableOn g W volume:=iP.abs
  have iL:IntegrableOn g P volume:=iW.mono_set
    (fun p hp=>⟨hp.1,hp.2.1,by linarith [hp.2.2,hell]⟩)
  have iR:IntegrableOn g Q volume:=iW.mono_set
    (fun p hp=>⟨hp.1,by linarith [hp.2.1,hell],hp.2.2⟩)
  have hsub:Q'⊆Q:=fun p hp=>⟨hp.1,Ioc_subset_Icc_self hp.2⟩
  have hd:Disjoint P Q':=by
    rw [Set.disjoint_left]
    intro z hz h
    exact (not_lt_of_ge hz.2.2) h.2.1
  have hu:P∪Q'=W:=by
    dsimp only [P,Q',W]
    rw [←Set.prod_union,Icc_union_Ioc_eq_Icc hell.le (by linarith : ell≤2*ell)]
  have H:=setIntegral_union hd (measurableSet_Icc.prod measurableSet_Ioc) iL (iR.mono_set hsub)
  rw [hu] at H
  have hsmall:(∫p in Q',g p)≤∫p in Q,g p:=
    setIntegral_mono_set iR (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall hsub)
  rw [H]
  linarith only [hLbound,hRbound,hsmall]

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
