/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripScalarExhaustion
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRetainedDiskScaling
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonGeometry
import Mathlib.Tactic

/-! # The actual product coordinates of the expanded cylinder strip

Packing and translating the two coordinates preserves area and all
coordinate derivatives. Compact rectangles in the expanded strip
split into two compact rectangles in the two reflected patches. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def cornerProductChart (l:ℝ):OrbitPlane≃ᵐ E₂:=
  microscopicMeasureEquiv.trans (horizonAffineEquiv 0 l false)

theorem cornerProductChart_preserving (l:ℝ):
    MeasurePreserving (cornerProductChart l) volume volume:=
  (horizonAffine_preserving 0 l false).comp microscopicMeasureEquiv_preserving

theorem cornerProductChart_coords (l:ℝ)(p:OrbitPlane):
    (cornerProductChart l p) 0=p.1 ∧ (cornerProductChart l p) 1=l+p.2:=by
  change (horizonAffine 0 l false (microscopicEuclidean p)) 0=p.1 ∧
    (horizonAffine 0 l false (microscopicEuclidean p)) 1=l+p.2
  simpa [microscopicEuclidean] using
    horizonAffine_coords 0 l false (microscopicEuclidean p)

theorem cornerProductChart_smooth (l:ℝ):ContDiff ℝ ∞ (cornerProductChart l):=
  (horizonAffine_smooth 0 l false).comp microscopicEuclidean_smooth

theorem cornerProductChart_orbD (l:ℝ){f:E₂→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f (cornerProductChart l p))(i:Fin 2):
    orbD i (f∘cornerProductChart l) p=partialDeriv i f (cornerProductChart l p):=by
  let v:=f∘horizonAffine 0 l false
  have hfa:DifferentiableAt ℝ f (horizonAffine 0 l false (microscopicEuclidean p)):=hf
  have hd:DifferentiableAt ℝ v (microscopicEuclidean p):=
    hfa.comp (microscopicEuclidean p) ((horizonAffine_smooth 0 l false).differentiable (by simp) (microscopicEuclidean p))
  change orbD i (v∘microscopicEuclidean) p=_
  rw [retainedPacked_orbD_at hd i]
  change partialDeriv i (f∘horizonAffine 0 l false) (microscopicEuclidean p)=_
  rw [horizonAffine_partial 0 l false hfa]
  change horizonSign false i * partialDeriv i f (horizonAffine 0 l false (microscopicEuclidean p)) = _
  fin_cases i <;> simp [horizonSign,cornerProductChart] <;> rfl

def cornerPackedRect (a b l u:ℝ):Set E₂:=
  {z|z 0∈Icc a b∧z 1∈Icc l u}

theorem cornerPackedRect_compact (a b l u:ℝ):IsCompact (cornerPackedRect a b l u):=by
  have E:cornerPackedRect a b l u=microscopicEuclidean '' (Icc a b×ˢ Icc l u):=by
    ext z
    constructor
    · intro hz
      exact ⟨euclideanPlane z,hz,microscopicEuclidean_leftInv z⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp
  rw [E]
  exact (isCompact_Icc.prod isCompact_Icc).image microscopicEuclidean_smooth.continuous

theorem cornerProductChart_preimage_rect (a b l ell:ℝ):
    cornerProductChart l ⁻¹' cornerPackedRect a b l (l+ell)=NativeStrip.rect a b ell:=by
  ext p
  change (cornerProductChart l p) 0∈Icc a b ∧ (cornerProductChart l p) 1∈Icc l (l+ell) ↔
    p.1∈Icc a b ∧ p.2∈Icc 0 ell
  rw [(cornerProductChart_coords l p).1,(cornerProductChart_coords l p).2]
  constructor <;> rintro ⟨hp,hq⟩ <;> exact ⟨hp,⟨by linarith [hq.1],by linarith [hq.2]⟩⟩

theorem cornerPackedRect_integral (f:E₂→ℝ)(a b l ell:ℝ):
    (∫z in cornerPackedRect a b l (l+ell),f z)=
      ∫p in NativeStrip.rect a b ell,f (cornerProductChart l p):=by
  conv_lhs => rw [←(cornerProductChart_preserving l).map_eq,setIntegral_map_equiv]
  rw [cornerProductChart_preimage_rect]

theorem cornerPackedRect_integrableOn (f:E₂→ℝ)(a b l ell:ℝ):
    IntegrableOn f (cornerPackedRect a b l (l+ell)) volume↔
      IntegrableOn (f∘cornerProductChart l) (NativeStrip.rect a b ell) volume:=by
  rw [←cornerProductChart_preimage_rect]
  exact ((cornerProductChart_preserving l).integrableOn_comp_preimage
    (cornerProductChart l).measurableEmbedding).symm

theorem cornerExpandedRect_union (a b:ℝ):
    cornerPackedRect a b (-(Real.pi/6)) (2*Real.pi/3)=
      cornerPackedRect a b (-(Real.pi/6)) (Real.pi/4) ∪
        cornerPackedRect a b (Real.pi/4) (2*Real.pi/3):=by
  ext z
  change (z 0∈Icc a b∧z 1∈Icc (-(Real.pi/6)) (2*Real.pi/3)) ↔
    (z 0∈Icc a b∧z 1∈Icc (-(Real.pi/6)) (Real.pi/4)) ∨
      (z 0∈Icc a b∧z 1∈Icc (Real.pi/4) (2*Real.pi/3))
  constructor
  · rintro ⟨hx,hy⟩
    by_cases h:z 1≤Real.pi/4
    · exact Or.inl ⟨hx,hy.1,h⟩
    · exact Or.inr ⟨hx,le_of_not_ge h,hy.2⟩
  · rintro (⟨hx,hy⟩|⟨hx,hy⟩)
    · exact ⟨hx,hy.1,by linarith [hy.2,Real.pi_pos]⟩
    · exact ⟨hx,by linarith [hy.1,Real.pi_pos],hy.2⟩

theorem cornerExpandedRect_axis_subset (a b:ℝ):
    cornerPackedRect a b (-(Real.pi/6)) (Real.pi/4)⊆nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12):=by
  intro z hz
  exact ⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩

theorem cornerExpandedRect_horizon_subset (a b:ℝ):
    cornerPackedRect a b (Real.pi/4) (2*Real.pi/3)⊆nativeCornerStrip (Real.pi/12) (11*Real.pi/12):=by
  intro z hz
  exact ⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
