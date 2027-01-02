/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenlineAtlas
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorField.Pullback

/-! # The eigenline covering projection is a genuine smooth local diffeomorphism -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap

theorem proj_smooth : ContMDiff I3 I3 ∞ (proj S hgap) := by
  intro z
  let a := chartAt HalfSpace3 (proj S hgap z)
  let b := coverChart S hgap z
  have ha : a∈IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hb : b∈IsManifold.maximalAtlas I3 ∞ C := IsManifold.chart_mem_maximalAtlas z
  have hm : MapsTo b b.source a.target := fun y hy => by
    change coverChart S hgap z y ∈ a.target
    rw [coverChart_apply]
    exact a.map_source (coverChart_proj_mem_source S hgap z y hy)
  have h := (contMDiffOn_symm_of_mem_maximalAtlas ha).comp
    (contMDiffOn_of_mem_maximalAtlas hb) hm
  have heq (y : C) (hy : y∈b.source) : a.symm (b y)=proj S hgap y := by
    change a.symm (coverChart S hgap z y)=_
    rw [coverChart_apply]
    exact a.left_inv (coverChart_proj_mem_source S hgap z y hy)
  exact (h.congr (fun y hy=> (heq y hy).symm)).contMDiffAt
    (b.open_source.mem_nhds (coverChart_mem_source S hgap z))

theorem proj_deriv_bijective (z : C) :
    Function.Bijective (mfderiv I3 I3 (proj S hgap) z) := by
  let a := chartAt HalfSpace3 (proj S hgap z)
  let b := coverChart S hgap z
  have ha : a∈IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hb : b∈IsManifold.maximalAtlas I3 ∞ C := IsManifold.chart_mem_maximalAtlas z
  have ha1 : a∈IsManifold.maximalAtlas I3 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) ha
  have hb1 : b∈IsManifold.maximalAtlas I3 1 C :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hb
  have has : proj S hgap z∈a.source := mem_chart_source _ _
  have hbs : z∈b.source := coverChart_mem_source S hgap z
  obtain ⟨A,hA⟩ := isInvertible_mfderiv_extend ha1 has
  obtain ⟨B,hB⟩ := isInvertible_mfderiv_extend hb1 hbs
  have heq : b.extend I3 =ᶠ[𝓝 z] (a.extend I3) ∘ (proj S hgap) := by
    exact Filter.Eventually.of_forall (fun y=>congrArg I3 (coverChart_apply S hgap z y))
  have hcomp : B.toContinuousLinearMap = A.toContinuousLinearMap ∘L
      mfderiv I3 I3 (proj S hgap) z := by
    rw [hA,hB,heq.mfderiv_eq,mfderiv_comp z
      (a.mdifferentiableAt_extend ha1 has) ((proj_smooth S hgap z).mdifferentiableAt (by simp))]
    rfl
  constructor
  · intro u v huv
    apply B.injective
    change B.toContinuousLinearMap u = B.toContinuousLinearMap v
    rw [hcomp]
    exact congrArg A.toContinuousLinearMap huv
  · intro v
    obtain ⟨u,hu⟩ := B.surjective (A v)
    refine ⟨u,A.injective ?_⟩
    change (A.toContinuousLinearMap ∘L mfderiv I3 I3 (proj S hgap) z) u = A.toContinuousLinearMap v
    rw [←hcomp]
    exact hu

theorem proj_deriv_invertible (z : C) :
    (mfderiv I3 I3 (proj S hgap) z).IsInvertible := by
  let L := mfderiv I3 I3 (proj S hgap) z
  let e := (LinearEquiv.ofBijective L.toLinearMap (proj_deriv_bijective S hgap z)).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

/-- The actual oriented unit eigenvector lifted by the inverse of the
genuine covering projection's differential. -/
def tautological (z : C) : TangentSpace I3 z :=
  (mfderiv I3 I3 (proj S hgap) z).inverse (vec S hgap z)

theorem tautological_push (z : C) :
    mfderiv I3 I3 (proj S hgap) z (tautological S hgap z)=vec S hgap z :=
  (proj_deriv_invertible S hgap z).self_apply_inverse _

theorem tautological_smooth :
    ContMDiff I3 I3.tangent ∞ (T% (tautological S hgap)) := by
  intro z
  obtain ⟨U,ν,e,hU,hze,_,hν,_,_,hm,hvec⟩ := exists_local_smooth_sheet S hgap z
  have hνz := (hν _ (hm hze)).contMDiffAt (hU.mem_nhds (hm hze))
  have hs := hνz.mpullback_vectorField_preimage (proj_smooth S hgap z)
    (proj_deriv_invertible S hgap z) (by simp)
  apply hs.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hze] with y hy
  rw [tautological,VectorField.mpullback,hvec y hy]

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
