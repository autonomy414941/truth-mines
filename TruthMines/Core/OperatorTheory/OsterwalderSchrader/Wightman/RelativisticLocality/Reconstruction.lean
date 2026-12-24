module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality.CompactLocality
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.DistributionGluing
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.LinearHalfspaces
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Reconstruction
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.ClusterBoundary

/-! # The scalar Osterwalder--Schrader reconstruction theorem

The compact directed-wedge locality argument is promoted to every
full Schwartz test with spacelike adjacent support, using a smooth
partition of unity and compact Schwartz exhaustion. The last
Wightman axiom is thereby derived from primitive E3. The corrected
primitive Euclidean data yield the original unique tempered
relativistic boundary, actual forward-tube continuation and the
Hilbert-space field reconstruction.

The classical sources are Osterwalder--Schrader, *Axioms for Euclidean
Green's Functions* (1973), §4.5, and the corrected Part II (1975),
§IV.2, DOI 10.1007/BF01645738 and 10.1007/BF01608978 respectively.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function MeasureTheory
open scoped Topology BigOperators SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality

private theorem directed_spacelike_of_gap {k : ℕ} (j : Fin k) (X : Tuples (k+1))
    (hX : spacelike (X j.castSucc) (X j.succ)) :
    ∃ u : SpatialGap,inner ℝ u u=1 ∧ directedSpacelike u (gapIncrement X j) := by
  let x := gapIncrement X j
  let s := spatialPart x
  have hx : X j.castSucc-X j.succ= -x := by simp [x,gapIncrement,neg_sub]
  rw [spacelike,hx,minkowskiSq_time_space] at hX
  have hsp : spatialPart (-x)= -s := by ext i; rfl
  rw [hsp,norm_neg,PiLp.neg_apply,neg_sq] at hX
  have hMargin : abs (x 0)<‖s‖ := by
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg (abs_nonneg (x 0)) (norm_nonneg s))
    nlinarith [sq_abs (x 0)]
  have hn : 0<‖s‖ := (abs_nonneg _).trans_lt hMargin
  let u : SpatialGap := (‖s‖⁻¹:ℝ)•s
  have hu : inner ℝ u u=1 := by
    rw [show u=(‖s‖⁻¹:ℝ)•s from rfl,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have hDir : inner ℝ u s=‖s‖ := by
    rw [show u=(‖s‖⁻¹:ℝ)•s from rfl,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  exact ⟨u,hu,by change abs (x 0) < inner ℝ u s; rwa [hDir]⟩

private theorem directedWedge_isOpen {k : ℕ} (j : Fin k) (u : SpatialGap) :
    IsOpen {X : Tuples (k+1) | directedSpacelike u (gapIncrement X j)} := by
  let P : Euclidean4→ₗ[ℝ]SpatialGap :=
    {toFun := spatialPart,map_add' := spatialPart_add,map_smul' := spatialPart_smul}
  have hC : Continuous (fun X : Tuples (k+1)=>gapIncrement X j) :=
    (continuous_apply j).comp (gapIncrement_continuous k)
  exact isOpen_lt (((EuclideanSpace.proj 0).continuous.comp hC).abs)
    (continuous_const.inner (𝕜:=ℝ) (P.toContinuousLinearMap.continuous.comp hC))

private theorem schwartz_zero_of_local_cover {d : ℕ}
    (L : 𝓢(Eucl d,ℂ)→L[ℂ]ℂ) {O : Set (Eucl d)} (hO : IsOpen O)
    (hLocal : ∀ x∈O,∃ J : Set (Eucl d),IsOpen J ∧ x∈J ∧ J⊆O ∧
      ∀ z : 𝓢(Eucl d,ℂ),tsupport (z : Eucl d→ℂ)⊆J → L z=0)
    (g : 𝓢(Eucl d,ℂ)) (hg : tsupport (g : Eucl d→ℂ)⊆O) : L g=0 := by
  apply continuous_zero_on_of_compact L L.continuous O _ g hg
  intro a ha hs
  have h : ∀ x∈O,∃ J : Set (Eucl d),IsOpen J ∧ x∈J ∧ J⊆O ∧
      ∀ z : 𝓢(Eucl d,ℂ),tsupport (z : Eucl d→ℂ)⊆J → L z=∫ y,(0:ℂ)*z y := by
    simpa using hLocal
  simpa using compact_representation_of_local hO L (fun _=>0) continuousOn_const h a ha hs

private theorem zero_on_directed_support {S : FlatScalarFamily} {F : ScalarFamily}
    (hS : FlatScalarOSAnalyticInput S) (hE3 : FlatPermutationSymmetry S)
    {h : ScalarOSAnalyticInput F} (hR : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily} {U : DistributionFamily}
    (ht : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    (hTube : ForwardTubeRealization T U) (hU : FourierLaplaceBoundary T U)
    {k : ℕ} (j : Fin k) (u : SpatialGap) (hu : inner ℝ u u=1) (g : Test (k+1))
    (hg : ∀ X∈tsupport (g : Tuples (k+1)→ℂ),directedSpacelike u (gapIncrement X j)) :
    U (k+1) g-U (k+1) (permutationTest _ (Equiv.swap j.castSucc j.succ) g)=0 := by
  let D : Test (k+1)→ℂ := fun f=>U (k+1) f-U (k+1) (permutationTest _ (Equiv.swap j.castSucc j.succ) f)
  have hD : Continuous D := (U (k+1)).continuous.sub
    ((U (k+1)).continuous.comp (permutationTest _ (Equiv.swap j.castSucc j.succ)).continuous)
  change D g=0
  apply continuous_zero_on_of_compact D hD {X | directedSpacelike u (gapIncrement X j)} _ g hg
  intro a ha hs
  exact sub_eq_zero.mpr (compact_directed_locality hS hE3 hR ht hTube hU j u hu a ha hs)

private def absoluteLocalityDifference {k : ℕ} (U : DistributionFamily) (j : Fin k) :
    𝓢(Eucl ((k+1)*4),ℂ)→L[ℂ]ℂ :=
  ((U (k+1)).comp (affinePull (canonicalAbsoluteCoords (k+1)) 0))-
    ((U (k+1)).comp ((permutationTest _ (Equiv.swap j.castSucc j.succ)).comp
      (affinePull (canonicalAbsoluteCoords (k+1)) 0)))

private theorem absoluteLocalityDifference_apply {k : ℕ} (U : DistributionFamily) (j : Fin k)
    (g : 𝓢(Eucl ((k+1)*4),ℂ)) :
    absoluteLocalityDifference U j g=
      U (k+1) (affinePull (canonicalAbsoluteCoords (k+1)) 0 g)-
      U (k+1) (permutationTest _ (Equiv.swap j.castSucc j.succ)
        (affinePull (canonicalAbsoluteCoords (k+1)) 0 g)) := rfl

private theorem pull_support {k : ℕ} {V : Set (Tuples (k+1))}
    (g : 𝓢(Eucl ((k+1)*4),ℂ))
    (hg : tsupport (g : Eucl ((k+1)*4)→ℂ)⊆(canonicalAbsoluteCoords (k+1)).symm ⁻¹' V) :
    tsupport (affinePull (canonicalAbsoluteCoords (k+1)) 0 g : Tuples (k+1)→ℂ)⊆V := by
  let Q := canonicalAbsoluteCoords (k+1)
  rw [affinePull_tsupport]
  intro y hy
  have hq : Q y∈tsupport (g : Eucl ((k+1)*4)→ℂ) := by simpa using hy
  have h := hg hq
  change Q.symm (Q y)∈V at h
  simpa using h

/-- The compact wedge proof gives the actual spacelike commutativity
of the original joint tempered distribution, not just a property of
point values away from coincidences. -/
theorem full_adjacent_locality {S : FlatScalarFamily} {F : ScalarFamily}
    (hS : FlatScalarOSAnalyticInput S) (hE3 : FlatPermutationSymmetry S)
    {h : ScalarOSAnalyticInput F} (hR : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily} {U : DistributionFamily}
    (ht : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    (hTube : ForwardTubeRealization T U) (hU : FourierLaplaceBoundary T U)
    {k : ℕ} (j : Fin k) (f : Test (k+1))
    (hf : ∀ X∈tsupport (f : Tuples (k+1)→ℂ),spacelike (X j.castSucc) (X j.succ)) :
    U (k+1) f=U (k+1) (permutationTest _ (Equiv.swap j.castSucc j.succ) f) := by
  let I := {u : SpatialGap // inner ℝ u u=1}
  let V (u : I) := {X : Tuples (k+1) | directedSpacelike u.val (gapIncrement X j)}
  let O : Set (Tuples (k+1)) := ⋃ u : I,V u
  let Q := canonicalAbsoluteCoords (k+1)
  let W : Set (Eucl ((k+1)*4)) := Q.symm ⁻¹' O
  have hO : IsOpen O := isOpen_iUnion fun u : I=>directedWedge_isOpen j u.val
  have hW : IsOpen W := hO.preimage Q.symm.continuous

  have hL : ∀ x∈W,∃ J : Set (Eucl ((k+1)*4)),IsOpen J ∧ x∈J ∧ J⊆W ∧
      ∀ z : 𝓢(Eucl ((k+1)*4),ℂ),tsupport (z : Eucl ((k+1)*4)→ℂ)⊆J →
        absoluteLocalityDifference U j z=0 := by
    intro x hx
    have hxp : Q.symm x∈⋃ u : I,V u := hx
    obtain ⟨u,hu⟩ := mem_iUnion.mp hxp

    let J := Q.symm ⁻¹' V u
    refine ⟨J,(directedWedge_isOpen j u.val).preimage Q.symm.continuous,hu,?_,?_⟩
    · intro y hy
      change Q.symm y∈⋃ v : I,V v
      exact mem_iUnion.mpr ⟨u,hy⟩
    intro z hz

    rw [absoluteLocalityDifference_apply]
    have hz' : tsupport (affinePull Q 0 z : Tuples (k+1)→ℂ)⊆V u := pull_support (k:=k) (V:=V u) z hz
    exact zero_on_directed_support hS hE3 hR ht hTube hU j u.val u.property _ hz'

  let g := affinePull Q.symm 0 f
  have hg : tsupport (g : Eucl ((k+1)*4)→ℂ)⊆W := by
    rw [show g=affinePull Q.symm 0 f from rfl,affinePull_tsupport]
    intro y hy
    have hy' : Q.symm y∈tsupport (f : Tuples (k+1)→ℂ) := by simpa using hy
    obtain ⟨u,hu,hdir⟩ := directed_spacelike_of_gap j (Q.symm y) (hf _ hy')
    change Q.symm y∈⋃ v : I,V v
    exact mem_iUnion.mpr ⟨(⟨u,hu⟩ : I),hdir⟩

  have h0 := schwartz_zero_of_local_cover (absoluteLocalityDifference U j) hW hL g hg

  have he : affinePull Q 0 g=f := by
    simpa only [map_zero,neg_zero,ContinuousLinearEquiv.symm_symm] using affinePull_inverse Q.symm 0 f

  rw [absoluteLocalityDifference_apply,show affinePull (canonicalAbsoluteCoords (k+1)) 0 g=f from he] at h0
  exact sub_eq_zero.mp h0

private theorem locality_any_arity {S : FlatScalarFamily} {F : ScalarFamily}
    (hS : FlatScalarOSAnalyticInput S) (hE3 : FlatPermutationSymmetry S)
    {h : ScalarOSAnalyticInput F} (hR : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily} {U : DistributionFamily}
    (ht : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    (hTube : ForwardTubeRealization T U) (hU : FourierLaplaceBoundary T U)
    (n : ℕ) (i : Fin n) (hi : i.val+1<n) (f : Test n)
    (hf : ∀ X∈tsupport (f : Tuples n→ℂ),spacelike (X i) (X ⟨i.val+1,hi⟩)) :
    U n f=U n (permutationTest _ (Equiv.swap i ⟨i.val+1,hi⟩) f) := by
  cases n with
  | zero => omega
  | succ k =>
    let j : Fin k := ⟨i.val,by omega⟩
    have h₁ : j.castSucc=i := Fin.ext rfl
    have h₂ : j.succ=(⟨i.val+1,hi⟩ : Fin (k+1)) := Fin.ext rfl
    have hf' : ∀ X∈tsupport (f : Tuples (k+1)→ℂ),spacelike (X j.castSucc) (X j.succ) := by
      simpa only [h₁,h₂] using hf
    simpa only [h₁,h₂] using full_adjacent_locality hS hE3 hR ht hTube hU j f hf'

/-- Wightman locality (R3) from the original primitive scalar Euclidean
permutation axiom E3, with the already established actual boundary
and full forward-tube continuation. -/
theorem primitive_OS_boundary_locality {S : FlatScalarFamily} {F : ScalarFamily}
    (hS : FlatScalarOSAnalyticInput S) (hE3 : FlatPermutationSymmetry S)
    {h : ScalarOSAnalyticInput F} (hR : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily} {U : DistributionFamily}
    (ht : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    (hTube : ForwardTubeRealization T U) (hU : FourierLaplaceBoundary T U) :
    DistributionLocality U := by
  intro m n f hf
  exact locality_any_arity hS hE3 hR ht hTube hU (m+2+n) (adjacentFirst m n)
    (by change m+1<m+2+n; omega) f hf

/-- Corrected primitive scalar Osterwalder--Schrader reconstruction:
E0' (linear growth), E1, E2, E3 and E4 on the original collision-flat
Schwartz domain imply one unique genuine relativistic Wightman
boundary and its standard cyclic Hilbert-space field reconstruction.

The same full independent-height boundary and true joint forward tube
are preserved. This is a classical reconstruction theorem, not an
existence statement for a particular interacting Euclidean measure. -/
theorem primitive_OS_wightman_reconstruction {S : FlatScalarFamily}
    (hS : FlatScalarOSAnalyticInput S) (hE3 : FlatPermutationSymmetry S)
    (hE4 : FlatSpatialClustering S) :
    ∃ (F : ScalarFamily) (h : ScalarOSAnalyticInput F) (T : TimeTubeFamily),
      PrimitiveOSRealSliceData S h ∧ EuclideanTrace T F ∧
      ∃! U : DistributionFamily, ∃ d : Axioms U,
        FourierLaplaceBoundary T U ∧ ForwardTubeRealization T U ∧ Reconstructed d := by
  obtain ⟨F,h,T,hR,_,hTr,hTrace,U,⟨hU,hCov,hSpec,hPos,hCluster⟩,hUnique⟩ :=
    primitive_OS_wightman_cluster hS hE4
  have hTube := forward_tube_realization hU hSpec hCov
  have hLoc := primitive_OS_boundary_locality hS hE3 hR hTr hTube hU
  let d : Axioms U := {
    toPositiveData := hPos
    covariance := hCov
    locality := hLoc
    spectrum := hSpec
    cluster := hCluster }

  refine ⟨F,h,T,hR,hTrace,U,⟨d,hU,hTube,wightman_reconstruction d⟩,?_⟩
  intro U' h'
  obtain ⟨d',hU',_,_⟩ := h'
  exact hUnique U' ⟨hU',d'.covariance,d'.spectrum,d'.toPositiveData,d'.cluster⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality
