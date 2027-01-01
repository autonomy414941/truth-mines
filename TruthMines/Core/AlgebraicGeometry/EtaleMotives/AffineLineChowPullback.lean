/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineLineChowGenerators

/-! # Affine-line pullback is surjective on all integral Chow groups
Over a field of any characteristic, with no hypotheses of smoothness,
normality or reducedness, every class on the relative affine line is a
flat pullback. This is the surjectivity assertion, not an inverse.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {k : Type u} [Field k] {X Z T P : Scheme.{u}}

/-- Closed pushforward on point cycles preserves the subgroup represented
by flat pullback and rational equivalence in a Cartesian square. -/
theorem pullImageCycles_closed_square {l : P ⟶ T} {s : P ⟶ Z} {j : T ⟶ X} {i : Z ⟶ X}
    (sq : IsPullback l s j i) [IsClosedImmersion i] [IsClosedImmersion l]
    [LocallyOfFiniteType j] [QuasiCompact j] [LocallyOfFiniteType s] [QuasiCompact s]
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian T]
    [_root_.AlgebraicGeometry.IsNoetherian Z] [_root_.AlgebraicGeometry.IsNoetherian P]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (p t : ℤ)
    (a : AlgebraicCycle P ℤ) (ha : a ∈ pullImageCycles s (i ≫ f) p t) :
    cycleExtend (X := P) (Y := T) ⟨l,l.isClosedEmbedding.injective⟩ a ∈ pullImageCycles j f p t := by
  classical
  let δ := CycleDimensionFunction.ofField f
  let δZ := CycleDimensionFunction.ofField (i ≫ f)
  let Δ := CycleDimensionFunction.ofField (j ≫ f)
  let ΔP := CycleDimensionFunction.ofField (s ≫ i ≫ f)
  have hi : δ.onClosed i = δZ := ofField_onClosed i f
  have hl : Δ.onClosed l = ΔP := (ofField_onClosed l (j ≫ f)).trans
    (ofField_congr (by rw [← Category.assoc,sq.w,Category.assoc]))
  obtain ⟨_,⟨b,rfl⟩,v,hv,he⟩ := AddSubgroup.mem_sup.mp ha
  let ei : Z ↪ X := ⟨i,i.isClosedEmbedding.injective⟩
  let el : P ↪ T := ⟨l,l.isClosedEmbedding.injective⟩
  let c := extendGraded δZ δ p ei (fun z ↦ congrArg (fun d : CycleDimensionFunction Z ↦ d.dim z) hi) b
  have hh := fiberPull_mem_image j f p t c
  change fiberPullCycle j (cycleExtend ei b.val) ∈ _ at hh
  rw [fiberPullCycle_closed_square sq b.val] at hh
  change fiberPullCycle s b.val + v = a at he
  rw [← he,map_add]
  exact (pullImageCycles j f p t).add_mem hh
    (relation_mem_pullImage j f p t (relationCycles_closed l ΔP Δ t hl v hv))

variable (n : Type u) [Unique n] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [_root_.AlgebraicGeometry.IsNoetherian X]

/-- Pullback to the affine line is onto on every homogeneous integral Chow
group of a finite-type scheme over a field, in all characteristics. -/
theorem chowAffineLinePull_surjective [_root_.AlgebraicGeometry.IsNoetherian 𝔸(n; X)] (p : ℤ) :
    Function.Surjective (chowFlatPull (𝔸(n; X) ↘ X) f (affineLine_pureOne n X) p) := by
  classical
  let j := 𝔸(n; X) ↘ X
  apply chowFlatPull_surjective_of_pointBasisOne
  intro z hd
  let y := j z
  let W := pointClosure X y
  let i := W.inclusion
  let l := AffineSpace.map (n := n) i
  let s := 𝔸(n; W.carrier) ↘ W.carrier
  let sq := AffineSpace.isPullback_map (n := n) i
  haveI : IsClosedImmersion l := by
    change IsClosedImmersion (AffineSpace.map (n := n) i)
    rw [← sq.isoPullback_hom_fst]
    infer_instance
  haveI : CompactSpace 𝔸(n; W.carrier) := (quasiCompact_iff_compactSpace s).mp inferInstance
  haveI : _root_.AlgebraicGeometry.IsNoetherian 𝔸(n; W.carrier) := by
    have := LocallyOfFiniteType.isLocallyNoetherian s
    exact ⟨⟩
  have hi : i (genericPoint W.carrier) = y := pointClosure_generic y
  have hz : z ∈ Set.range l := by
    rw [range_of_pullback_square sq]
    exact ⟨_,hi⟩
  obtain ⟨t,ht⟩ := hz
  have hgen : s t = genericPoint W.carrier := by
    apply i.isClosedEmbedding.injective
    have hst := congrArg (fun b : 𝔸(n; W.carrier) ⟶ X ↦ b t) sq.w
    exact hst.symm.trans ((congrArg j ht).trans hi.symm)
  let Δ := CycleDimensionFunction.ofField (j ≫ f)
  let ΔP := CycleDimensionFunction.ofField (s ≫ i ≫ f)
  have hl : Δ.onClosed l = ΔP := (ofField_onClosed l (j ≫ f)).trans
    (ofField_congr (by rw [← Category.assoc,sq.w,Category.assoc]))
  have hdim : ΔP.dim t = p+1 := (congrArg (fun d : CycleDimensionFunction 𝔸(n; W.carrier) ↦ d.dim t) hl).symm.trans
    ((congrArg Δ.dim ht).trans (by simpa using hd))
  have h := affineLine_horizontal_represented n (i ≫ f) p t hgen hdim
  have e := pullImageCycles_closed_square sq f p (p+1) _ h
  rw [cycleExtend_pointBasisOne] at e
  change pointBasisOne 𝔸(n; X) (l t) ∈ pullImageCycles j f p (p+1) at e
  rw [ht] at e
  simpa using e

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
