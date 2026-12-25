/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ChowEnvelopeCycles
public import TruthMines.Core.Geometry.EtaleMotives.GenericResidueDegree

/-! # Principal relations lift integrally through every Chow envelope

A closed integral subscheme has a proper birational lift, obtained by
taking the reduced closure of the split generic point after base change.
Consequently the norm of each pulled principal function is the original
function, not just a positive power of it.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

/-- Every closed integral subscheme of the target has a proper birational
closed integral lift. The map on actual function fields is bijective. -/
theorem IsChowEnvelope.exists_birational_lift {f : Y ⟶ X} (hf : IsChowEnvelope f) (Z : IntegralSubscheme X) :
    ∃ (W : IntegralSubscheme Y) (m : W.carrier ⟶ Z.carrier),
      IsProper m ∧ ∃ hm : m (genericPoint W.carrier) = genericPoint Z.carrier,
        Function.Bijective (functionFieldMapOfGeneric m hm) ∧ W.inclusion ≫ f = m ≫ Z.inclusion := by
  let p := pullback.fst f Z.inclusion
  let q := pullback.snd f Z.inclusion
  have hq : IsChowEnvelope q := hf.baseChange (IsPullback.of_hasPullback f Z.inclusion)
  have : IsProper q := hq.1
  let z := hq.2.splitPoint (genericPoint Z.carrier)
  let A := pointClosure _ z
  let W : IntegralSubscheme Y := ⟨A.carrier,A.inclusion ≫ p⟩
  let m := A.inclusion ≫ q
  have hz := hq.2.splitPoint_spec (genericPoint Z.carrier)
  have hg : m (genericPoint W.carrier) = genericPoint Z.carrier := by
    change q (A.inclusion (genericPoint A.carrier)) = _
    rw [pointClosure_generic]
    exact hz.1
  have : IsDominant m := dominant_of_hits_generic m hg
  have hd : m.residueDegree (genericPoint W.carrier) = 1 := by
    change (A.inclusion ≫ q).residueDegree (genericPoint A.carrier) = 1
    rw [scheme_residueDegree_comp,residueDegree_of_surjective_stalk A.inclusion,pointClosure_generic,hz.2,one_mul]
  let F := functionFieldMapOfGeneric m hg
  let := F.hom.toAlgebra
  have hr : Module.finrank Z.carrier.functionField W.carrier.functionField = 1 :=
    (residueDegree_generic_eq_functionField m).trans hd
  refine ⟨W,m,inferInstance,hg,Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr,?_⟩
  change (A.inclusion ≫ p) ≫ f = (A.inclusion ≫ q) ≫ Z.inclusion
  rw [Category.assoc,Category.assoc,pullback.condition]

variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

private theorem lift_generator (f : Y ⟶ X) [IsProper f] (hf : IsCompletelyDecomposed f)
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ)
    {a : degreeCycles (.ofField s) k} (ha : IsRationalGenerator _ k a) :
    ∃ b : degreeCycles (.ofField (f ≫ s)) k, IsRationalGenerator _ k b ∧ gradedPush f _ _ k b = a := by
  obtain ⟨Z,hZ,z,hz,rfl⟩ := ha
  obtain ⟨W,m,hmP,hη,hmF,comm⟩ := (show IsChowEnvelope f from ⟨inferInstance,hf⟩).exists_birational_lift Z
  have : IsDominant m := dominant_of_hits_generic m hη
  let t := Z.inclusion ≫ s
  let w := functionFieldMapOfGeneric m hη z
  have hw : w ≠ 0 := (map_ne_zero _).mpr hz
  have hd := fieldDimension_birational m t hη hmF
  have es : W.inclusion ≫ f ≫ s = m ≫ Z.inclusion ≫ s := by
    rw [← Category.assoc,comm,Category.assoc]
  have hW : (CycleDimensionFunction.ofField (f ≫ s)).dim (W.inclusion (genericPoint W.carrier)) = k + 1 := by
    change ((CycleDimensionFunction.ofField (f ≫ s)).onClosed W.inclusion).dim _ = _
    rw [ofField_onClosed,ofField_congr es]
    refine hd.trans ?_
    change (CycleDimensionFunction.ofField (Z.inclusion ≫ s)).dim _ = _
    rw [← ofField_onClosed]
    exact hZ
  have hn : overPush m t (principalCycle w) = principalCycle z :=
    (proper_push_principal_of_equal_dimension m t hd w hw).trans
      (congrArg principalCycle (fieldNorm_birational_pull m hmF z))
  refine ⟨W.divisorInDegree _ _ hW w,⟨W,hW,w,hw,rfl⟩,Subtype.ext ?_⟩
  change overPush f s (W.divisor w) = Z.divisor z
  rw [← push_closed_principal (f ≫ s) W w,← push_closed_principal s Z z]
  change nativePushHom f _ _ (nativePushHom W.inclusion _ _ _) = _
  rw [nativePushHom_comp_ofField]
  have e := nativePushHom_comp_ofField m Z.inclusion s (principalCycle w)
  change nativePushHom Z.inclusion _ _ (overPush m t (principalCycle w)) = _ at e
  rw [hn] at e
  simpa only [comm,ofField_congr es] using e.symm

/-- Every integral rational equivalence downstairs is the exact push of one
upstairs. No denominator is introduced even in positive characteristic. -/
theorem envelope_lifts_relations (f : Y ⟶ X) [IsProper f] (hf : IsCompletelyDecomposed f)
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ) :
    rationalEquivalences (.ofField s) k ≤
      (rationalEquivalences (.ofField (f ≫ s)) k).map (gradedPush f _ _ k) := by
  apply (AddSubgroup.closure_le _).mpr
  intro a ha
  obtain ⟨b,hb,e⟩ := lift_generator f hf s k ha
  exact ⟨b,AddSubgroup.subset_closure hb,e⟩

end TruthMines.Core.Geometry.EtaleMotives.ChowPush
