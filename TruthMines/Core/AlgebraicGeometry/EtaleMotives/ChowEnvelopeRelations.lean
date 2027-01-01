/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowEnvelopeCycles
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GenericResidueDegree
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteResidueLift

/-! # Principal relations lift integrally through every Chow envelope

A closed integral subscheme has a proper birational lift, obtained by
taking the reduced closure of the split generic point after base change.
Consequently the norm of each pulled principal function is the original
function, not just a positive power of it.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

/-- The reduced closure of any point of the fibre above the generic point
gives a proper map of integral subschemes, preserving its exact residue
degree. The point can be split, finite nonsplit, or transcendental. -/
theorem genericLiftClosure (f : Y ⟶ X) [IsProper f] (Z : IntegralSubscheme X)
    (z : (pullback f Z.inclusion : Scheme.{u})) (hz : pullback.snd f Z.inclusion z = genericPoint Z.carrier) :
    ∃ (W : IntegralSubscheme Y) (m : W.carrier ⟶ Z.carrier), IsProper m ∧
      m (genericPoint W.carrier) = genericPoint Z.carrier ∧
      m.residueDegree (genericPoint W.carrier) = (pullback.snd f Z.inclusion).residueDegree z ∧
      W.inclusion ≫ f = m ≫ Z.inclusion := by
  let p := pullback.fst f Z.inclusion
  let q := pullback.snd f Z.inclusion
  let A := pointClosure _ z
  let W : IntegralSubscheme Y := ⟨A.carrier,A.inclusion ≫ p⟩
  let m := A.inclusion ≫ q
  refine ⟨W,m,inferInstance,?_,?_,?_⟩
  · change q (A.inclusion (genericPoint A.carrier)) = _
    rw [pointClosure_generic]; exact hz
  · change (A.inclusion ≫ q).residueDegree (genericPoint A.carrier) = q.residueDegree z
    rw [scheme_residueDegree_comp,residueDegree_of_surjective_stalk A.inclusion,pointClosure_generic,mul_one]
  · change (A.inclusion ≫ p) ≫ f = (A.inclusion ≫ q) ≫ Z.inclusion
    rw [Category.assoc,Category.assoc,pullback.condition]

/-- Every closed integral subscheme of the target has a proper birational
closed integral lift. The map on actual function fields is bijective. -/
theorem IsChowEnvelope.exists_birational_lift {f : Y ⟶ X} (hf : IsChowEnvelope f) (Z : IntegralSubscheme X) :
    ∃ (W : IntegralSubscheme Y) (m : W.carrier ⟶ Z.carrier),
      IsProper m ∧ ∃ hm : m (genericPoint W.carrier) = genericPoint Z.carrier,
        Function.Bijective (functionFieldMapOfGeneric m hm) ∧ W.inclusion ≫ f = m ≫ Z.inclusion := by
  have : IsProper f := hf.1
  have hq := hf.baseChange (IsPullback.of_hasPullback f Z.inclusion)
  let z := hq.2.splitPoint (genericPoint Z.carrier)
  obtain ⟨hz,hd⟩ := hq.2.splitPoint_spec (genericPoint Z.carrier)
  obtain ⟨W,m,hmP,hη,he,comm⟩ := genericLiftClosure f Z z hz
  have : IsDominant m := dominant_of_hits_generic m hη
  let := (functionFieldMapOfGeneric m hη).hom.toAlgebra
  have hr : Module.finrank Z.carrier.functionField W.carrier.functionField = 1 :=
    (residueDegree_generic_eq_functionField m).trans (he.trans hd)
  exact ⟨W,m,hmP,hη,Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr,comm⟩

private theorem norm_of_pulled {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    (m : A ⟶ B) [IsDominant m] (hη : m (genericPoint A) = genericPoint B) (z : B.functionField) :
    schemeFieldNorm m (functionFieldMapOfGeneric m hη z) = z ^ m.residueDegree (genericPoint A) := by
  let := (functionFieldMapOfGeneric m hη).hom.toAlgebra
  change Algebra.norm B.functionField (algebraMap B.functionField A.functionField z) = _
  rw [Algebra.norm_algebraMap,residueDegree_generic_eq_functionField m]

variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]

/-- Pulling a principal generator to an integral closed lift and pushing
it back multiplies by the full generic degree. The same construction is
used for split envelopes and positive-degree nonsplit lifts. -/
theorem push_lifted_principal (f : Y ⟶ X) [IsProper f] (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) (Z : IntegralSubscheme X)
    (hZ : (CycleDimensionFunction.ofField s).dim (Z.inclusion (genericPoint Z.carrier)) = k+1)
    (z : Z.carrier.functionField) (hz : z ≠ 0) (W : IntegralSubscheme Y)
    (m : W.carrier ⟶ Z.carrier) [IsProper m] (hη : m (genericPoint W.carrier) = genericPoint Z.carrier)
    (hd : 0 < m.residueDegree (genericPoint W.carrier)) (comm : W.inclusion ≫ f = m ≫ Z.inclusion) :
    ∃ b : degreeCycles (.ofField (f ≫ s)) k, IsRationalGenerator _ k b ∧
      gradedPush f _ _ k b = m.residueDegree (genericPoint W.carrier) • Z.divisorInDegree (.ofField s) k hZ z := by
  have : IsDominant m := dominant_of_hits_generic m hη
  let t := Z.inclusion ≫ s
  let w := functionFieldMapOfGeneric m hη z
  let d := m.residueDegree (genericPoint W.carrier)
  have hw : w ≠ 0 := (map_ne_zero _).mpr hz
  have eqdim := (fieldDimension_eq_of_residueDegree_pos m t (genericPoint W.carrier) hd).trans
    (congrArg (CycleDimensionFunction.ofField t).dim hη)
  have es : W.inclusion ≫ f ≫ s = m ≫ Z.inclusion ≫ s := by
    rw [← Category.assoc,comm,Category.assoc]
  have hW : (CycleDimensionFunction.ofField (f ≫ s)).dim (W.inclusion (genericPoint W.carrier)) = k + 1 := by
    change ((CycleDimensionFunction.ofField (f ≫ s)).onClosed W.inclusion).dim _ = _
    rw [ofField_onClosed,ofField_congr es]
    refine eqdim.trans ?_
    change (CycleDimensionFunction.ofField (Z.inclusion ≫ s)).dim _ = _
    rw [← ofField_onClosed]
    exact hZ
  have hn : overPush m t (principalCycle w) = d • principalCycle z := by
    refine (proper_push_principal_of_equal_dimension m t eqdim w hw).trans ?_
    change principalCycle (schemeFieldNorm m (functionFieldMapOfGeneric m hη z)) = _
    rw [norm_of_pulled m hη z,principalCycle_pow z hz]
  refine ⟨W.divisorInDegree _ _ hW w,⟨W,hW,w,hw,rfl⟩,Subtype.ext ?_⟩
  change overPush f s (W.divisor w) = d • Z.divisor z
  rw [← push_closed_principal (f ≫ s) W w,← push_closed_principal s Z z]
  change nativePushHom f _ _ (nativePushHom W.inclusion _ _ _) = _
  rw [nativePushHom_comp_ofField]
  have e := nativePushHom_comp_ofField m Z.inclusion s (principalCycle w)
  change nativePushHom Z.inclusion _ _ (overPush m t (principalCycle w)) = _ at e
  rw [hn,map_nsmul] at e
  simpa only [comm,ofField_congr es] using e.symm

private theorem lift_generator (f : Y ⟶ X) [IsProper f] (hf : IsCompletelyDecomposed f)
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ)
    {a : degreeCycles (.ofField s) k} (ha : IsRationalGenerator _ k a) :
    ∃ b : degreeCycles (.ofField (f ≫ s)) k, IsRationalGenerator _ k b ∧ gradedPush f _ _ k b = a := by
  obtain ⟨Z,hZ,z,hz,rfl⟩ := ha
  obtain ⟨W,m,hmP,hη,hmF,comm⟩ := (show IsChowEnvelope f from ⟨inferInstance,hf⟩).exists_birational_lift Z
  have : IsDominant m := dominant_of_hits_generic m hη
  let := (functionFieldMapOfGeneric m hη).hom.toAlgebra
  have ed : m.residueDegree (genericPoint W.carrier) = 1 :=
    (residueDegree_generic_eq_functionField m).symm.trans (Module.finrank_of_bijective_algebraMap hmF)
  obtain ⟨b,hb,he⟩ := push_lifted_principal f s k Z hZ z hz W m hη (by omega) comm
  exact ⟨b,hb,by simpa only [ed,one_smul] using he⟩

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

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
