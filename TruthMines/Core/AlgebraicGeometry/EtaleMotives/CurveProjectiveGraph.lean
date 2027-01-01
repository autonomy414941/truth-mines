/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGenericGraphField
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteChowDescent

/-! # The projective graph of a nonconstant rational function on a proper curve
The scheme-theoretic image of the generic point has two proper projections.
The first one is birational even when the curve is singular. The second
dominates the true projective line, with its coordinate pulling back to the
original rational function. This construction needs no choice of resolution. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order Algebra
open scoped Polynomial
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
set_option backward.isDefEq.respectTransparency false

/-- Evaluation at the rational function in its actual generic field. -/
abbrev functionEval (s : X ⟶ Spec (.of K)) (z : X.functionField) :
    CommRingCat.of K[X] ⟶ X.functionField :=
  CommRingCat.ofHom (Polynomial.eval₂RingHom (genericScalar s).hom z)

abbrev functionPoint (s : X ⟶ Spec (.of K)) (z : X.functionField) :
    genericSpec X ⟶ ProjectiveLine.lineScheme K :=
  Spec.map (functionEval s z) ≫ ProjectiveLine.chartMap K false

theorem functionPoint_over (s : X ⟶ Spec (.of K)) (z : X.functionField) :
    functionPoint s z ≫ ProjectiveLine.toBase K = genericMap X ≫ s := by
  rw [functionPoint,Category.assoc,ProjectiveLine.chartMap_toBase,← Spec.map_comp]
  rw [← specMap_stalkScalar s (genericPoint X)]
  congr 1
  ext a
  simp [functionEval,genericScalar]

private theorem functionEval_generic (s : X ⟶ Spec (.of K)) (z : X.functionField)
    (ht : letI := (genericScalar s).hom.toAlgebra; Transcendental K z) :
    Spec.map (functionEval s z) (genericPoint (genericSpec X)) =
      genericPoint (ProjectiveLine.affineScheme K) := by
  let := (genericScalar s).hom.toAlgebra
  rw [genericPoint_eq_bot_of_affine,genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  exact transcendental_iff_ker_eq_bot.mp ht

private theorem functionPoint_pull (s : X ⟶ Spec (.of K)) (z : X.functionField)
    (ht : letI := (genericScalar s).hom.toAlgebra; Transcendental K z) :
    ∃ h : functionPoint s z (genericPoint (genericSpec X)) = genericPoint (ProjectiveLine.lineScheme K),
      functionFieldMapOfGeneric (functionPoint s z) h (ProjectiveLine.parameter K false) =
        functionFieldMapOfGeneric (genericMap X) genericMap_generic z := by
  have hj := functionEval_generic s z ht
  let f := Spec.map (functionEval s z)
  let j := ProjectiveLine.chartMap K false
  have : IsDominant f := dominant_of_hits_generic _ hj
  have hc := genericPoint_eq_of_isOpenImmersion j
  refine ⟨(congrArg j hj).trans hc,?_⟩
  rw [genericMap_pull]
  have hh : functionFieldMapOfGeneric (functionPoint s z) _ =
      (openFunctionFieldIso j).hom ≫ functionFieldMapOfGeneric f hj := fraction_pull_comp f j hj hc
  rw [hh,CommRingCat.comp_apply,ProjectiveLine.restrict_parameter]
  exact (affine_pull_constants (functionEval s z) Polynomial.X).trans
    (congrArg (ProjectiveLine.affineInc X.functionField) (by exact Polynomial.eval₂_X ..))

/-- The actual graph normalization is not required: the integral schematic
image already supplies a proper birational comparison model. -/
theorem exists_projective_graph (s : X ⟶ Spec (.of K)) [IsProper s]
    (z : X.functionField) (ht : letI := (genericScalar s).hom.toAlgebra; Transcendental K z) :
    ∃ (G : Scheme.{u}) (_ : IsIntegral G) (_ : _root_.AlgebraicGeometry.IsNoetherian G)
      (p : G ⟶ X) (q : G ⟶ ProjectiveLine.lineScheme K) (_ : IsProper p) (_ : IsProper q)
      (_ : IsDominant p) (_ : IsDominant q),
      p ≫ s = q ≫ ProjectiveLine.toBase K ∧
      Function.Bijective (functionFieldMapOfGeneric p (map_generic_of_dominant p)) ∧
      functionFieldMapOfGeneric p (map_generic_of_dominant p) z =
        functionFieldMapOfGeneric q (map_generic_of_dominant q) (ProjectiveLine.parameter K false) := by
  let t := ProjectiveLine.toBase K
  let v := functionPoint s z
  let r := pullback.lift (genericMap X) v (functionPoint_over s z).symm
  have : QuasiCompact r := QuasiCompact.of_comp r (pullback.fst s t)
  let G := r.image
  have : IsIntegral G := integral_scheme_image r
  let a := r.toImage
  let p : G ⟶ X := r.imageι ≫ pullback.fst s t
  let q : G ⟶ ProjectiveLine.lineScheme K := r.imageι ≫ pullback.snd s t
  have : IsDominant a := inferInstanceAs (IsDominant r.toImage)
  have : IsProper p := inferInstanceAs (IsProper (r.imageι ≫ pullback.fst s t))
  have : IsProper q := inferInstanceAs (IsProper (r.imageι ≫ pullback.snd s t))
  have ep : a ≫ p = genericMap X := by
    simp only [a,p,Scheme.Hom.toImage_imageι_assoc]
    exact pullback.lift_fst ..
  have eq : a ≫ q = v := by
    simp only [a,q,Scheme.Hom.toImage_imageι_assoc]
    exact pullback.lift_snd ..
  have eb : p ≫ s = q ≫ t := by simp [p,q,pullback.condition]
  obtain ⟨hp,hpb⟩ := generic_factor_birational a p ep
  obtain ⟨hv,hz⟩ := functionPoint_pull s z ht
  have ha := map_generic_of_dominant a
  have hq : q (genericPoint G) = genericPoint (ProjectiveLine.lineScheme K) := by
    rw [← ha,← Scheme.Hom.comp_apply,eq]; exact hv
  have : IsDominant p := dominant_of_hits_generic _ hp
  have : IsDominant q := dominant_of_hits_generic _ hq
  have : _root_.AlgebraicGeometry.IsNoetherian G := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (q ≫ t)
    __ := QuasiCompact.compactSpace_of_compactSpace (q ≫ t) }
  refine ⟨G,inferInstance,inferInstance,p,q,inferInstance,inferInstance,inferInstance,inferInstance,
    eb,hpb,(functionFieldMapOfGeneric a ha).hom.injective ?_⟩
  have cp := (fraction_pull_comp a p ha hp).symm.trans (field_map_congr ep _ genericMap_generic)
  have cq := (fraction_pull_comp a q ha hq).symm.trans (field_map_congr eq _ hv)
  change (functionFieldMapOfGeneric p hp ≫ functionFieldMapOfGeneric a ha) z =
    (functionFieldMapOfGeneric q hq ≫ functionFieldMapOfGeneric a ha) _
  rw [cp,cq]
  exact hz.symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
