module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DerivedCoefficientHom

/-! # Functoriality of the resolved-total-Hom comparisons in a coefficient map

The equivalence computing derived Hom can be evaluated on a genuine
cocycle, so postcomposition on a resolution corresponds to the ordinary
coefficient action in the derived category. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits DerivedCategory CochainComplex CochainComplex.HomComplex HomologicalComplex

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Evaluation of the resolved comparison on a cocycle representative. -/
theorem resolvedCoefficientHom_mk {P I : CochainComplex C ℤ} {n : ℤ}
    (h : P.IsKProjective ∨ I.IsKInjective) (z : Cocycle P I n) :
    resolvedCoefficientHomAddEquiv P I n h (.mk z) =
      Q.map (Cocycle.equivHomShift.symm z) ≫ (Q.commShiftIso n).hom.app I := by
  let a := Cocycle.equivHomShift.symm z
  let D := quotientCompQhIso C
  change (D.inv.app P ≫ Qh.map ((HomotopyCategory.quotient C _).map a)) ≫
    (D.hom.app (I⟦n⟧) ≫ (Q.commShiftIso n).hom.app I) = _
  simp only [Category.assoc, D, quotientCompQhIso_hom_naturality_assoc, Iso.inv_hom_id_app_assoc]
  rfl

/-- Compatibility with postcomposition by any map of coefficient complexes.
The input may be K-projective instead of imposing injectivity on either
of the two coefficient complexes. -/
theorem resolvedCoefficientHom_postcomp {P I J : CochainComplex C ℤ} {n : ℤ}
    (h : P.IsKProjective ∨ I.IsKInjective) (h' : P.IsKProjective ∨ J.IsKInjective)
    (z : Cocycle P I n) (g : I ⟶ J) :
    resolvedCoefficientHomAddEquiv P J n h' (.mk (z.postcomp g)) =
      resolvedCoefficientHomAddEquiv P I n h (.mk z) ≫ (Q.map g)⟦n⟧' := by
  rw [resolvedCoefficientHom_mk, resolvedCoefficientHom_mk, Cocycle.equivHomShift_symm_postcomp,
    Functor.map_comp, Category.assoc]
  simpa only [Category.assoc, Functor.comp_map] using
    congrArg (fun t => Q.map (Cocycle.equivHomShift.symm z) ≫ t) ((Q.commShiftIso n).hom.naturality g)

omit [HasDerivedCategory C] in
/-- The usual cohomology map of a morphism of total Hom complexes evaluated
on cocycles, without an abstract identification of the induced map. -/
theorem homologyHomComplex_map_mk {D : Type*} [Category.{v} D] [Preadditive D]
    {K L : CochainComplex C ℤ} {K' L' : CochainComplex D ℤ}
    (a : HomComplex K L ⟶ HomComplex K' L') (n : ℤ)
    (x : Cocycle K L n) (y : Cocycle K' L' n) (hy : a.f n x.val = y.val) :
    homologyAddEquiv K' L' n ((homologyMap a n) ((homologyAddEquiv K L n).symm (.mk x))) =
      CohomologyClass.mk y := by
  let φ := (shortComplexFunctor AddCommGrpCat (.up ℤ) n).map a
  let A := leftHomologyData K L n
  let B := leftHomologyData K' L' n
  let γ := ShortComplex.leftHomologyMapData φ A B
  have hz : γ.φK x = y := by
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom γ.commi x).trans hy
  have hh := γ.homologyMap_comm
  have hv := ConcreteCategory.congr_hom hh (A.homologyIso.inv (CohomologyClass.mk x))
  have hπ := ConcreteCategory.congr_hom γ.commπ x
  change B.homologyIso.hom (ShortComplex.homologyMap φ (A.homologyIso.inv (CohomologyClass.mk x))) = _
  refine hv.trans ?_
  change γ.φH (A.homologyIso.hom (A.homologyIso.inv _)) = _
  rw [Iso.inv_hom_id_apply]
  exact hπ.trans (congrArg (fun z => CohomologyClass.mk z) hz)

section Adjunction
variable {D : Type*} [Category.{v} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) [F.Additive] [G.Additive]
  {P : CochainComplex C ℤ} {I J : CochainComplex D ℤ} {n : ℤ}

omit [HasDerivedCategory C] in
/-- Degreewise transposition preserves actual closed cochains. -/
def transposedCoefficientCocycle (z : Cocycle ((F.mapHomologicalComplex _).obj P) I n) :
    Cocycle P ((G.mapHomologicalComplex _).obj I) n :=
  Cocycle.mk (transposedCochain a P I n z.val) _ rfl
    (by rw [transposedCochain_delta, z.δ_eq_zero, map_zero])

omit [HasDerivedCategory C] in
/-- The additive Hom cohomology adjunction sends a representative to its
degreewise transpose. -/
theorem adjointHomCohomology_mk (z : Cocycle ((F.mapHomologicalComplex _).obj P) I n) :
    adjointHomCohomology a P I n (.mk z) = .mk (transposedCoefficientCocycle a z) := by
  exact homologyHomComplex_map_mk (adjointHomComplexIso a P I).hom n z
    (transposedCoefficientCocycle a z) rfl

omit [HasDerivedCategory C] in
/-- The transpose carries coefficient postcomposition to the image under
the original right adjoint, in all degrees. -/
theorem transposedCoefficientCocycle_postcomp (z : Cocycle ((F.mapHomologicalComplex _).obj P) I n)
    (g : I ⟶ J) :
    transposedCoefficientCocycle a (z.postcomp g) =
      (transposedCoefficientCocycle a z).postcomp ((G.mapHomologicalComplex _).map g) := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q h
  change (a.homEquiv _ _) ((z.val.comp (Cochain.ofHom g) (add_zero n)).v p q h) =
    ((transposedCochain a P I n z.val).comp (Cochain.ofHom ((G.mapHomologicalComplex _).map g))
      (add_zero n)).v p q h
  simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  exact a.homEquiv_naturality_right (z.val.v p q h) (g.f q)

variable [HasDerivedCategory D]

/-- Resolved adjunction between native shifted Hom groups. The projective
hypothesis is on P, not on the image F(P), and only the original coefficient
complex I is required to be K-injective. -/
def resolvedAdjointHomEquiv (P : CochainComplex C ℤ) (I : CochainComplex D ℤ)
    [P.IsKProjective] [I.IsKInjective] (n : ℤ) :
    ShiftedHom (Q.obj ((F.mapHomologicalComplex _).obj P)) (Q.obj I) n ≃+
      ShiftedHom (Q.obj P) (Q.obj ((G.mapHomologicalComplex _).obj I)) n :=
  (resolvedCoefficientHomAddEquiv _ _ n (Or.inr inferInstance)).symm.trans <|
    (adjointHomCohomology a P I n).trans
      (resolvedCoefficientHomAddEquiv _ _ n (Or.inl inferInstance))

theorem resolvedAdjointHomEquiv_mk [P.IsKProjective] [I.IsKInjective]
    (z : Cocycle ((F.mapHomologicalComplex _).obj P) I n) :
    resolvedAdjointHomEquiv a P I n
      (resolvedCoefficientHomAddEquiv _ _ n (Or.inr inferInstance) (.mk z)) =
      resolvedCoefficientHomAddEquiv _ _ n (Or.inl inferInstance) (.mk (transposedCoefficientCocycle a z)) := by
  simp only [resolvedAdjointHomEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
    adjointHomCohomology_mk]

/-- Naturality of the resolved adjunction in maps of coefficient complexes
before or after applying the right adjoint. -/
theorem resolvedAdjointHomEquiv_postcomp [P.IsKProjective] [I.IsKInjective] [J.IsKInjective]
    (x : ShiftedHom (Q.obj ((F.mapHomologicalComplex _).obj P)) (Q.obj I) n) (g : I ⟶ J) :
    resolvedAdjointHomEquiv a P J n (x ≫ (Q.map g)⟦n⟧') =
      resolvedAdjointHomEquiv a P I n x ≫ (Q.map ((G.mapHomologicalComplex _).map g))⟦n⟧' := by
  obtain ⟨c, rfl⟩ := (resolvedCoefficientHomAddEquiv _ _ n (Or.inr inferInstance)).surjective x
  obtain ⟨z, rfl⟩ := c.mk_surjective
  rw [← resolvedCoefficientHom_postcomp (Or.inr inferInstance) (Or.inr inferInstance),
    resolvedAdjointHomEquiv_mk, resolvedAdjointHomEquiv_mk, transposedCoefficientCocycle_postcomp,
    resolvedCoefficientHom_postcomp]

/-- The inverse transpose obeys the same coefficient square. -/
theorem resolvedAdjointHomEquiv_symm_postcomp [P.IsKProjective] [I.IsKInjective] [J.IsKInjective]
    (x : ShiftedHom (Q.obj P) (Q.obj ((G.mapHomologicalComplex _).obj I)) n) (g : I ⟶ J) :
    (resolvedAdjointHomEquiv a P J n).symm (x ≫ (Q.map ((G.mapHomologicalComplex _).map g))⟦n⟧') =
      (resolvedAdjointHomEquiv a P I n).symm x ≫ (Q.map g)⟦n⟧' := by
  apply (resolvedAdjointHomEquiv a P J n).injective
  rw [AddEquiv.apply_symm_apply, resolvedAdjointHomEquiv_postcomp, AddEquiv.apply_symm_apply]

end Adjunction

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
