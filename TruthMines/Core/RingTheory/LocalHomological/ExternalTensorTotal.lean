module

public import TruthMines.Core.RingTheory.LocalHomological.ExternalTensor
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape
open scoped TensorProduct

abbrev degIndex (n : ℕ) := {p : ℕ×ℕ // p.1+p.2=n}

instance (n : ℕ) : Finite (degIndex n) := Finite.of_injective
  (fun p => (⟨p.1.1,by have h:=p.2; omega⟩ : Fin (n+1))) (by
    intro p q h
    have he : p.1.1 = q.1.1 := congrArg Fin.val h
    have hp := p.2
    have hq := q.2
    apply Subtype.ext
    exact Prod.ext he (by omega))

noncomputable instance (n : ℕ) : Fintype (degIndex n) := Fintype.ofFinite _

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

abbrev extTotal (K : ChainComplex (ModuleCat R) ℕ) (L : ChainComplex (ModuleCat S) ℕ) :=
  mapBifunctor K L (extFunctor R S) (.down ℕ)

abbrev resComplex (R : Type) [CommRing R] [Algebra ℚ R] :=
  (rationalRestriction R).mapHomologicalComplex (.down ℕ)

abbrev qTotal (K : ChainComplex (ModuleCat R) ℕ) (L : ChainComplex (ModuleCat S) ℕ) :=
  mapBifunctor ((resComplex R).obj K) ((resComplex S).obj L) (curriedTensor (ModuleCat ℚ)) (.down ℕ)

variable (K : ChainComplex (ModuleCat R) ℕ) (L : ChainComplex (ModuleCat S) ℕ)

abbrev extBlocks (n : ℕ) (p : degIndex n) := extObj R S (K.X p.1.1) (L.X p.1.2)

abbrev qBlocks (n : ℕ) (p : degIndex n) :=
  (rationalRestriction R).obj (K.X p.1.1) ⊗ (rationalRestriction S).obj (L.X p.1.2)

/-- Restriction of scalars commutes with the finite degreewise coproduct
of the external total complex. -/
def totalTermRestrictionIso (n : ℕ) :
    (rationalRestriction (R ⊗[ℚ] S)).obj ((extTotal K L).X n) ≅ (qTotal K L).X n :=
  preservesColimitIso (rationalRestriction (R ⊗[ℚ] S)) (Discrete.functor (extBlocks K L n)) ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso (fun p : Discrete (degIndex n) =>
      extRestrictIso R S (K.X p.as.1.1) (L.X p.as.1.2)))

@[reassoc] theorem resTerm_ι (i₁ i₂ n : ℕ) (h : i₁+i₂=n) :
    (rationalRestriction (R ⊗[ℚ] S)).map
      (ιMapBifunctor K L (extFunctor R S) (.down ℕ) i₁ i₂ n h) ≫
      (totalTermRestrictionIso K L n).hom =
    (extRestrictIso R S (K.X i₁) (L.X i₂)).hom ≫
      ιMapBifunctor ((resComplex R).obj K) ((resComplex S).obj L) (curriedTensor (ModuleCat ℚ))
        (.down ℕ) i₁ i₂ n h := by
  change (rationalRestriction (R ⊗[ℚ] S)).map (colimit.ι (Discrete.functor (extBlocks K L n))
    (Discrete.mk ⟨(i₁,i₂),h⟩)) ≫ _ = _
  simp [totalTermRestrictionIso,ι_preservesColimitIso_hom_assoc,ιMapBifunctor,
    HomologicalComplex₂.ιTotal,GradedObject.ιMapObj]

private theorem resExtMap_natural {M M' : ModuleCat R} {N N' : ModuleCat S}
    (f : M ⟶ M') (g : N ⟶ N') :
    (rationalRestriction (R ⊗[ℚ] S)).map (extMap f g) ≫
      (extRestrictIso R S M' N').hom = (extRestrictIso R S M N).hom ≫
      ((rationalRestriction R).map f ⊗ₘ (rationalRestriction S).map g) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add z w hz hw => rw [map_add,map_add,hz,hw]

private theorem resTerm_ιOrZero (i₁ i₂ n : ℕ) :
    (rationalRestriction (R ⊗[ℚ] S)).map
      (ιMapBifunctorOrZero K L (extFunctor R S) (.down ℕ) i₁ i₂ n) ≫
      (totalTermRestrictionIso K L n).hom =
    (extRestrictIso R S (K.X i₁) (L.X i₂)).hom ≫
      ιMapBifunctorOrZero ((resComplex R).obj K) ((resComplex S).obj L) (curriedTensor (ModuleCat ℚ))
        (.down ℕ) i₁ i₂ n := by
  by_cases h : i₁+i₂=n
  · rw [ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h,ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h,
      resTerm_ι]
  · rw [ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h,ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h]
    simp

theorem res_d₁ (i₁ i₂ n : ℕ) :
    (rationalRestriction (R ⊗[ℚ] S)).map
      (mapBifunctor.d₁ K L (extFunctor R S) (.down ℕ) i₁ i₂ n) ≫
      (totalTermRestrictionIso K L n).hom =
    (extRestrictIso R S (K.X i₁) (L.X i₂)).hom ≫
      mapBifunctor.d₁ ((resComplex R).obj K) ((resComplex S).obj L) (curriedTensor (ModuleCat ℚ))
        (.down ℕ) i₁ i₂ n := by
  by_cases h : (ComplexShape.down ℕ).Rel i₁ ((ComplexShape.down ℕ).next i₁)
  · rw [mapBifunctor.d₁_eq' K L _ _ h i₂ n,mapBifunctor.d₁_eq' _ _ _ _ h i₂ n]
    simp only [Functor.map_units_smul,Linear.units_smul_comp,Linear.comp_units_smul,Functor.map_comp,Category.assoc]
    congr 1
    rw [resTerm_ιOrZero,← Category.assoc]
    simpa [extFunctor,Category.assoc] using congrArg (fun f => f ≫
      ιMapBifunctorOrZero ((resComplex R).obj K) ((resComplex S).obj L)
        (curriedTensor (ModuleCat ℚ)) (.down ℕ) ((ComplexShape.down ℕ).next i₁) i₂ n)
      (resExtMap_natural (K.d i₁ ((ComplexShape.down ℕ).next i₁)) (𝟙 (L.X i₂)))
  · rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ h,mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ h]
    simp

theorem res_d₂ (i₁ i₂ n : ℕ) :
    (rationalRestriction (R ⊗[ℚ] S)).map
      (mapBifunctor.d₂ K L (extFunctor R S) (.down ℕ) i₁ i₂ n) ≫
      (totalTermRestrictionIso K L n).hom =
    (extRestrictIso R S (K.X i₁) (L.X i₂)).hom ≫
      mapBifunctor.d₂ ((resComplex R).obj K) ((resComplex S).obj L) (curriedTensor (ModuleCat ℚ))
        (.down ℕ) i₁ i₂ n := by
  by_cases h : (ComplexShape.down ℕ).Rel i₂ ((ComplexShape.down ℕ).next i₂)
  · rw [mapBifunctor.d₂_eq' K L _ _ i₁ h n,mapBifunctor.d₂_eq' _ _ _ _ i₁ h n]
    simp only [Functor.map_units_smul,Linear.units_smul_comp,Linear.comp_units_smul,Functor.map_comp,Category.assoc]
    congr 1
    rw [resTerm_ιOrZero,← Category.assoc]
    simpa [extFunctor,Category.assoc] using congrArg (fun f => f ≫
      ιMapBifunctorOrZero ((resComplex R).obj K) ((resComplex S).obj L)
        (curriedTensor (ModuleCat ℚ)) (.down ℕ) i₁ ((ComplexShape.down ℕ).next i₂) n)
      (resExtMap_natural (𝟙 (K.X i₁)) (L.d i₂ ((ComplexShape.down ℕ).next i₂)))
  · rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ h,mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ h]
    simp

/-- The degreewise isomorphisms respect the actual two signed total
differentials. -/
def extTotalRestrictionIso : (resComplex (R ⊗[ℚ] S)).obj (extTotal K L) ≅ qTotal K L := by
  refine HomologicalComplex.Hom.isoOfComponents (totalTermRestrictionIso K L) ?_
  intro n m hnm
  apply (isColimitOfPreserves (rationalRestriction (R ⊗[ℚ] S))
    (colimit.isColimit (Discrete.functor (extBlocks K L n)))).hom_ext
  intro j
  obtain ⟨⟨⟨i₁,i₂⟩,h⟩⟩ := j
  change (rationalRestriction (R ⊗[ℚ] S)).map (ιMapBifunctor K L (extFunctor R S)
    (.down ℕ) i₁ i₂ n h) ≫ _ = (rationalRestriction (R ⊗[ℚ] S)).map
      (ιMapBifunctor K L (extFunctor R S) (.down ℕ) i₁ i₂ n h) ≫ _
  rw [resTerm_ι_assoc]
  rw [show ((resComplex (R ⊗[ℚ] S)).obj (extTotal K L)).d n m =
    (rationalRestriction (R ⊗[ℚ] S)).map ((extTotal K L).d n m) from rfl]
  rw [← (rationalRestriction (R ⊗[ℚ] S)).map_comp_assoc]
  simp only [mapBifunctor.d_eq,Preadditive.comp_add,mapBifunctor.ι_D₁,mapBifunctor.ι_D₂,
    Functor.map_add,Preadditive.add_comp,Category.assoc,res_d₁,res_d₂]

variable {K L} {K' : ChainComplex (ModuleCat R) ℕ} {L' : ChainComplex (ModuleCat S) ℕ}

/-- Naturality of the comparison, in particular on the two actual
resolution augmentations. -/
theorem extTotalRestriction_natural (f : K ⟶ K') (g : L ⟶ L') :
    ((resComplex (R ⊗[ℚ] S)).map (mapBifunctorMap f g (extFunctor R S) (.down ℕ))) ≫
      (extTotalRestrictionIso K' L').hom = (extTotalRestrictionIso K L).hom ≫
      mapBifunctorMap ((resComplex R).map f) ((resComplex S).map g)
        (curriedTensor (ModuleCat ℚ)) (.down ℕ) := by
  ext n : 1
  apply (isColimitOfPreserves (rationalRestriction (R ⊗[ℚ] S))
    (colimit.isColimit (Discrete.functor (extBlocks K L n)))).hom_ext
  intro j
  obtain ⟨⟨⟨i₁,i₂⟩,h⟩⟩ := j
  change (rationalRestriction (R ⊗[ℚ] S)).map (ιMapBifunctor K L (extFunctor R S)
    (.down ℕ) i₁ i₂ n h) ≫ _ = (rationalRestriction (R ⊗[ℚ] S)).map
      (ιMapBifunctor K L (extFunctor R S) (.down ℕ) i₁ i₂ n h) ≫ _
  simp only [HomologicalComplex.comp_f,extTotalRestrictionIso,Hom.isoOfComponents_hom_f,Category.assoc]
  rw [resTerm_ι_assoc]
  rw [show ((resComplex (R ⊗[ℚ] S)).map (mapBifunctorMap f g (extFunctor R S) (.down ℕ))).f n =
    (rationalRestriction (R ⊗[ℚ] S)).map ((mapBifunctorMap f g (extFunctor R S) (.down ℕ)).f n) from rfl]
  rw [← (rationalRestriction (R ⊗[ℚ] S)).map_comp_assoc]
  simp only [ι_mapBifunctorMap,Functor.map_comp,Category.assoc,resTerm_ι]
  change ((rationalRestriction (R ⊗[ℚ] S)).map (extMap (f.f i₁) (𝟙 (L.X i₂))) ≫
      (rationalRestriction (R ⊗[ℚ] S)).map (extMap (𝟙 (K'.X i₁)) (g.f i₂))) ≫
      (extRestrictIso R S (K'.X i₁) (L'.X i₂)).hom ≫
      ιMapBifunctor ((resComplex R).obj K') ((resComplex S).obj L') (curriedTensor (ModuleCat ℚ))
        (.down ℕ) i₁ i₂ n h =
    (extRestrictIso R S (K.X i₁) (L.X i₂)).hom ≫
      ((rationalRestriction R).map (f.f i₁) ▷ (rationalRestriction S).obj (L.X i₂)) ≫
      ((rationalRestriction R).obj (K'.X i₁) ◁ (rationalRestriction S).map (g.f i₂)) ≫
      ιMapBifunctor ((resComplex R).obj K') ((resComplex S).obj L') (curriedTensor (ModuleCat ℚ))
        (.down ℕ) i₁ i₂ n h
  rw [← Functor.map_comp,← extMap_comp,Category.comp_id,Category.id_comp,← tensorHom_def_assoc]
  rw [← Category.assoc,resExtMap_natural,Category.assoc]

end TruthMines.Core.RingTheory.LocalHomological
