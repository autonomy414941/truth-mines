module

public import TruthMines.Core.RingTheory.LocalHomological.ExternalTensorTotal
public import TruthMines.Core.RingTheory.LocalHomological.ExternalTensorModules

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape ModuleCat Module IsLocalRing
open scoped TensorProduct

abbrev qChain := ChainComplex (ModuleCat ℚ) ℕ
abbrev qTensorComplex (K L : qChain) :=
  mapBifunctor K L (curriedTensor (ModuleCat ℚ)) (.down ℕ)
abbrev qTensorMap {K K' L L' : qChain} (f : K ⟶ K') (g : L ⟶ L') :
    qTensorComplex K L ⟶ qTensorComplex K' L' :=
  mapBifunctorMap f g (curriedTensor (ModuleCat ℚ)) (.down ℕ)

theorem qTensorMap_id (K L : qChain) : qTensorMap (𝟙 K) (𝟙 L) = 𝟙 _ := by
  ext n : 1
  apply mapBifunctor.hom_ext
  intro i j h
  simp [qTensorMap]

theorem qTensorMap_comp {K₁ K₂ K₃ L₁ L₂ L₃ : qChain}
    (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃) (u : L₁ ⟶ L₂) (v : L₂ ⟶ L₃) :
    qTensorMap f u ≫ qTensorMap g v = qTensorMap (f ≫ g) (u ≫ v) := by
  ext n : 1
  apply mapBifunctor.hom_ext
  intro i j h
  simp only [qTensorMap,HomologicalComplex.comp_f,Category.assoc,ι_mapBifunctorMap_assoc,
    ι_mapBifunctorMap,Functor.map_comp,NatTrans.comp_app]
  rw [← Category.assoc, ← NatTrans.naturality, Category.assoc]
  simp [Category.assoc]
  rw [whisker_exchange_assoc (f.f i) (u.f j),whisker_exchange_assoc (g.f i) (u.f j)]

/-- The tensor of homotopy equivalences of rational complexes is again
a homotopy equivalence, using the genuine total-complex homotopies. -/
def qTensorHomotopyEquiv {K K' L L' : qChain} (f : HomotopyEquiv K K')
    (g : HomotopyEquiv L L') : HomotopyEquiv (qTensorComplex K L) (qTensorComplex K' L') where
  hom := qTensorMap f.hom g.hom
  inv := qTensorMap f.inv g.inv
  homotopyHomInvId :=
    (Homotopy.ofEq (qTensorMap_comp f.hom f.inv g.hom g.inv)).trans
      ((mapBifunctorMapHomotopy₁ f.homotopyHomInvId (g.hom ≫ g.inv)
        (curriedTensor (ModuleCat ℚ)) (.down ℕ)).trans
        ((mapBifunctorMapHomotopy₂ (𝟙 K) g.homotopyHomInvId (curriedTensor (ModuleCat ℚ))
          (.down ℕ)).trans (Homotopy.ofEq (qTensorMap_id K L))))
  homotopyInvHomId :=
    (Homotopy.ofEq (qTensorMap_comp f.inv f.hom g.inv g.hom)).trans
      ((mapBifunctorMapHomotopy₁ f.homotopyInvHomId (g.inv ≫ g.hom)
        (curriedTensor (ModuleCat ℚ)) (.down ℕ)).trans
        ((mapBifunctorMapHomotopy₂ (𝟙 K') g.homotopyInvHomId (curriedTensor (ModuleCat ℚ))
          (.down ℕ)).trans (Homotopy.ofEq (qTensorMap_id K' L'))))

/-- External totalization takes quasi-isomorphisms of bounded-below
complexes to quasi-isomorphisms. The base field, not the two Artinian
algebras, is used for this exactness assertion. -/
theorem extTotal_quasiIso {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S]
    {K K' : ChainComplex (ModuleCat R) ℕ} {L L' : ChainComplex (ModuleCat S) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') [QuasiIso f] [QuasiIso g] :
    QuasiIso (mapBifunctorMap f g (extFunctor R S) (.down ℕ)) := by
  have hf := (ChainComplex.quasiIso_iff_of_projective ((resComplex R).map f)).1 inferInstance
  have hg := (ChainComplex.quasiIso_iff_of_projective ((resComplex S).map g)).1 inferInstance
  obtain ⟨ef,hf⟩ := hf
  obtain ⟨eg,hg⟩ := hg
  have hq : QuasiIso (qTensorMap ((resComplex R).map f) ((resComplex S).map g)) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ⟨qTensorHomotopyEquiv ef eg,by simp [qTensorHomotopyEquiv,hf,hg]⟩
  letI := hq
  have hnat := extTotalRestriction_natural f g
  have hmap : QuasiIso (((resComplex (R ⊗[ℚ] S)).map
      (mapBifunctorMap f g (extFunctor R S) (.down ℕ))) ≫ (extTotalRestrictionIso K' L').hom) := by
    rw [hnat]
    infer_instance
  letI := hmap
  haveI : QuasiIso ((resComplex (R ⊗[ℚ] S)).map
      (mapBifunctorMap f g (extFunctor R S) (.down ℕ))) := by
    rw [← quasiIso_iff_comp_right _ (extTotalRestrictionIso K' L').hom]
    infer_instance
  exact (quasiIso_map_iff_of_preservesHomology _ (rationalRestriction (R ⊗[ℚ] S))).1 inferInstance

variable (A B : AugAlg)
abbrev singleA (M : ModuleCat A) := (ChainComplex.single₀ (ModuleCat A)).obj M
abbrev singleB (N : ModuleCat B) := (ChainComplex.single₀ (ModuleCat B)).obj N

theorem singleBlockZero (M : ModuleCat A) (N : ModuleCat B) (i j : ℕ)
    (h : i+j ≠ 0) : IsZero (extObj A B ((singleA A M).X i) ((singleB B N).X j)) := by
  by_cases hi : i=0
  · have hj : j≠0 := by omega
    exact Functor.map_isZero ((extFunctor A B).obj ((singleA A M).X i))
      (isZero_single_obj_X (.down ℕ) 0 N j hj)
  · exact Functor.map_isZero ((extFunctor A B).flip.obj ((singleB B N).X j))
      (isZero_single_obj_X (.down ℕ) 0 M i hi)

theorem singleTotalZero (M : ModuleCat A) (N : ModuleCat B) (n : ℕ) (h : n≠0) :
    IsZero ((extTotal (singleA A M) (singleB B N)).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply mapBifunctor.hom_ext
  intro i j hij
  have hz := singleBlockZero A B M N i j (by change i+j=n at hij; omega)
  exact hz.eq_of_src _ _

def singleTotalZeroIso (M : ModuleCat A) (N : ModuleCat B) :
    (extTotal (singleA A M) (singleB B N)).X 0 ≅ extObj A B M N where
  hom := mapBifunctorDesc (fun i j h => by
    change i+j=0 at h
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    subst i; subst j
    exact 𝟙 _)
  inv := ιMapBifunctor (singleA A M) (singleB B N) (extFunctor A B)
    (.down ℕ) 0 0 0 rfl
  hom_inv_id := by
    apply mapBifunctor.hom_ext
    intro i j hij
    change i+j=0 at hij
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    subst i; subst j
    simp
  inv_hom_id := by simp; rfl

/-- The true total complex of two complexes concentrated at zero is
concentrated at zero, with external tensor as its only term. -/
def extTotalSingleIso (M : ModuleCat A) (N : ModuleCat B) :
    extTotal (singleA A M) (singleB B N) ≅
      (ChainComplex.single₀ (ModuleCat (A.tensor B))).obj (extObj A B M N) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => ?_) ?_
  · by_cases hn : n=0
    · subst n
      exact singleTotalZeroIso A B M N
    · exact IsZero.iso (singleTotalZero A B M N n hn)
        (isZero_single_obj_X (.down ℕ) 0 _ n hn)
  · intro i j hij
    exact (singleTotalZero A B M N i (by change j+1=i at hij; omega)).eq_of_src _ _

variable (X : FiniteMod A) (Y : FiniteMod B)

/-- The external tensor of the two genuine native projective resolutions
is a projective resolution over the tensor algebra. -/
def tensorResolution : ProjectiveResolution (extObj A B X.obj Y.obj) where
  complex := extTotal X.complex Y.complex
  projective n := by
    let I := degIndex n
    let F : I → ModuleCat (A.tensor B) := extBlocks X.complex Y.complex n
    haveI (p : I) : Projective (F p) := by
      change Projective (extObj A B (X.term p.1.1) (Y.term p.1.2))
      exact Projective.of_iso (extFreeIso A B (Fin (X.rank p.1.1)) (Fin (Y.rank p.1.2))).symm inferInstance
    change Projective (∐ F)
    infer_instance
  π := mapBifunctorMap X.resolution.π Y.resolution.π (extFunctor A B) (.down ℕ) ≫
    (extTotalSingleIso A B X.obj Y.obj).hom
  quasiIso := by
    haveI := extTotal_quasiIso X.resolution.π Y.resolution.π
    infer_instance

private theorem diff_radical (C : AugAlg) (Z : FiniteMod C) (i j : ℕ) (x : Z.complex.X i) :
    Z.complex.d i j x ∈ maximalIdeal C • (⊤ : Submodule C (Z.complex.X j)) := by
  have h := Z.residueComplex_d_zero i j
  change (FiniteMod.residueTensor (R:=C)).map (Z.complex.d i j) = 0 at h
  have hz := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) ((1:ResidueField C) ⊗ₜ[C] x)
  rw [← LinearMap.ker_tensorProductMk]
  exact hz

/-- Every differential of the total resolution vanishes after applying
the genuine residue tensor functor of the tensor algebra. -/
theorem tensorResolution_minimal (n m : ℕ) :
    (FiniteMod.residueTensor (R:=A.tensor B)).map ((tensorResolution A B X Y).complex.d n m) = 0 := by
  let T := FiniteMod.residueTensor (R:=A.tensor B)
  apply (isColimitOfPreserves T (colimit.isColimit
    (Discrete.functor (extBlocks X.complex Y.complex n)))).hom_ext
  intro p
  obtain ⟨⟨⟨i,j⟩,h⟩⟩ := p
  change T.map (ιMapBifunctor X.complex Y.complex (extFunctor A B) (.down ℕ) i j n h) ≫
    T.map ((extTotal X.complex Y.complex).d n m) = _ ≫ 0
  rw [← T.map_comp, comp_zero]
  simp only [mapBifunctor.d_eq,Preadditive.comp_add,mapBifunctor.ι_D₁,mapBifunctor.ι_D₂,
    Functor.map_add]
  have h₁ : T.map (mapBifunctor.d₁ X.complex Y.complex (extFunctor A B) (.down ℕ) i j m) = 0 := by
    by_cases hrel : (ComplexShape.down ℕ).Rel i ((ComplexShape.down ℕ).next i)
    · rw [mapBifunctor.d₁_eq' X.complex Y.complex _ _ hrel j m]
      simp only [Functor.map_units_smul,Functor.map_comp]
      have hz := radical_map_residue_zero (A.tensor B)
        (extMap (X.complex.d i ((ComplexShape.down ℕ).next i)) (𝟙 (Y.complex.X j)))
        (extMap_left_radical A B _ _ (diff_radical A X _ _))
      change _ • (T.map (extMap _ (𝟙 _)) ≫ _) = _
      rw [hz,zero_comp,smul_zero]
    · rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ hrel,Functor.map_zero]
  have h₂ : T.map (mapBifunctor.d₂ X.complex Y.complex (extFunctor A B) (.down ℕ) i j m) = 0 := by
    by_cases hrel : (ComplexShape.down ℕ).Rel j ((ComplexShape.down ℕ).next j)
    · rw [mapBifunctor.d₂_eq' X.complex Y.complex _ _ i hrel m]
      simp only [Functor.map_units_smul,Functor.map_comp]
      have hz := radical_map_residue_zero (A.tensor B)
        (extMap (𝟙 (X.complex.X i)) (Y.complex.d j ((ComplexShape.down ℕ).next j)))
        (extMap_right_radical A B _ _ (diff_radical B Y _ _))
      change _ • (T.map (extMap (𝟙 _) _) ≫ _) = _
      rw [hz,zero_comp,smul_zero]
    · rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ hrel,Functor.map_zero]
  rw [h₁,h₂,add_zero]

end TruthMines.Core.RingTheory.LocalHomological
