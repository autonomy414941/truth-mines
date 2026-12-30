module

public import TruthMines.Core.RingTheory.LocalHomological.Codepth.MinimalComplex
public import TruthMines.Core.RingTheory.LocalHomological.Codepth.GhostNilpotence
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological.Codepth

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing CochainComplex HomComplex
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor
open TruthMines.Core.RingTheory.LocalHomological.HomologyBasics

variable {R : Type u} [CommRing R] [IsLocalRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev connector (S : ShortComplex (Cpx R))
    (s : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting) :
    S.X₃ ⟶ S.X₁⟦(1:ℤ)⟧ := homOfDegreewiseSplit S s

theorem connector_f (S : ShortComplex (Cpx R))
    (s : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting) (i : ℤ) :
    (connector S s).f i = (s i).s ≫ S.X₂.d i (i+1) ≫ (s (i+1)).r := by
  rw [homOfDegreewiseSplit_f]
  simp [cocycleOfDegreewiseSplit]

theorem connector_maximal (S : ShortComplex (Cpx R))
    (s : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting)
    (h : MinimalComplex S.X₂) (i : ℤ) : MaximalImage ((connector S s).f i) := by
  rw [connector_f]
  exact maximalImage_precomp _ (maximalImage_comp (h _ _) _)

/-- Tensoring the actual split connector in the coefficient variable
gives the connector of the tensor short sequence, with the necessary
Koszul sign from the canonical shift isomorphism. -/
theorem connector_tensorLeft (K : Cpx R) (S : ShortComplex (Cpx R))
    (s : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting) :
    map (𝟙 K) (connector S s) ≫
      (CochainComplex.mapBifunctorShift₂Iso K S.X₁ (curriedTensor (ModuleCat R)) 1).hom =
      connector (S.map (leftFunctor K)) (splitLeft K S s) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  change i+j=n at hij
  rw [HomologicalComplex.comp_f, ← componentMap_actual, inclusion_componentMap_assoc,
    HomologicalComplex.id_f, id_tensorHom]
  rw [CochainComplex.ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ _ _ _ hij (j+1) (n+1) rfl rfl]
  simp only [shiftFunctorObjXIso, XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv,
    Functor.map_id, Category.id_comp, Category.comp_id, mul_one]
  rw [connector_f, connector_f]
  change _ = inclusion K S.X₃ i j n hij ≫
      componentMap (fun a => 𝟙 (K.X a)) (fun b => (s b).s) n ≫
      (tensor K S.X₂).d n (n+1) ≫
      componentMap (fun a => 𝟙 (K.X a)) (fun b => (s b).r) (n+1)
  rw [inclusion_componentMap_assoc, id_tensorHom, HomologicalComplex.mapBifunctor.d_eq]
  simp only [Preadditive.comp_add, Preadditive.add_comp,
    HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc]
  rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (show (up ℤ).Rel i (i+1) by simp)
      j (n+1) (show i+1+j=n+1 by omega),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ i (show (up ℤ).Rel j (j+1) by simp)
      (n+1) (show i+(j+1)=n+1 by omega)]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc,
    inclusion_componentMap, id_tensorHom]
  change i.negOnePow • (K.X i ◁ ((s j).s ≫ S.X₂.d j (j+1) ≫ (s (j+1)).r) ≫
      K.X i ◁ 𝟙 (S.X₁.X (j+1)) ≫ inclusion K S.X₁ i (j+1) (n+1) (by omega)) =
    ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (i,j) •
      (K.X i ◁ (s j).s ≫ (K.d i (i+1) ▷ S.X₂.X j) ≫
        K.X (i+1) ◁ (s j).r ≫ inclusion K S.X₁ (i+1) j (n+1) (by omega)) +
    ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (i,j) •
      (K.X i ◁ (s j).s ≫ K.X i ◁ S.X₂.d j (j+1) ≫
        K.X i ◁ (s (j+1)).r ≫ inclusion K S.X₁ i (j+1) (n+1) (by omega))
  have hcross : K.X i ◁ (s j).s ≫ (K.d i (i+1) ▷ S.X₂.X j) =
      (K.d i (i+1) ▷ S.X₃.X j) ≫ K.X (i+1) ◁ (s j).s :=
    whisker_exchange (K.d i (i+1)) (s j).s
  rw [reassoc_of% hcross]
  have hz : K.X (i+1) ◁ (s j).s ≫ K.X (i+1) ◁ (s j).r = 0 := by
    rw [← whiskerLeft_comp, (show (s j).s ≫ (s j).r=0 from (s j).s_r)]
    exact MonoidalPreadditive.whiskerLeft_zero
  rw [reassoc_of% hz]
  simp only [MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero, smul_zero, zero_add,
    whiskerLeft_id, Category.id_comp, whiskerLeft_comp, Category.assoc]
  have hid : K.X i ◁ (𝟙 (S.X₁.X (j+1))) = 𝟙 _ := whiskerLeft_id _ _
  rw [hid]
  have hid' : (𝟙 (K.X i ⊗ S.X₁.X (j+1))) ≫ inclusion K S.X₁ i (j+1) (n+1) (by omega) =
      inclusion K S.X₁ i (j+1) (n+1) (by omega) := Category.id_comp _
  rw [hid']
  rfl

/-- The chain connector induces the genuine connecting map in the long
exact homology sequence, after applying the native shift isomorphism. -/
theorem connector_homology (S : ShortComplex (Cpx R))
    (s : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting) (i : ℤ) :
    homologyMap (connector S s) i ≫ (shiftHomologyIso S.X₁ 1 i).hom =
      (HomologicalComplex.shortExact_of_degreewise_shortExact S
        (fun j => (s j).shortExact)).δ i (i+1) (by simp) := by
  let hs := HomologicalComplex.shortExact_of_degreewise_shortExact S
    (fun j => (s j).shortExact)
  let x := S.X₃.iCycles i
  let b := x ≫ (s i).s
  let a := b ≫ S.X₂.d i (i+1) ≫ (s (i+1)).r
  have hx : x ≫ S.X₃.d i (i+1)=0 := S.X₃.iCycles_d _ _
  have hb : b ≫ S.g.f i=x := by
    change x ≫ (s i).s ≫ S.g.f i = x
    have hg : (s i).s ≫ S.g.f i = 𝟙 _ := (s i).s_g
    rw [hg]
    change x ≫ 𝟙 (S.X₃.X i) = x
    simp
  have ha : a ≫ S.f.f (i+1)=b ≫ S.X₂.d i (i+1) := by
    change (b ≫ S.X₂.d i (i+1) ≫ (s (i+1)).r) ≫ S.f.f (i+1) = _
    have hf : (s (i+1)).r ≫ S.f.f (i+1) = 𝟙 _ - S.g.f (i+1) ≫ (s (i+1)).s :=
      (s (i+1)).r_f
    simp only [Category.assoc]
    rw [hf, Preadditive.comp_sub, Category.comp_id, ← S.g.comm_assoc]
    rw [Preadditive.comp_sub, ← Category.assoc b, hb, reassoc_of% hx]
    simp
  have hδ := hs.δ_eq i (i+1) (by simp) x hx b hb a ha (i+2) (by simp <;> omega)
  have ha' : S.X₃.iCycles i ≫ (connector S s).f i = a := by
    rw [connector_f]
    simp only [a,b,x,Category.assoc]
  have hcycle : a ≫ (S.X₁⟦(1:ℤ)⟧).d i (i+1)=0 := by
    rw [← ha', Category.assoc, (connector S s).comm, S.X₃.iCycles_d_assoc, zero_comp]
  have he : cyclesMap (connector S s) i =
      (S.X₁⟦(1:ℤ)⟧).liftCycles a (i+1) (by simp) hcycle := by
    apply (cancel_mono ((S.X₁⟦(1:ℤ)⟧).iCycles i)).1
    rw [cyclesMap_i, liftCycles_i, ha']
  apply (cancel_epi (S.X₃.homologyπ i)).1
  rw [homologyπ_naturality_assoc, he]
  have hshift := CochainComplex.liftCycles_shift_homologyπ S.X₁ (n:=1) (i:=i)
    a (i+1) (by simp) hcycle (i+1) (by omega) (i+2) (by simp <;> omega)
  rw [reassoc_of% hshift]
  simp only [shiftFunctorObjXIso, XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  have hh : ((HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) 0).shiftIso 1 i
      (i+1) (by omega)).inv.app S.X₁ ≫ (shiftHomologyIso S.X₁ 1 i).hom = 𝟙 _ :=
    (shiftHomologyIso S.X₁ 1 i).inv_hom_id
  rw [hh]
  change _ ≫ _ ≫ 𝟙 (S.X₁.homology (i+1)) = _
  rw [Category.comp_id]
  have haq : a ≫ 𝟙 (S.X₁.X (i+1)) = a := Category.comp_id _
  simp only [haq]
  have hx' : S.X₃.liftCycles x (i+1) (by simp) hx = 𝟙 _ := by
    apply (cancel_mono (S.X₃.iCycles i)).1
    rw [liftCycles_i, Category.id_comp]
  rw [hx', Category.id_comp] at hδ
  exact hδ.symm

end TruthMines.Core.RingTheory.LocalHomological.Codepth
