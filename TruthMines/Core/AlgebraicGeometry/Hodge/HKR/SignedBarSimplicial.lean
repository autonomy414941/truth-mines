module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.SimplicialObject.II
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Fin.Basic

/-!
# The two-sided simplicial bar of a commutative algebra

Use the finite coproducts of the given algebra, not a separate tensor model.
The opposite interval cut induces every simplicial operator. Its endpoint
maps make this an actual simplicial module over the enveloping algebra.
The extra degeneracy inserts an initial unit and contracts the augmented
complex after forgetting the envelope action.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe u

/-- The bar uses the underlying finite indices of Mathlib's
Gabriel–Zisman interval dual, universe-lifted for algebra coproducts. -/
abbrev cutIndexFunctor : SimplexCategoryᵒᵖ ⥤ Type u :=
  SimplexCategory.II.leftOp ⋙ forget SimplexCategory ⋙ uliftFunctor.{u, 0}

def firstIndex (X : SimplexCategoryᵒᵖ) : cutIndexFunctor.{u}.obj X := ⟨0⟩
def lastIndex (X : SimplexCategoryᵒᵖ) : cutIndexFunctor.{u}.obj X := ⟨Fin.last (X.unop.len + 1)⟩

theorem cutIndexFunctor_first {X Y : SimplexCategoryᵒᵖ} (f : X ⟶ Y) :
    cutIndexFunctor.{u}.map f (firstIndex X) = firstIndex Y :=
  congrArg ULift.up (SimplexCategory.II.map'_zero f.unop.toOrderHom)

theorem cutIndexFunctor_last {X Y : SimplexCategoryᵒᵖ} (f : X ⟶ Y) :
    cutIndexFunctor.{u}.map f (lastIndex X) = lastIndex Y :=
  congrArg ULift.up (SimplexCategory.II.map'_last f.unop.toOrderHom)

variable {k : Type u} [CommRing k] (B : CommAlgCat.{u} k)

/-- The two-sided simplicial bar algebra, using actual algebra coproducts. -/
def barAlgebra : SimplexCategoryᵒᵖ ⥤ CommAlgCat.{u} k :=
  cutIndexFunctor.{u} ⋙ sigmaConst.obj B

/-- Inclusion of one bar factor. -/
def barFactor (X : SimplexCategoryᵒᵖ) (i : cutIndexFunctor.{u}.obj X) :
    B ⟶ (barAlgebra B).obj X :=
  Limits.Sigma.ι (fun _ : cutIndexFunctor.{u}.obj X => B) i

theorem barFactor_map {X Y : SimplexCategoryᵒᵖ} (f : X ⟶ Y) (i : cutIndexFunctor.{u}.obj X) :
    barFactor B X i ≫ (barAlgebra B).map f = barFactor B Y (cutIndexFunctor.{u}.map f i) := by
  change Limits.Sigma.ι (fun _ : cutIndexFunctor.{u}.obj X => B) i ≫
    Limits.Sigma.map' (f := fun _ : cutIndexFunctor.{u}.obj Y => B)
      (g := fun _ : cutIndexFunctor.{u}.obj X => B)
      (cutIndexFunctor.{u}.map f) (fun _ => 𝟙 B) = _
  simp only [barFactor, Limits.Sigma.ι_comp_map', Category.id_comp]



/-- The actual enveloping algebra maps to the two extreme factors. -/
def endpointApp (X : SimplexCategoryᵒᵖ) :
    (CommAlgCat.binaryCofan B B).pt ⟶ (barAlgebra B).obj X :=
  (CommAlgCat.binaryCofanIsColimit B B).desc
    (BinaryCofan.mk (barFactor B X (firstIndex X)) (barFactor B X (lastIndex X)))

@[simp, reassoc (attr := simp)]
theorem endpointApp_inl (X : SimplexCategoryᵒᵖ) :
    (CommAlgCat.binaryCofan B B).inl ≫ endpointApp B X = barFactor B X (firstIndex X) :=
  (CommAlgCat.binaryCofanIsColimit B B).fac _ ⟨WalkingPair.left⟩

@[simp, reassoc (attr := simp)]
theorem endpointApp_inr (X : SimplexCategoryᵒᵖ) :
    (CommAlgCat.binaryCofan B B).inr ≫ endpointApp B X = barFactor B X (lastIndex X) :=
  (CommAlgCat.binaryCofanIsColimit B B).fac _ ⟨WalkingPair.right⟩

/-- All simplicial maps preserve the envelope action. -/
def barEndpoints : (Functor.const SimplexCategoryᵒᵖ).obj (CommAlgCat.binaryCofan B B).pt ⟶
    barAlgebra B where
  app X := endpointApp B X
  naturality X Y f := by
    change 𝟙 _ ≫ endpointApp B Y = endpointApp B X ≫ (barAlgebra B).map f
    rw [Category.id_comp]
    apply (CommAlgCat.binaryCofanIsColimit B B).hom_ext
    rintro ⟨i⟩
    cases i
    · change (CommAlgCat.binaryCofan B B).inl ≫ endpointApp B Y =
        (CommAlgCat.binaryCofan B B).inl ≫ endpointApp B X ≫ (barAlgebra B).map f
      simp only [endpointApp_inl, endpointApp_inl_assoc, barFactor_map, cutIndexFunctor_first]
    · change (CommAlgCat.binaryCofan B B).inr ≫ endpointApp B Y =
        (CommAlgCat.binaryCofan B B).inr ≫ endpointApp B X ≫ (barAlgebra B).map f
      simp only [endpointApp_inr, endpointApp_inr_assoc, barFactor_map, cutIndexFunctor_last]



/-- Collapse all factors of a bar level by multiplication. -/
def augmentationApp (X : SimplexCategoryᵒᵖ) : (barAlgebra B).obj X ⟶ B :=
  Limits.Sigma.desc (fun _ : cutIndexFunctor.{u}.obj X => 𝟙 B)

@[simp, reassoc (attr := simp)]
theorem barFactor_augmentation (X : SimplexCategoryᵒᵖ) (i : cutIndexFunctor.{u}.obj X) :
    barFactor B X i ≫ augmentationApp B X = 𝟙 B :=
  Limits.Sigma.ι_comp_desc _ i

/-- The augmentation is the canonical simplicial fold. -/
def augmentation : barAlgebra B ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B where
  app X := augmentationApp B X
  naturality X Y f := by
    change (barAlgebra B).map f ≫ augmentationApp B Y = augmentationApp B X ≫ 𝟙 B
    rw [Category.comp_id]
    apply Limits.Sigma.hom_ext _ _
    intro i
    change barFactor B X i ≫ (barAlgebra B).map f ≫ augmentationApp B Y =
      barFactor B X i ≫ augmentationApp B X
    rw [← Category.assoc, barFactor_map, barFactor_augmentation, barFactor_augmentation]

/-- Multiplication in the diagonal algebra, expressed as the binary fold. -/
def diagonalMap : (CommAlgCat.binaryCofan B B).pt ⟶ B :=
  (CommAlgCat.binaryCofanIsColimit B B).desc (BinaryCofan.mk (𝟙 B) (𝟙 B))

@[simp]
theorem diagonalMap_inl : (CommAlgCat.binaryCofan B B).inl ≫ diagonalMap B = 𝟙 B :=
  (CommAlgCat.binaryCofanIsColimit B B).fac _ ⟨WalkingPair.left⟩

@[simp]
theorem diagonalMap_inr : (CommAlgCat.binaryCofan B B).inr ≫ diagonalMap B = 𝟙 B :=
  (CommAlgCat.binaryCofanIsColimit B B).fac _ ⟨WalkingPair.right⟩

theorem endpoint_augmentation (X : SimplexCategoryᵒᵖ) :
    endpointApp B X ≫ augmentationApp B X = diagonalMap B := by
  apply (CommAlgCat.binaryCofanIsColimit B B).hom_ext
  rintro ⟨i⟩
  cases i
  · change (CommAlgCat.binaryCofan B B).inl ≫ endpointApp B X ≫ augmentationApp B X =
      (CommAlgCat.binaryCofan B B).inl ≫ diagonalMap B
    simp only [endpointApp_inl_assoc, barFactor_augmentation, diagonalMap_inl]
  · change (CommAlgCat.binaryCofan B B).inr ≫ endpointApp B X ≫ augmentationApp B X =
      (CommAlgCat.binaryCofan B B).inr ≫ diagonalMap B
    simp only [endpointApp_inr_assoc, barFactor_augmentation, diagonalMap_inr]

/-- The bar with its endpoint action is a simplicial algebra under the envelope. -/
def barUnder : SimplexCategoryᵒᵖ ⥤ Under (CommAlgCat.binaryCofan B B).pt where
  obj X := Under.mk (endpointApp B X)
  map f := Under.homMk ((barAlgebra B).map f) (by
    have h := (barEndpoints B).naturality f
    change 𝟙 _ ≫ endpointApp B _ = endpointApp B _ ≫ _ at h
    rw [Category.id_comp] at h
    exact h.symm)
  map_id X := (Under.forget _).map_injective ((barAlgebra B).map_id X)
  map_comp f g := (Under.forget _).map_injective ((barAlgebra B).map_comp f g)



/-- Augmentation as a morphism of algebras under the envelope. -/
def augmentationUnder : barUnder B ⟶
    (Functor.const SimplexCategoryᵒᵖ).obj (Under.mk (diagonalMap B)) where
  app X := Under.homMk (augmentationApp B X) (endpoint_augmentation B X)
  naturality X Y f := by
    apply (Under.forget (CommAlgCat.binaryCofan B B).pt).map_injective
    exact (augmentation B).naturality f

/-- The envelope as a ring. -/
abbrev envelopeRing : CommRingCat :=
  (forget₂ (CommAlgCat k) CommRingCat).obj (CommAlgCat.binaryCofan B B).pt

/-- Underlying module of an algebra under a fixed commutative ground algebra. -/
def underModuleFunctor {k : Type u} [CommRing k] (C : CommAlgCat.{u} k) :
    Under C ⥤ ModuleCat.{u} C :=
  Under.post (forget₂ (CommAlgCat k) CommRingCat) ⋙
    (commAlgCatEquivUnder ((forget₂ (CommAlgCat k) CommRingCat).obj C)).inverse ⋙
    forget₂ (CommAlgCat C) (AlgCat C) ⋙ forget₂ (AlgCat C) (ModuleCat.{u} C)

abbrev envelopeModuleFunctor :
    Under (CommAlgCat.binaryCofan B B).pt ⥤ ModuleCat.{u} (envelopeRing B) :=
  underModuleFunctor (CommAlgCat.binaryCofan B B).pt

/-- The augmented bar as a simplicial module over the actual enveloping algebra. -/
def barBimoduleAugmented : SimplicialObject.Augmented (ModuleCat.{u} (envelopeRing B)) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
      (envelopeModuleFunctor B)).obj
    ⟨barUnder B, Under.mk (diagonalMap B), augmentationUnder B⟩



open scoped Simplicial

/-- The face formula of the interval dual, in the value form used
to compare individual bar tensor factors. -/
theorem cut_delta_val (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 3)) :
    (SimplexCategory.II.map' (SimplexCategory.δ i).toOrderHom j).val =
      if j.val ≤ i.val then j.val else j.val - 1 := by
  change (SimplexCategory.II.map' i.succAboveOrderEmb.toOrderHom j).val = _
  rw [SimplexCategory.II.map'_succAboveOrderEmb]
  split
  · rename_i h
    rw [Fin.predAbove_of_le_castSucc i j h]
    rfl
  · rename_i h
    rw [Fin.predAbove_of_castSucc_lt i j (Nat.lt_of_not_ge h)]
    rfl

/-- The degeneracy formula of the interval dual, in the value form used
by the initial-unit contraction. -/
theorem cut_sigma_val (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (SimplexCategory.II.map' (SimplexCategory.σ i).toOrderHom j).val =
      if j.val ≤ i.val then j.val else j.val + 1 := by
  have h : SimplexCategory.II.map' (SimplexCategory.σ i).toOrderHom j =
      i.succ.castSucc.succAbove j :=
    SimplexCategory.II.map'_predAbove i j
  rw [h]
  split
  · rename_i h₁
    rw [Fin.succAbove_of_castSucc_lt _ _ (by exact Nat.lt_succ_of_le h₁)]
    rfl
  · rename_i h₁
    rw [Fin.succAbove_of_le_castSucc _ _ (by exact Nat.succ_le_of_lt (Nat.lt_of_not_ge h₁))]
    rfl

theorem cut_delta_shift_zero (n : ℕ) (j : Fin (n + 2)) :
    SimplexCategory.II.map' (SimplexCategory.δ (n := n) 0).toOrderHom j.succ = j := by
  apply Fin.ext
  rw [cut_delta_val]
  change (if j.val + 1 ≤ 0 then j.val + 1 else j.val + 1 - 1) = j.val
  split <;> omega

theorem cut_delta_shift_one (j : Fin 2) :
    SimplexCategory.II.map' (SimplexCategory.δ (n := 0) 1).toOrderHom j.succ = (1 : Fin 2) := by
  apply Fin.ext
  rw [cut_delta_val]
  change (if j.val + 1 ≤ 1 then j.val + 1 else j.val + 1 - 1) = 1
  have hj := j.isLt
  split <;> omega

theorem cut_delta_shift_succ (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 3)) :
    SimplexCategory.II.map' (SimplexCategory.δ i.succ).toOrderHom j.succ =
      (SimplexCategory.II.map' (SimplexCategory.δ i).toOrderHom j).succ := by
  apply Fin.ext
  rw [cut_delta_val]
  simp only [Fin.val_succ, cut_delta_val]
  split <;> split <;> omega

theorem cut_sigma_shift_succ (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    SimplexCategory.II.map' (SimplexCategory.σ i.succ).toOrderHom j.succ =
      (SimplexCategory.II.map' (SimplexCategory.σ i).toOrderHom j).succ := by
  apply Fin.ext
  rw [cut_sigma_val]
  simp only [Fin.val_succ, cut_sigma_val]
  split <;> split <;> omega



def barAlgebraAugmented : SimplicialObject.Augmented (CommAlgCat.{u} k) :=
  ⟨barAlgebra B, B, augmentation B⟩

/-- Shift every old factor one slot to the right, inserting the unit first. -/
def shiftIndex (n : ℕ) :
    cutIndexFunctor.{u}.obj (op ⦋n⦌) ⟶ cutIndexFunctor.{u}.obj (op ⦋n + 1⦌) :=
  ↾fun j => ⟨j.down.succ⟩

def barShift (n : ℕ) :
    (barAlgebra B).obj (op ⦋n⦌) ⟶ (barAlgebra B).obj (op ⦋n + 1⦌) :=
  (sigmaConst.obj B).map (shiftIndex n)

theorem barFactor_shift (n : ℕ) (j : cutIndexFunctor.{u}.obj (op ⦋n⦌)) :
    barFactor B (op ⦋n⦌) j ≫ barShift B n =
      barFactor B (op ⦋n + 1⦌) (shiftIndex n j) := by
  change Limits.Sigma.ι (fun _ : cutIndexFunctor.{u}.obj (op ⦋n⦌) => B) j ≫
    Limits.Sigma.map' (f := fun _ : cutIndexFunctor.{u}.obj (op ⦋n + 1⦌) => B)
      (g := fun _ : cutIndexFunctor.{u}.obj (op ⦋n⦌) => B)
      (shiftIndex n) (fun _ => 𝟙 B) = _
  simp only [barFactor, Limits.Sigma.ι_comp_map', Category.id_comp]

/-- The algebra augmentation has the extra degeneracy of the unnormalized bar.
It inserts the unit at the initial end, so need not be envelope-linear. -/
def barAlgebraExtra : SimplicialObject.Augmented.ExtraDegeneracy (barAlgebraAugmented B) where
  s' := barFactor B (op ⦋0⦌) (lastIndex (op ⦋0⦌))
  s n := barShift B n
  s'_comp_ε := barFactor_augmentation _ _ _
  s₀_comp_δ₁ := by
    change barShift B 0 ≫ (barAlgebra B).map (SimplexCategory.δ (n := 0) 1).op =
      augmentationApp B (op ⦋0⦌) ≫ barFactor B (op ⦋0⦌) (lastIndex (op ⦋0⦌))
    apply Limits.Sigma.hom_ext _ _
    intro j
    change barFactor B _ j ≫ _ = barFactor B _ j ≫ _
    rw [← Category.assoc, barFactor_shift, barFactor_map, ← Category.assoc,
      barFactor_augmentation, Category.id_comp]
    exact congrArg (fun x => barFactor B (op ⦋0⦌) ⟨x⟩) (cut_delta_shift_one j.down)
  s_comp_δ₀ n := by
    change barShift B n ≫ (barAlgebra B).map (SimplexCategory.δ (n := n) 0).op = 𝟙 _
    apply Limits.Sigma.hom_ext _ _
    intro j
    change barFactor B _ j ≫ _ = barFactor B _ j ≫ _
    rw [← Category.assoc, barFactor_shift, barFactor_map, Category.comp_id]
    exact congrArg (fun x => barFactor B (op ⦋n⦌) ⟨x⟩) (cut_delta_shift_zero n j.down)
  s_comp_δ n i := by
    change barShift B (n + 1) ≫ (barAlgebra B).map (SimplexCategory.δ i.succ).op =
      (barAlgebra B).map (SimplexCategory.δ i).op ≫ barShift B n
    apply Limits.Sigma.hom_ext _ _
    intro j
    change barFactor B _ j ≫ _ = barFactor B _ j ≫ _
    rw [← Category.assoc, barFactor_shift, barFactor_map, ← Category.assoc, barFactor_map,
      barFactor_shift]
    exact congrArg (fun x => barFactor B (op ⦋n + 1⦌) ⟨x⟩) (cut_delta_shift_succ n i j.down)
  s_comp_σ n i := by
    change barShift B n ≫ (barAlgebra B).map (SimplexCategory.σ i.succ).op =
      (barAlgebra B).map (SimplexCategory.σ i).op ≫ barShift B (n + 1)
    apply Limits.Sigma.hom_ext _ _
    intro j
    change barFactor B _ j ≫ _ = barFactor B _ j ≫ _
    rw [← Category.assoc, barFactor_shift, barFactor_map, ← Category.assoc, barFactor_map,
      barFactor_shift]
    exact congrArg (fun x => barFactor B (op ⦋n + 2⦌) ⟨x⟩) (cut_sigma_shift_succ n i j.down)



abbrev algebraForgetAdd : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u} :=
  forget₂ (CommAlgCat k) (AlgCat k) ⋙
    forget₂ (AlgCat k) (ModuleCat.{u} k) ⋙
      forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}

abbrev envelopeForgetAdd : ModuleCat.{u} (envelopeRing B) ⥤ AddCommGrpCat.{u} :=
  forget₂ (ModuleCat.{u} (envelopeRing B)) AddCommGrpCat.{u}

abbrev barBimoduleForgetAugmented : SimplicialObject.Augmented (AddCommGrpCat.{u}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    (envelopeForgetAdd B)).obj (barBimoduleAugmented B)

abbrev barAlgebraForgetAugmented : SimplicialObject.Augmented (AddCommGrpCat.{u}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    (algebraForgetAdd (k := k))).obj (barAlgebraAugmented B)

/-- Both forgetful constructions are the same on underlying additive groups. -/
def barForgetAugmentedIso : barBimoduleForgetAugmented B ≅ barAlgebraForgetAugmented B :=
  Iso.refl _

def barForgetExtra : SimplicialObject.Augmented.ExtraDegeneracy (barBimoduleForgetAugmented B) :=
  SimplicialObject.Augmented.ExtraDegeneracy.ofIso (barForgetAugmentedIso B).symm
    ((barAlgebraExtra B).map (algebraForgetAdd (k := k)))

/-- The exactness witness is a genuine contraction of the forgotten signed complex. -/
def barForgetContraction := (barForgetExtra B).homotopyEquiv

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.SignedBar
