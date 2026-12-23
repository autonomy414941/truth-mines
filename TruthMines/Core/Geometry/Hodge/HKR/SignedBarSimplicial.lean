module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Hom.Basic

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

namespace TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar

variable {l m n : ℕ}

/-- Dualize a simplex map to a map on the two-ended interval. -/
def positions (f : Fin (m + 1) →o Fin (n + 1)) (j : Fin (n + 2)) :
    Finset (Fin (m + 2)) :=
  insert (Fin.last (m + 1))
    ((Finset.univ.filter (fun i => j.val ≤ (f i).val)).image Fin.castSucc)

def cut (f : Fin (m + 1) →o Fin (n + 1)) (j : Fin (n + 2)) : Fin (m + 2) :=
  (positions f j).min' ⟨Fin.last (m + 1), Finset.mem_insert_self _ _⟩

theorem cut_mem (f : Fin (m + 1) →o Fin (n + 1)) (j : Fin (n + 2)) :
    cut f j ∈ positions f j :=
  Finset.min'_mem _ _

/-- Every nonterminal cut is exactly detected by the original simplex map. -/
theorem cut_le_test (f : Fin (m + 1) →o Fin (n + 1)) (j : Fin (n + 2)) (i : Fin (m + 1)) :
    cut f j ≤ i.castSucc ↔ j.val ≤ (f i).val := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp (cut_mem f j) with e | he
    · rw [e] at h
      exact False.elim ((not_le_of_gt i.castSucc_lt_last) h)
    · rcases Finset.mem_image.mp he with ⟨k, hk, e⟩
      have hk₀ := (Finset.mem_filter.mp hk).2
      have hki : k.castSucc ≤ i.castSucc := by rw [e]; exact h
      change k.val ≤ i.val at hki
      exact le_trans hk₀ (f.monotone hki)
  · intro h
    apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, by simp [h], rfl⟩)

theorem le_of_tests {a b : Fin (m + 2)}
    (h : ∀ i : Fin (m + 1), b ≤ i.castSucc → a ≤ i.castSucc) : a ≤ b := by
  by_cases hb : b.val < m + 1
  · let i : Fin (m + 1) := ⟨b.val, hb⟩
    have e : i.castSucc = b := Fin.ext rfl
    have hb' : b ≤ i.castSucc := by rw [e]
    simpa only [e] using h i hb'
  · change a.val ≤ b.val
    have ha := a.isLt
    omega

theorem eq_of_tests {a b : Fin (m + 2)}
    (h : ∀ i : Fin (m + 1), a ≤ i.castSucc ↔ b ≤ i.castSucc) : a = b :=
  le_antisymm (le_of_tests fun i => (h i).mpr) (le_of_tests fun i => (h i).mp)

/-- Composition of cuts reverses the composition of the simplex maps. -/
theorem cut_comp (f : Fin (m + 1) →o Fin (n + 1)) (g : Fin (l + 1) →o Fin (m + 1))
    (j : Fin (n + 2)) :
    cut (f.comp g) j = cut g (cut f j) := by
  apply eq_of_tests
  intro i
  rw [cut_le_test (f.comp g) j i, cut_le_test g (cut f j) i]
  exact (cut_le_test f j (g i)).symm

theorem cut_id (j : Fin (n + 2)) : cut (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) j = j := by
  apply eq_of_tests
  intro i
  rw [cut_le_test]
  rfl

theorem cut_first (f : Fin (m + 1) →o Fin (n + 1)) : cut f 0 = 0 := by
  apply le_antisymm
  · change cut f 0 ≤ (0 : Fin (m + 1)).castSucc
    exact (cut_le_test f 0 0).mpr (Nat.zero_le _)
  · exact Fin.zero_le _

theorem cut_last (f : Fin (m + 1) →o Fin (n + 1)) :
    cut f (Fin.last (n + 1)) = Fin.last (m + 1) := by
  apply eq_of_tests
  intro i
  rw [cut_le_test]
  constructor
  · intro h
    change n + 1 ≤ (f i).val at h
    exact False.elim ((Nat.not_le_of_gt (f i).isLt) h)
  · intro h
    exact False.elim ((not_le_of_gt i.castSucc_lt_last) h)




open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe u

/-- The opposite simplex acts on its two-ended interval. -/
def cutIndexFunctor : SimplexCategoryᵒᵖ ⥤ Type u where
  obj X := ULift.{u} (Fin (X.unop.len + 2))
  map f := ↾fun x => ⟨cut f.unop.toOrderHom x.down⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    change ULift.up (cut OrderHom.id x.down) = x
    rw [cut_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change ULift.up (cut (f.unop.toOrderHom.comp g.unop.toOrderHom) x.down) =
      ULift.up (cut g.unop.toOrderHom (cut f.unop.toOrderHom x.down))
    rw [cut_comp]

def firstIndex (X : SimplexCategoryᵒᵖ) : cutIndexFunctor.{u}.obj X := ⟨0⟩
def lastIndex (X : SimplexCategoryᵒᵖ) : cutIndexFunctor.{u}.obj X := ⟨Fin.last (X.unop.len + 1)⟩

theorem cutIndexFunctor_first {X Y : SimplexCategoryᵒᵖ} (f : X ⟶ Y) :
    cutIndexFunctor.{u}.map f (firstIndex X) = firstIndex Y :=
  congrArg ULift.up (cut_first f.unop.toOrderHom)

theorem cutIndexFunctor_last {X Y : SimplexCategoryᵒᵖ} (f : X ⟶ Y) :
    cutIndexFunctor.{u}.map f (lastIndex X) = lastIndex Y :=
  congrArg ULift.up (cut_last f.unop.toOrderHom)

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

theorem delta_val (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 1)) :
    ((SimplexCategory.δ i).toOrderHom a).val =
      if i.val ≤ a.val then a.val + 1 else a.val := by
  change (i.succAbove a).val = _
  split
  · rename_i h
    rw [Fin.succAbove_of_le_castSucc i a h]
    rfl
  · rename_i h
    rw [Fin.succAbove_of_castSucc_lt i a (Nat.lt_of_not_ge h)]
    rfl

theorem sigma_val (n : ℕ) (i : Fin (n + 1)) (a : Fin (n + 2)) :
    ((SimplexCategory.σ i).toOrderHom a).val =
      if a.val ≤ i.val then a.val else a.val - 1 := by
  change (i.predAbove a).val = _
  split
  · rename_i h
    rw [Fin.predAbove_of_le_castSucc i a h]
    rfl
  · rename_i h
    rw [Fin.predAbove_of_castSucc_lt i a (Nat.lt_of_not_ge h)]
    rfl

theorem cut_delta_val (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 3)) :
    (cut (SimplexCategory.δ i).toOrderHom j).val =
      if j.val ≤ i.val then j.val else j.val - 1 := by
  let x : Fin (n + 2) := ⟨if j.val ≤ i.val then j.val else j.val - 1, by
    have hi := i.isLt
    have hj := j.isLt
    split <;> omega⟩
  have hx : cut (SimplexCategory.δ i).toOrderHom j = x := by
    apply eq_of_tests
    intro a
    rw [cut_le_test]
    change j.val ≤ ((SimplexCategory.δ i).toOrderHom a).val ↔
      (if j.val ≤ i.val then j.val else j.val - 1) ≤ a.val
    rw [delta_val]
    split <;> split <;> omega
  exact congrArg Fin.val hx

theorem cut_sigma_val (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (cut (SimplexCategory.σ i).toOrderHom j).val =
      if j.val ≤ i.val then j.val else j.val + 1 := by
  let x : Fin (n + 3) := ⟨if j.val ≤ i.val then j.val else j.val + 1, by
    have hi := i.isLt
    have hj := j.isLt
    split <;> omega⟩
  have hx : cut (SimplexCategory.σ i).toOrderHom j = x := by
    apply eq_of_tests
    intro a
    rw [cut_le_test]
    change j.val ≤ ((SimplexCategory.σ i).toOrderHom a).val ↔
      (if j.val ≤ i.val then j.val else j.val + 1) ≤ a.val
    rw [sigma_val]
    split <;> split <;> omega
  exact congrArg Fin.val hx

theorem cut_delta_shift_zero (n : ℕ) (j : Fin (n + 2)) :
    cut (SimplexCategory.δ (n := n) 0).toOrderHom j.succ = j := by
  apply Fin.ext
  rw [cut_delta_val]
  change (if j.val + 1 ≤ 0 then j.val + 1 else j.val + 1 - 1) = j.val
  split <;> omega

theorem cut_delta_shift_one (j : Fin 2) :
    cut (SimplexCategory.δ (n := 0) 1).toOrderHom j.succ = (1 : Fin 2) := by
  apply Fin.ext
  rw [cut_delta_val]
  change (if j.val + 1 ≤ 1 then j.val + 1 else j.val + 1 - 1) = 1
  have hj := j.isLt
  split <;> omega

theorem cut_delta_shift_succ (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 3)) :
    cut (SimplexCategory.δ i.succ).toOrderHom j.succ =
      (cut (SimplexCategory.δ i).toOrderHom j).succ := by
  apply Fin.ext
  rw [cut_delta_val]
  simp only [Fin.val_succ, cut_delta_val]
  split <;> split <;> omega

theorem cut_sigma_shift_succ (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    cut (SimplexCategory.σ i.succ).toOrderHom j.succ =
      (cut (SimplexCategory.σ i).toOrderHom j).succ := by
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

end TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar
