module

public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousH1Limit
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The countable derived inverse limit

For a sequence of modules with transition maps q, the first derived
inverse limit is the cokernel of the usual difference map on the full
countable product. The kernel is the existing module of compatible
sequences. The Mittag-Leffler vanishing theorem is proved by applying
the actual functorial eventual-range theorem to affine difference
equations; no surjectivity of the original transitions is assumed.

Reference: Neukirch--Schmidt--Wingberg, *Cohomology of Number Fields*,
2.7 (inverse limits of coefficient modules).
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory Opposite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [CommRing k]
variable (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module k (M n)]
variable (q : ∀ n, M (n+1) →ₗ[k] M n)

/-- The standard difference map x_n - q_n(x_{n+1}) on the countable
product of a tower. -/
def sequenceDifference : (∀ n, M n) →ₗ[k] (∀ n, M n) :=
  LinearMap.id - LinearMap.pi (fun n => (q n).comp (LinearMap.proj (n+1)))

@[simp] theorem sequenceDifference_apply (x : ∀ n, M n) (n : ℕ) :
    sequenceDifference M q x n = x n - q n (x (n+1)) := rfl

theorem sequenceDifference_ker :
    (sequenceDifference M q).ker = compatibleSequences M q := by
  ext x
  change (sequenceDifference M q x = 0) ↔ ∀ n, q n (x (n+1)) = x n
  constructor
  · intro hx n
    exact (sub_eq_zero.mp (congrFun hx n)).symm
  · intro hx
    funext n
    exact sub_eq_zero.mpr (hx n).symm

/-- The usual countable model of the first derived inverse limit. -/
abbrev sequenceLimOne := (∀ n, M n) ⧸ (sequenceDifference M q).range

theorem sequenceDifference_surjective (hq : ∀ n, Function.Surjective (q n)) :
    Function.Surjective (sequenceDifference M q) := by
  intro y
  let lift (n : ℕ) (a : M n) : M (n+1) := Classical.choose (hq n a)
  have hlift (n : ℕ) (a : M n) : q n (lift n a) = a :=
    Classical.choose_spec (hq n a)
  let x : ∀ n, M n := Nat.rec 0 (fun n a => lift n (a - y n))
  refine ⟨x,funext fun n => ?_⟩
  rw [sequenceDifference_apply]
  change x n - q n (lift n (x n - y n)) = y n
  rw [hlift]
  abel

/-- The actual countable diagram of modules. -/
def linearSequenceFunctor : ℕᵒᵖ ⥤ ModuleCat k :=
  Functor.ofOpSequence (X := fun n => ModuleCat.of k (M n))
    (fun n => ModuleCat.ofHom (q n))

/-- The corresponding diagram of sets, used for the existing
Mathlib Mittag-Leffler and eventual-range interface. -/
abbrev sequenceTypeFunctor : ℕᵒᵖ ⥤ Type :=
  linearSequenceFunctor M q ⋙ forget (ModuleCat k)

/-- Replace each transition by the affine map a ↦ y_n + q_n(a). -/
def affineSequenceFunctor (y : ∀ n, M n) : ℕᵒᵖ ⥤ Type :=
  Functor.ofOpSequence (X := M) (fun n => ↾(fun a => y n + q n a))

/-- The map of the linear tower with its actual endpoint module types. -/
def linearSequenceMap {i j : ℕᵒᵖ} (f : i ⟶ j) : M i.unop →ₗ[k] M j.unop :=
  ((linearSequenceFunctor M q).map f).hom

/-- The map of the affine tower with its actual endpoint types. -/
def affineSequenceMap (y : ∀ n, M n) {i j : ℕᵒᵖ} (f : i ⟶ j) :
    M i.unop → M j.unop := (affineSequenceFunctor M q y).map f

@[simp] theorem linearSequenceMap_id (i : ℕᵒᵖ) (a : M i.unop) :
    linearSequenceMap M q (𝟙 i) a = a := by
  exact congrArg (fun f : (linearSequenceFunctor M q).obj i ⟶
    (linearSequenceFunctor M q).obj i => f a) ((linearSequenceFunctor M q).map_id i)

@[simp] theorem affineSequenceMap_id (y : ∀ n, M n) (i : ℕᵒᵖ) (a : M i.unop) :
    affineSequenceMap M q y (𝟙 i) a = a := by
  exact congrArg (fun f : (affineSequenceFunctor M q y).obj i ⟶
    (affineSequenceFunctor M q y).obj i => f a) ((affineSequenceFunctor M q y).map_id i)

theorem linearSequenceMap_comp (i j t : ℕᵒᵖ) (f : i ⟶ j) (g : j ⟶ t) (a : M i.unop) :
    linearSequenceMap M q (f ≫ g) a = linearSequenceMap M q g (linearSequenceMap M q f a) := by
  unfold linearSequenceMap
  rw [Functor.map_comp]
  rfl

theorem affineSequenceMap_comp (y : ∀ n, M n) (i j t : ℕᵒᵖ)
    (f : i ⟶ j) (g : j ⟶ t) (a : M i.unop) :
    affineSequenceMap M q y (f ≫ g) a = affineSequenceMap M q y g (affineSequenceMap M q y f a) := by
  unfold affineSequenceMap
  rw [Functor.map_comp]
  rfl

@[simp] theorem linearSequenceFunctor_succ (n : ℕ) (a : M (n+1)) :
    linearSequenceMap M q (homOfLE (Nat.le_succ n)).op a = q n a := by
  change ((Functor.ofOpSequence (X := fun n => ModuleCat.of k (M n))
    (fun n => ModuleCat.ofHom (q n))).map (homOfLE (Nat.le_succ n)).op).hom a = _
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  rfl

@[simp] theorem affineSequenceFunctor_succ (y : ∀ n, M n) (n : ℕ) (a : M (n+1)) :
    affineSequenceMap M q y (homOfLE (Nat.le_succ n)).op a = y n + q n a := by
  change (Functor.ofOpSequence (X := M) (fun n => ↾(fun a => y n + q n a))).map
    (homOfLE (Nat.le_succ n)).op a = _
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  rfl

/-- Differences of parallel affine lifts are transported by the
corresponding linear transition at every pair of indices. -/
theorem affineSequenceFunctor_map_sub (y : ∀ n, M n) {n m : ℕ} (h : n ≤ m)
    (a b : M m) :
    affineSequenceMap M q y (homOfLE h).op a -
      affineSequenceMap M q y (homOfLE h).op b =
        linearSequenceMap M q (homOfLE h).op (a - b) := by
  induction m, h using Nat.le_induction with
  | base =>
      have he : (homOfLE (le_refl n)).op = 𝟙 (op n) := Subsingleton.elim _ _
      rw [he, affineSequenceMap_id, affineSequenceMap_id, linearSequenceMap_id]
  | succ m h ih =>
      have he : (homOfLE (Nat.le_succ_of_le h)).op =
          (homOfLE (Nat.le_succ m)).op ≫ (homOfLE h).op := Subsingleton.elim _ _
      rw [he, affineSequenceMap_comp, affineSequenceMap_comp, linearSequenceMap_comp, ih,
        affineSequenceFunctor_succ, affineSequenceFunctor_succ, linearSequenceFunctor_succ]
      rw [show y m + q m a - (y m + q m b) = q m (a-b) from by rw [map_sub]; abel]

/-- The same identity at the objects of the opposite natural-number
category, without choosing an expression for a morphism. -/
theorem affineSequenceFunctor_map_sub' (y : ∀ n, M n) {i j : ℕᵒᵖ} (f : i ⟶ j)
    (a b : M i.unop) :
    affineSequenceMap M q y f a - affineSequenceMap M q y f b =
      linearSequenceMap M q f (a-b) := by
  have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
  rw [hf]
  exact affineSequenceFunctor_map_sub M q y (leOfHom f.unop) a b

/-- If the linear tower is Mittag-Leffler, every affine tower obtained
by translating the transitions is Mittag-Leffler as well. -/
theorem affineSequenceFunctor_isMittagLeffler (y : ∀ n, M n)
    (hML : (sequenceTypeFunctor M q).IsMittagLeffler) :
    (affineSequenceFunctor M q y).IsMittagLeffler := by
  intro j
  obtain ⟨i,f,hf⟩ := hML j
  refine ⟨i,f,?_⟩
  intro v g
  obtain ⟨s,a,b,_⟩ := IsCofilteredOrEmpty.cone_objs i v
  have hc : a ≫ f = b ≫ g := Subsingleton.elim _ _
  have hlin : Set.range (linearSequenceMap M q f) ⊆
      Set.range (linearSequenceMap M q (a ≫ f)) := hf (a ≫ f)
  change Set.range (affineSequenceMap M q y f) ⊆ Set.range (affineSequenceMap M q y g)
  rintro _ ⟨u,rfl⟩
  obtain ⟨w,hw⟩ := hlin ⟨u - affineSequenceMap M q y a 0,rfl⟩
  have hw' : affineSequenceMap M q y (a ≫ f) w = affineSequenceMap M q y f u := by
    have hsub := affineSequenceFunctor_map_sub' M q y (a ≫ f) w 0
    rw [sub_zero, hw, ← affineSequenceFunctor_map_sub' M q y f,
      affineSequenceMap_comp M q y s i j a f 0] at hsub
    exact sub_left_inj.mp hsub
  refine ⟨affineSequenceMap M q y b w,?_⟩
  rw [← affineSequenceMap_comp, ← hc, hw']

/-- Mittag-Leffler implies vanishing of the first derived countable
inverse limit. Solve the affine difference equations recursively in
the actual functorial eventual ranges. -/
theorem sequenceDifference_surjective_of_mittagLeffler
    (hML : (sequenceTypeFunctor M q).IsMittagLeffler) :
    Function.Surjective (sequenceDifference M q) := by
  intro y
  let A := affineSequenceFunctor M q y
  have hA : A.IsMittagLeffler := affineSequenceFunctor_isMittagLeffler M q y hML
  let : ∀ j, Nonempty (A.obj j) := fun j => ⟨(0 : M j.unop)⟩
  let B := A.toEventualRanges
  let lift (n : ℕ) (z : B.obj (op n)) : B.obj (op (n+1)) :=
    Classical.choose (A.surjective_toEventualRanges hA (homOfLE (Nat.le_succ n)).op z)
  let x : ∀ n, B.obj (op n) := Nat.rec
    (Classical.choice (A.toEventualRanges_nonempty hA (op 0))) (fun n z => lift n z)
  refine ⟨fun n => (x n).val, funext fun n => ?_⟩
  have h := Classical.choose_spec
    (A.surjective_toEventualRanges hA (homOfLE (Nat.le_succ n)).op (x n))
  have h' : affineSequenceMap M q y (homOfLE (Nat.le_succ n)).op (x (n+1)).val =
      (x n).val := congrArg Subtype.val h
  rw [affineSequenceFunctor_succ] at h'
  rw [sequenceDifference_apply]
  exact sub_eq_iff_eq_add.mpr h'.symm

theorem sequenceLimOne_subsingleton_of_mittagLeffler
    (hML : (sequenceTypeFunctor M q).IsMittagLeffler) :
    Subsingleton (sequenceLimOne M q) := by
  have h := LinearMap.range_eq_top.mpr (sequenceDifference_surjective_of_mittagLeffler M q hML)
  rw [sequenceLimOne, h]
  infer_instance

/-- Finite stages satisfy the usual functorial Mittag-Leffler condition,
even if their transition maps are not surjective. -/
theorem sequenceTypeFunctor_mittagLeffler_of_finite [∀ n, Finite (M n)] :
    (sequenceTypeFunctor M q).IsMittagLeffler := by
  apply Functor.isMittagLeffler_of_exists_finite_range
  intro j
  refine ⟨j, 𝟙 j, ?_⟩
  let : Finite ((sequenceTypeFunctor M q).obj j) := (inferInstance : Finite (M j.unop))
  exact Set.toFinite _

section Equiv
variable {N : ℕ → Type} [∀ n, AddCommGroup (N n)] [∀ n, Module k (N n)]
variable (r : ∀ n, N (n+1) →ₗ[k] N n) (e : ∀ n, M n ≃ₗ[k] N n)
variable (he : ∀ n (x : M (n+1)), e n (q n x) = r n (e (n+1) x))

include he in
theorem sequenceDifference_natural (x : ∀ n, M n) :
    LinearEquiv.piCongrRight e (sequenceDifference M q x) =
      sequenceDifference N r (LinearEquiv.piCongrRight e x) := by
  funext n
  simp only [sequenceDifference_apply,LinearEquiv.piCongrRight_apply,map_sub,he]

/-- A tower of compatible module equivalences induces the canonical
comparison on the cokernel model of the first derived inverse limit. -/
def sequenceLimOneEquiv : sequenceLimOne M q ≃ₗ[k] sequenceLimOne N r :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.piCongrRight e) (by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨LinearEquiv.piCongrRight e x, (sequenceDifference_natural M q r e he x).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := (LinearEquiv.piCongrRight e).surjective x
      exact ⟨sequenceDifference M q z,⟨z,rfl⟩,sequenceDifference_natural M q r e he z⟩)

end Equiv

end TruthMines.Core.NumberTheory.PadicHodge
