module

public import TruthMines.Results.GenericCayleyOrderTwo.Statement
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Actual coefficient and binary group-ring coordinates. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo

open scoped Classical BigOperators
open AddMonoidAlgebra

variable {R : Type*} [CommRing R]
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

@[simp] theorem coeffCoordinates_apply [Finite G] (a : AddMonoidAlgebra R G) (v : G) :
    coeffCoordinates a v = a.coeff v := rfl

@[simp] theorem coeffCoordinates_symm_apply [Finite G] (f : G → R) (v : G) :
    (coeffCoordinates.symm f : AddMonoidAlgebra R G).coeff v = f v := by
  rw [← coeffCoordinates_apply, LinearEquiv.apply_symm_apply]

theorem sum_coeff_single [Fintype G] (a : AddMonoidAlgebra R G) :
    a = ∑ v : G, single v (a.coeff v) := by
  ext v
  simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]

def augment : AddMonoidAlgebra R G →+* R :=
  (AddMonoidAlgebra.lift R R G (1 : Multiplicative G →* R)).toRingHom

@[simp] theorem augment_single (v : G) (c : R) :
    augment (single v c) = c := by simp [augment]

theorem augment_sum [Fintype G] (a : AddMonoidAlgebra R G) :
    augment a = ∑ v, a.coeff v := by
  conv_lhs => rw [sum_coeff_single a]
  simp

theorem augment_map {S : Type*} [CommRing S] [Fintype G]
    (f : R →+* S) (a : AddMonoidAlgebra R G) :
    augment (AddMonoidAlgebra.mapRingHom G f a) = f (augment a) := by
  rw [augment_sum, augment_sum, map_sum]
  simp

theorem add_self_zero (v : G) : v+v=0 := by
  rw [← two_smul (ZMod 2) v,show (2 : ZMod 2)=0 by decide,zero_smul]

def coordinateSplit (d : ℕ) : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d where
  toFun v := (v 0,Fin.tail v)
  invFun p := Fin.cons p.1 p.2
  left_inv v := Fin.cons_self_tail v
  right_inv p := by apply Prod.ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordinateSplit_fst (d : ℕ) (v : Vertex (d+1)) :
    (coordinateSplit d v).1 = v 0 := rfl

@[simp] theorem coordinateSplit_snd (d : ℕ) (v : Vertex (d+1)) :
    (coordinateSplit d v).2 = Fin.tail v := rfl

@[simp] theorem coordinateSplit_symm (d : ℕ) (p : ZMod 2 × Vertex d) :
    (coordinateSplit d).symm p = Fin.cons p.1 p.2 := rfl

/-- Coordinates obtained from a binary linear functional taking a
specified nonzero vector to one. -/
def splitLinear (v : G) (f : G →ₗ[ZMod 2] ZMod 2) (hf : f v = 1) :
    G ≃ₗ[ZMod 2] ZMod 2 × LinearMap.ker f where
  toFun x := (f x, ⟨x - f x • v, by simp [LinearMap.mem_ker, hf]⟩)
  invFun x := x.1 • v + x.2.val
  left_inv x := by simp
  right_inv x := by
    rcases x with ⟨a, b⟩
    have hb : f b.val = 0 := b.property
    apply Prod.ext
    · simp [hf, hb]
    · apply Subtype.ext
      simp [hf, hb]
  map_add' x y := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      change x + y - f (x+y) • v = (x-f x • v)+(y-f y • v)
      rw [map_add, add_smul]
      abel
  map_smul' a x := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      change a • x - f (a • x) • v = a • (x - f x • v)
      rw [map_smul, smul_sub, smul_smul]
      rfl

@[simp] theorem splitLinear_apply_head (v : G) (f : G →ₗ[ZMod 2] ZMod 2)
    (hf : f v = 1) : splitLinear v f hf v = (1,0) := by
  apply Prod.ext
  · exact hf
  · apply Subtype.ext
    simp [splitLinear, hf]

section Outer

variable {S : Type*} [CommRing S]

abbrev Outer (S : Type*) [CommRing S] := AddMonoidAlgebra S (ZMod 2)

/-- Coordinates in the basis one and [1]-one. -/
def outerCoordinates : Outer S ≃+ S × S where
  toFun a := (a.coeff 0 + a.coeff 1, a.coeff 1)
  invFun x := single 0 (x.1 - x.2) + single 1 x.2
  left_inv a := by
    ext g
    change (single (0 : ZMod 2) (a.coeff 0 + a.coeff 1 - a.coeff 1) +
      single 1 (a.coeff 1)).coeff g = a.coeff g
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 g with rfl | rfl <;> simp
  right_inv a := by
    apply Prod.ext <;> simp
  map_add' a b := by
    apply Prod.ext
    · simp; abel
    · simp

/-- Projection to the quotient killing the distinguished direction. -/
def outerAug : Outer S →+* S :=
  (AddMonoidAlgebra.lift S S (ZMod 2) (1 : Multiplicative (ZMod 2) →* S)).toRingHom

theorem outer_expansion (a : Outer S) :
    a = single 0 (a.coeff 0) + single 1 (a.coeff 1) := by
  ext g
  change a.coeff g = (single (0 : ZMod 2) (a.coeff 0) +
    single 1 (a.coeff 1)).coeff g
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h01 g with rfl | rfl <;> simp

@[simp] theorem outerAug_eq (a : Outer S) :
    outerAug a = (outerCoordinates a).1 := by
  change outerAug a = a.coeff 0 + a.coeff 1
  calc
    _ = outerAug (single 0 (a.coeff 0) + single 1 (a.coeff 1)) :=
      congrArg _ (outer_expansion a)
    _ = _ := by simp [outerAug]

theorem outerCoordinates_mul (a b : Outer S) :
    outerCoordinates (a * b) =
      ((outerCoordinates a).1 * (outerCoordinates b).1,
        (outerCoordinates a).2 * (outerCoordinates b).1 +
          ((outerCoordinates a).1 - 2 * (outerCoordinates a).2) *
            (outerCoordinates b).2) := by
  apply Prod.ext
  · rw [← outerAug_eq, ← outerAug_eq, ← outerAug_eq, map_mul]
  · change (a*b).coeff 1 =
      a.coeff 1 * (b.coeff 0 + b.coeff 1) +
        (a.coeff 0 + a.coeff 1 - 2*a.coeff 1) * b.coeff 1
    have h : (a*b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 := by
      conv_lhs =>
        arg 1
        rw [outer_expansion a, outer_expansion b]
      simp [add_mul, mul_add, single_mul_single, AddMonoidAlgebra.coeff_single] <;> ring
    rw [h]
    ring

@[simp] theorem outerCoordinates_single (c : S) :
    outerCoordinates (single (0 : ZMod 2) c) = (c, 0) := by
  apply Prod.ext <;> simp [outerCoordinates]


variable (K : Type*) [CommRing K] [Algebra K S]

/-- Linear coordinates in the same binary basis. -/
def outerLinear : Outer S ≃ₗ[K] S × S :=
  { outerCoordinates with
    map_smul' := fun c a => by
      apply Prod.ext <;> simp [outerCoordinates,smul_add] }

end Outer
section Transport

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

def groupRingSplit (R : Type*) [CommRing R]
    (e : G ≃ₗ[ZMod 2] ZMod 2 × W) :
    AddMonoidAlgebra R G ≃ₐ[R] Outer (AddMonoidAlgebra R W) :=
  (AddMonoidAlgebra.domCongr R R e.toAddEquiv).trans (AddMonoidAlgebra.curryAlgEquiv R)

@[simp] theorem groupRingSplit_single (e : G ≃ₗ[ZMod 2] ZMod 2 × W)
    (v : G) (c : R) :
    groupRingSplit R e (single v c) = single (e v).1 (single (e v).2 c) := by
  rcases h : e v with ⟨a,b⟩
  simp [groupRingSplit,h]

def binaryCoordinates (R : Type*) [CommRing R]
    (e : G ≃ₗ[ZMod 2] ZMod 2 × W) :
    AddMonoidAlgebra R G ≃ₗ[R] AddMonoidAlgebra R W × AddMonoidAlgebra R W :=
  (groupRingSplit R e).toLinearEquiv.trans (outerLinear R)

theorem binaryCoordinates_mul (e : G ≃ₗ[ZMod 2] ZMod 2 × W)
    (a b : AddMonoidAlgebra R G) :
    binaryCoordinates R e (a*b) =
      ((binaryCoordinates R e a).1*(binaryCoordinates R e b).1,
       (binaryCoordinates R e a).2*(binaryCoordinates R e b).1 +
        ((binaryCoordinates R e a).1-2*(binaryCoordinates R e a).2)*(binaryCoordinates R e b).2) := by
  change outerCoordinates (groupRingSplit R e (a*b)) = _
  rw [map_mul,outerCoordinates_mul]
  rfl

@[simp] theorem binaryCoordinates_single (e : G ≃ₗ[ZMod 2] ZMod 2 × W)
    (v : G) (c : R) :
    binaryCoordinates R e (single v c) =
      (single (e v).2 c, if (e v).1=1 then single (e v).2 c else 0) := by
  change outerCoordinates (groupRingSplit R e (single v c)) = _
  rw [groupRingSplit_single]
  have h01 : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide
  rcases h01 (e v).1 with h|h <;> simp [outerCoordinates,h,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

theorem augment_first [Fintype G] [Fintype W] (e : G ≃ₗ[ZMod 2] ZMod 2 × W)
    (a : AddMonoidAlgebra R G) :
    augment (binaryCoordinates R e a).1 = augment a := by
  rw [sum_coeff_single a]
  simp [map_sum, Prod.fst_sum]

theorem binaryCoordinates_map [Fintype G] [Fintype W]
    {S : Type*} [CommRing S] (f : R →+* S)
    (e : G ≃ₗ[ZMod 2] ZMod 2 × W) (a : AddMonoidAlgebra R G) :
    binaryCoordinates S e (AddMonoidAlgebra.mapRingHom G f a) =
      (AddMonoidAlgebra.mapRingHom W f (binaryCoordinates R e a).1,
       AddMonoidAlgebra.mapRingHom W f (binaryCoordinates R e a).2) := by
  rw [sum_coeff_single a]
  apply Prod.ext <;>
    simp [map_sum,Prod.fst_sum,Prod.snd_sum,apply_ite]

end Transport

abbrev splitCoordinates (R : Type*) [CommRing R] (d : ℕ) :
    BRing R (d+1) ≃ₗ[R] BRing R d × BRing R d :=
  binaryCoordinates R (coordinateSplit d)

end TruthMines.Results.GenericCayleyOrderTwo
