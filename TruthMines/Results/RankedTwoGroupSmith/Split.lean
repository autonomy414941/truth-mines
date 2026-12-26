module

public import TruthMines.Results.RankedTwoGroupSmith.Blocks
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Splitting off a genuine binary group direction. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical BigOperators
open AddMonoidAlgebra Matrix

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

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

theorem outerCoordinates_powTwo_smul (d : ℕ) (a : Outer S) :
    outerCoordinates ((2 : Outer S)^d * a) =
      (((2 : S)^d) * (outerCoordinates a).1, ((2 : S)^d) * (outerCoordinates a).2) := by
  have h : (2 : Outer S)^d = single 0 ((2 : S)^d) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (AddMonoidAlgebra.natCast_def (R := S) (M := ZMod 2) (2^d))
  rw [h, outerCoordinates_mul, outerCoordinates_single]
  simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def outerFirst (A : Matrix ι ι (Outer S)) : Matrix ι ι S := A.map outerAug

def outerSecond (A : Matrix ι ι (Outer S)) : Matrix ι ι S :=
  fun i j => (outerCoordinates (A i j)).2

/-- The actual two-block action, using the additive coordinates above
for every component of a column. -/
def outerBlock (A : Matrix ι ι (Outer S)) : Matrix (ι ⊕ ι) (ι ⊕ ι) S :=
  fromBlocks (outerFirst A) 0 (outerSecond A)
    (outerFirst A - (2 : S) • outerSecond A)

def outerVectorEquiv : (ι → Outer S) ≃ (ι ⊕ ι → S) where
  toFun x := Sum.elim (fun i => (outerCoordinates (x i)).1)
    (fun i => (outerCoordinates (x i)).2)
  invFun x i := outerCoordinates.symm (x (Sum.inl i), x (Sum.inr i))
  left_inv x := by funext i; simp
  right_inv x := by funext i; cases i <;> simp

theorem outerBlock_mulVec (A : Matrix ι ι (Outer S)) (x : ι → Outer S) :
    outerVectorEquiv (A *ᵥ x) = outerBlock A *ᵥ outerVectorEquiv x := by
  funext i
  cases i with
  | inl i =>
    simp [outerVectorEquiv, outerBlock, outerFirst, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, ← outerAug_eq, map_sum, map_mul]
  | inr i =>
    change (outerCoordinates (∑ j, A i j * x j)).2 =
      (outerBlock A *ᵥ outerVectorEquiv x) (Sum.inr i)
    rw [map_sum, Prod.snd_sum]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, outerBlock, outerFirst,
      outerSecond, outerVectorEquiv, outerCoordinates_mul, Finset.sum_add_distrib]

theorem outerBlock_scaled (d : ℕ) (A : Matrix ι ι (Outer S)) :
    outerBlock ((2 : Outer S)^d • A) = (2 : S)^d • outerBlock A := by
  ext i j
  cases i <;> cases j <;>
    simp [outerBlock, outerFirst, outerSecond, outerCoordinates_powTwo_smul,
      outerAug_eq, smul_eq_mul, mul_sub, mul_left_comm]

theorem outerBlock_kernelCard [Finite S] (A : Matrix ι ι (Outer S)) :
    kernelCard A = kernelCard (outerBlock A) := by
  letI : Finite (Outer S) := Finite.of_equiv _ outerCoordinates.toEquiv.symm
  unfold kernelCard
  apply Nat.card_congr
  refine Equiv.subtypeEquiv outerVectorEquiv (fun x => ?_)
  rw [← outerBlock_mulVec]
  have hzero : outerVectorEquiv (0 : ι → Outer S) = 0 := by
    funext i
    cases i <;> simp [outerVectorEquiv]
  rw [← hzero, Equiv.apply_eq_iff_eq]

end Outer

section Transport

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

def groupRingSplit {n : ℕ} (e : G ≃ₗ[ZMod 2] ZMod 2 × W) :
    RingAt n G ≃+* Outer (RingAt n W) :=
  (AddMonoidAlgebra.mapDomainRingEquiv (Coeff n) e.toAddEquiv).trans
    AddMonoidAlgebra.curryRingEquiv

@[simp] theorem groupRingSplit_single {n : ℕ}
    (e : G ≃ₗ[ZMod 2] ZMod 2 × W) (v : G) (c : Coeff n) :
    groupRingSplit e (single v c) = single (e v).1 (single (e v).2 c) := by
  rcases h : e v with ⟨a,b⟩
  simp [groupRingSplit,h]

def projectedRing {n : ℕ} (e : G ≃ₗ[ZMod 2] ZMod 2 × W) :
    RingAt n G →+* RingAt n W := outerAug.comp (groupRingSplit e).toRingHom

@[simp] theorem projectedRing_single {n : ℕ}
    (e : G ≃ₗ[ZMod 2] ZMod 2 × W) (v : G) (c : Coeff n) :
    projectedRing e (single v c) = single (e v).2 c := by
  simp [projectedRing, outerAug]

@[simp] theorem projectedRing_difference {n : ℕ}
    (e : G ≃ₗ[ZMod 2] ZMod 2 × W) (v : G) :
    projectedRing e (difference n v) = difference n (e v).2 := by
  simp [difference]

theorem residualAug_projectedRing {n : ℕ} [Fintype G]
    (e : G ≃ₗ[ZMod 2] ZMod 2 × W) (x : RingAt n G) :
    residualAugmentation n W (projectedRing e x) = residualAugmentation n G x := by
  rw [ring_sum_coeff_single n x]
  simp only [map_sum, projectedRing_single, residualAug_single]

theorem first_pivot_outerCoordinates {n : ℕ} (e : G ≃ₗ[ZMod 2] ZMod 2 × W)
    (v : G) (hv : e v = (1,0)) (a : RingAt n G) :
    (outerCoordinates (groupRingSplit e (difference n v * a))).2 =
      projectedRing e a - (2 : RingAt n W) *
        (outerCoordinates (groupRingSplit e a)).2 := by
  have hx : groupRingSplit e (difference n v) = single (1 : ZMod 2) 1 - 1 := by
    simp [difference, hv, AddMonoidAlgebra.one_def]
  have hy : outerCoordinates (single (1 : ZMod 2) (1 : RingAt n W) - 1) = (0,1) := by
    apply Prod.ext <;> simp [outerCoordinates, AddMonoidAlgebra.one_def]
  rw [map_mul, outerCoordinates_mul, hx, hy]
  simp [projectedRing, outerAug_eq, sub_eq_add_neg]

end Transport

end TruthMines.Results.RankedTwoGroupSmith
