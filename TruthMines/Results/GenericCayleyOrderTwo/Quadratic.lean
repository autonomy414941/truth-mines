module

public import TruthMines.Results.GenericCayleyOrderTwo.Coordinates

/-! Zero constant and linear coefficients, in genuine binary coordinates. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo

open scoped Classical BigOperators
open AddMonoidAlgebra

variable {R : Type*} [CommRing R]

/-- The zero constant and linear coefficient condition in the
actual binary basis (the augmentation-square condition in characteristic two): the first coordinate is again quadratic, and
the second has zero augmentation. -/
def quadratic (R : Type*) [CommRing R] :
    (d : ℕ) → BRing R d → Prop
  | 0, a => augment a=0
  | d+1, a => quadratic R d (splitCoordinates R d a).1 ∧
      augment (splitCoordinates R d a).2=0

theorem quadratic_aug (d : ℕ) (a : BRing R d) (ha : quadratic R d a) : augment a=0 := by
  induction d with
  | zero => exact ha
  | succ d ih =>
    have h := ih _ ha.1
    rw [augment_first] at h
    exact h

theorem quadratic_zero (d : ℕ) : quadratic R d 0 := by
  induction d with
  | zero => simp [quadratic]
  | succ d ih => simpa [quadratic] using ih

theorem quadratic_add (d : ℕ) (a b : BRing R d)
    (ha : quadratic R d a) (hb : quadratic R d b) : quadratic R d (a+b) := by
  induction d with
  | zero => simp [quadratic] at ha hb ⊢; simp [ha,hb]
  | succ d ih =>
    change quadratic R d (splitCoordinates R d (a+b)).1 ∧
      augment (splitCoordinates R d (a+b)).2=0
    rw [map_add]
    exact ⟨ih _ _ ha.1 hb.1,by simp [ha.2,hb.2]⟩

theorem quadratic_mul (d : ℕ) (a b : BRing R d) (ha : quadratic R d a) :
    quadratic R d (a*b) := by
  induction d with
  | zero => simp [quadratic] at ha ⊢; simp [ha]
  | succ d ih =>
    change quadratic R d (splitCoordinates R d (a*b)).1 ∧
      augment (splitCoordinates R d (a*b)).2=0
    change quadratic R d (binaryCoordinates R (coordinateSplit d) (a*b)).1 ∧
      augment (binaryCoordinates R (coordinateSplit d) (a*b)).2=0
    rw [binaryCoordinates_mul]
    refine ⟨ih _ _ ha.1,?_⟩
    have hA := quadratic_aug d _ ha.1
    have hB := ha.2
    change augment ((splitCoordinates R d a).2*(splitCoordinates R d b).1 +
      ((splitCoordinates R d a).1-2*(splitCoordinates R d a).2)*(splitCoordinates R d b).2)=0
    simp [hA,hB]

theorem aug_zero_base (a : BRing R 0) (ha : augment a=0) : a=0 := by
  have hs : ∀ v : Vertex 0, v=0 := fun _ => Subsingleton.elim _ _
  have hcoeff : augment a = a.coeff 0 := by
    rw [augment_sum]
    have hu : (Finset.univ : Finset (Vertex 0)) = {0} := by
      ext v
      simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
      exact hs v
    rw [hu,Finset.sum_singleton]
  apply (coeffCoordinates (R := R) (G := Vertex 0)).injective
  funext v
  change a.coeff v = (0 : Vertex 0 → R) v
  rw [hs v,← hcoeff,ha]
  rfl

theorem two_zero_bring (h2 : (2 : R)=0) (d : ℕ) : (2 : BRing R d)=0 := by
  change ((2:ℕ):BRing R d)=0
  rw [AddMonoidAlgebra.natCast_def,show ((2:ℕ):R)=0 from h2,AddMonoidAlgebra.single_zero]

theorem square_of_aug_zero (h2 : (2 : R)=0)
    (d : ℕ) (a : BRing R d) (ha : augment a=0) : a^2=0 := by
  induction d with
  | zero => rw [aug_zero_base a ha,zero_pow (by decide)]
  | succ d ih =>
    apply (splitCoordinates R d).injective
    change binaryCoordinates R (coordinateSplit d) (a^2) = _
    rw [pow_two,binaryCoordinates_mul,map_zero]
    have hA : augment (splitCoordinates R d a).1=0 := by rw [augment_first,ha]
    apply Prod.ext
    · change (splitCoordinates R d a).1 * (splitCoordinates R d a).1 = 0
      exact (pow_two _).symm.trans (ih _ hA)
    · change (splitCoordinates R d a).2*(splitCoordinates R d a).1 +
        ((splitCoordinates R d a).1-2*(splitCoordinates R d a).2)*(splitCoordinates R d a).2=0
      rw [two_zero_bring h2,zero_mul,sub_zero,mul_comm (splitCoordinates R d a).2,
        ← two_mul,two_zero_bring h2,zero_mul]

theorem one_add_square (h2 : (2 : R)=0) (d : ℕ) (a : BRing R d)
    (ha : augment a=0) : (1+a)*(1+a)=1 := by
  calc
    _ = 1+(2 : BRing R d)*a+a^2 := by ring
    _ = 1 := by rw [two_zero_bring h2,zero_mul,add_zero,square_of_aug_zero h2 d a ha,add_zero]

end TruthMines.Results.GenericCayleyOrderTwo
