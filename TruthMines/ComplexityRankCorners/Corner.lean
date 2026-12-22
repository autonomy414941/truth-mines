module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Idempotents

/-!
# Corners of C⋆-algebras

The corner `p A p` of a unital C⋆-algebra `A` at a projection `p`, as a unital C⋆-algebra with unit
`p`. The ring is `IsIdempotentElem.Corner` from Mathlib.
-/

@[expose] public noncomputable section

namespace TruthMines.ComplexityRankCorners

variable {A : Type*} [CStarAlgebra A] {p : A}

/-- The corner `p A p` at a projection `p`. -/
def Corner (hp : IsStarProjection p) : Type _ := hp.isIdempotentElem.Corner

namespace Corner

variable (hp : IsStarProjection p)

instance : Ring (Corner hp) := inferInstanceAs (Ring hp.isIdempotentElem.Corner)

/-- The inclusion of the corner. -/
def val (x : Corner hp) : A := Subtype.val x

variable {hp}

theorem val_injective : Function.Injective (val hp) := Subtype.val_injective

theorem mem_iff {a : A} : a ∈ Set.range (val hp) ↔ p * a = a ∧ a * p = a := by
  rw [← Subsemigroup.mem_corner_iff hp.isIdempotentElem]
  exact ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩

theorem range_val : Set.range (val hp) = {a | ∃ b, a = p * b * p} := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨b, hb⟩ := x.2
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨⟨p * b * p, b, rfl⟩, rfl⟩

theorem val_mul_left (x : Corner hp) : p * x.val = x.val := (mem_iff.1 ⟨x, rfl⟩).1
theorem val_mul_right (x : Corner hp) : x.val * p = x.val := (mem_iff.1 ⟨x, rfl⟩).2

/-- An element of the corner. -/
def mk (a : A) (h : p * a = a ∧ a * p = a) : Corner hp :=
  ⟨a, (Subsemigroup.mem_corner_iff hp.isIdempotentElem).2 h⟩

@[simp] theorem val_mk (a : A) (h : p * a = a ∧ a * p = a) : (mk a h : Corner hp).val = a := rfl

/-- The inclusion as an additive homomorphism. -/
def valHom : Corner hp →+ A where
  toFun := val hp
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem val_zero : (0 : Corner hp).val = 0 := rfl
@[simp] theorem val_one : (1 : Corner hp).val = p := rfl
@[simp] theorem val_mul (x y : Corner hp) : (x * y).val = x.val * y.val := rfl
@[simp] theorem val_add (x y : Corner hp) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : Corner hp) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : Corner hp) : (x - y).val = x.val - y.val := by
  rw [sub_eq_add_neg, val_add, val_neg, sub_eq_add_neg]

instance : NormedAddCommGroup (Corner hp) :=
  NormedAddCommGroup.induced (Corner hp) A valHom val_injective

theorem norm_def (x : Corner hp) : ‖x‖ = ‖x.val‖ := rfl

instance : NormedRing (Corner hp) :=
  { (inferInstance : NormedAddCommGroup (Corner hp)), (inferInstance : Ring (Corner hp)) with
    norm_mul_le := fun x y => norm_mul_le x.val y.val }

instance : Star (Corner hp) := ⟨fun x => mk (star x.val) (by
  have h1 := congrArg star x.val_mul_left
  have h2 := congrArg star x.val_mul_right
  rw [star_mul, hp.isSelfAdjoint.star_eq] at h1 h2
  exact ⟨h2, h1⟩)⟩

@[simp] theorem val_star (x : Corner hp) : (star x).val = star x.val := rfl

instance : StarRing (Corner hp) where
  star_involutive x := val_injective (star_star x.val)
  star_mul x y := val_injective (star_mul x.val y.val)
  star_add x y := val_injective (star_add x.val y.val)

instance : SMul ℂ (Corner hp) := ⟨fun c x => mk (c • x.val)
  ⟨by rw [mul_smul_comm, x.val_mul_left], by rw [smul_mul_assoc, x.val_mul_right]⟩⟩

@[simp] theorem val_smul (c : ℂ) (x : Corner hp) : (c • x).val = c • x.val := rfl

instance : Module ℂ (Corner hp) :=
  Function.Injective.module ℂ valHom val_injective fun _ _ => rfl

instance : Algebra ℂ (Corner hp) :=
  Algebra.ofModule (fun c x y => val_injective (smul_mul_assoc c x.val y.val))
    fun c x y => val_injective (mul_smul_comm c x.val y.val)

instance : NormedAlgebra ℂ (Corner hp) where
  norm_smul_le c x := norm_smul_le c x.val

instance : StarModule ℂ (Corner hp) where
  star_smul c x := val_injective (star_smul c x.val)

instance : CStarRing (Corner hp) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

theorem isometry_val : Isometry (val hp) := AddMonoidHomClass.isometry_of_norm valHom fun _ => rfl

instance : CompleteSpace (Corner hp) := by
  refine isometry_val.isUniformInducing.completeSpace (IsClosed.isComplete ?_)
  have h : Set.range (val hp) = {a | p * a = a} ∩ {a | a * p = a} := Set.ext fun a => mem_iff
  rw [h]
  exact (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_eq (by fun_prop) continuous_id)

instance : CStarAlgebra (Corner hp) where

variable (hp) in
/-- The inclusion of the corner as a star homomorphism. -/
def incl : Corner hp →⋆ₙₐ[ℂ] A where
  toFun := val hp
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem incl_injective : Function.Injective (incl hp) := val_injective

theorem incl_one : incl hp 1 = p := rfl

theorem mem_range_incl (a : A) : incl hp 1 * a * incl hp 1 ∈ Set.range (incl hp) := by
  change p * a * p ∈ Set.range (val hp)
  rw [range_val]
  exact ⟨a, rfl⟩

end Corner

end TruthMines.ComplexityRankCorners
