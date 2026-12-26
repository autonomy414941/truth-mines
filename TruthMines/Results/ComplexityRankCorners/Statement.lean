module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Idempotents

/-!
# Statements for Complexity Rank at Most One Passing to Corners
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ComplexityRankCorners

universe u

variable {A : Type u} [CStarAlgebra A]

/-- A C⋆-subalgebra `S` of `A` which is unital and *locally finite-dimensional*, that is, of
complexity rank zero. The unit of `S` need not be the unit of `A`. -/
structure IsLocallyFD (S : NonUnitalStarSubalgebra ℂ A) : Prop where
  isClosed : IsClosed (S : Set A)
  exists_unit : ∃ u ∈ S, ∀ a ∈ S, u * a = a ∧ a * u = a
  approx : ∀ X : Finset A, (∀ x ∈ X, x ∈ S) → ∀ ε : ℝ, 0 < ε →
    ∃ F ≤ S, FiniteDimensional ℂ F ∧ ∀ x ∈ X, ∃ y ∈ F, ‖x - y‖ < ε

/-- A unital C⋆-algebra `A` has *complexity rank at most one* if it decomposes over the class of
unital locally finite-dimensional C⋆-algebras. -/
def ComplexityRankLEOne (A : Type u) [CStarAlgebra A] : Prop :=
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ (C D E : NonUnitalStarSubalgebra ℂ A) (h : A),
      IsLocallyFD C ∧ IsLocallyFD D ∧ IsLocallyFD E ∧ (∃ k : A, h = star k * k) ∧ ‖h‖ ≤ 1 ∧
      (∀ x ∈ X, ‖h * x - x * h‖ < ε ∧ (∃ c ∈ C, ‖h * x - c‖ < ε) ∧
        (∃ d ∈ D, ‖(1 - h) * x - d‖ < ε) ∧ ∃ e ∈ E, ‖h * (1 - h) * x - e‖ < ε) ∧
      (∀ e ∈ E, ‖e‖ ≤ 1 →
        (∃ c ∈ C, ‖c‖ ≤ 1 ∧ ‖e - c‖ < ε) ∧ ∃ d ∈ D, ‖d‖ ≤ 1 ∧ ‖e - d‖ < ε) ∧
      ∀ e ∈ E, ‖e‖ ≤ 1 → ∃ e' ∈ E, ‖h * e - e'‖ < ε

/-- The corner `p A p` at a projection `p`. -/
def Corner {p : A} (hp : IsStarProjection p) : Type u := hp.isIdempotentElem.Corner

namespace Corner

variable {p : A} (hp : IsStarProjection p)

instance : Ring (Corner hp) := inferInstanceAs (Ring hp.isIdempotentElem.Corner)

/-- The inclusion of the corner. -/
def val (x : Corner hp) : A := Subtype.val x

/-- An element of the corner. -/
def mk {hp : IsStarProjection p} (a : A) (h : p * a = a ∧ a * p = a) : Corner hp :=
  ⟨a, (Subsemigroup.mem_corner_iff hp.isIdempotentElem).2 h⟩

/-- The inclusion as an additive homomorphism. -/
def valHom : Corner hp →+ A where
  toFun := val hp
  map_zero' := rfl
  map_add' _ _ := rfl

instance : NormedAddCommGroup (Corner hp) :=
  NormedAddCommGroup.induced (Corner hp) A (valHom hp) Subtype.val_injective

instance : NormedRing (Corner hp) :=
  { (inferInstance : NormedAddCommGroup (Corner hp)), (inferInstance : Ring (Corner hp)) with
    norm_mul_le := fun x y => norm_mul_le x.val y.val }

instance : Star (Corner hp) := ⟨fun x => mk (star x.val) (by
  have hx := (Subsemigroup.mem_corner_iff hp.isIdempotentElem).1 x.2
  have h1 := congrArg star hx.1
  have h2 := congrArg star hx.2
  rw [star_mul, hp.isSelfAdjoint.star_eq] at h1 h2
  exact ⟨h2, h1⟩)⟩

instance : StarRing (Corner hp) where
  star_involutive x := Subtype.val_injective (star_star x.val)
  star_mul x y := Subtype.val_injective (star_mul x.val y.val)
  star_add x y := Subtype.val_injective (star_add x.val y.val)

instance : SMul ℂ (Corner hp) := ⟨fun c x => mk (c • x.val) (by
  have hx : p * x.val = x.val ∧ x.val * p = x.val :=
    (Subsemigroup.mem_corner_iff hp.isIdempotentElem).1 x.2
  exact ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩)⟩

instance : Module ℂ (Corner hp) :=
  Function.Injective.module ℂ (valHom hp) Subtype.val_injective fun _ _ => rfl

instance : Algebra ℂ (Corner hp) :=
  Algebra.ofModule (fun c x y => Subtype.val_injective (smul_mul_assoc c x.val y.val))
    fun c x y => Subtype.val_injective (mul_smul_comm c x.val y.val)

instance : NormedAlgebra ℂ (Corner hp) where
  norm_smul_le c x := norm_smul_le c x.val

instance : StarModule ℂ (Corner hp) where
  star_smul c x := Subtype.val_injective (star_smul c x.val)

instance : CStarRing (Corner hp) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

instance : CompleteSpace (Corner hp) := by
  have hiso : Isometry (val hp) := AddMonoidHomClass.isometry_of_norm (valHom hp) fun _ => rfl
  refine hiso.isUniformInducing.completeSpace (IsClosed.isComplete ?_)
  have h : Set.range (val hp) = {a | p * a = a} ∩ {a | a * p = a} := Set.ext fun a => by
    rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      ← Subsemigroup.mem_corner_iff hp.isIdempotentElem]
    exact ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩
  rw [h]
  exact (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_eq (by fun_prop) continuous_id)

instance : CStarAlgebra (Corner hp) where

end Corner

/-- **Complexity rank at most one passes to corners.** If a unital C⋆-algebra `A` has complexity rank
at most one, then so has `p A p` for every projection `p ∈ A`. -/
def Claim.corner : Prop :=
  ∀ {A : Type u} [CStarAlgebra A], ComplexityRankLEOne A →
    ∀ {p : A} (hp : IsStarProjection p), ComplexityRankLEOne (Corner hp)

end TruthMines.Results.ComplexityRankCorners
