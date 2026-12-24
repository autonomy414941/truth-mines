module

public import TruthMines.OddRadon.Crossed

/-!
# Parabolic classes and the transverse meridian

We impose local triviality by requiring each meridian value to be
in the image of its monodromy minus the identity. We use the actual
first group cohomology of the inhomogeneous cochain complex.
-/

@[expose] public section

namespace TruthMines.OddRadon

noncomputable section

namespace Collision

open groupCohomology

variable {P : Type} [AddCommGroup P]

def Local (f : Cycle P) : Prop :=
  ∀ b : Bool, ∃ u : P × P, coord f (FreeGroup.of b) =
    (coeff P).ρ (FreeGroup.of b) u - u

theorem local_iff (f : Cycle P) :
    Local f ↔ ∀ b : Bool, (coord f (FreeGroup.of b)).2 = 0 := by
  constructor
  · intro h b
    obtain ⟨u,hu⟩ := h b
    exact congrArg Prod.snd (hu.trans (coord_boundary u b))
  · intro h b
    refine ⟨(0,(coord f (FreeGroup.of b)).1), ?_⟩
    apply Eq.trans _ (coord_boundary (0,(coord f (FreeGroup.of b)).1) b).symm
    exact Prod.ext rfl (h b)

theorem local_upper (b : Bool) (e : P) : Local (upper b e) := by
  rw [local_iff]
  intro x
  rw [coord_upper]

def column (b : Bool) : P →ₗ[ℤ] H1 (coeff P) where
  toFun e := H1π (coeff P) (upper b e)
  map_add' x y := by
    have h : upper b (x+y) = upper b x + upper b y := by
      apply cycles_ext
      intro i
      change _ = coord (upper b x) _ + coord (upper b y) _
      rw [coord_upper, coord_upper, coord_upper]
      by_cases hi : i = b <;> simp [hi]
    rw [h, map_add]
  map_smul' n x := by
    have h : upper b (n • x) = n • upper b x := by
      apply cycles_ext
      intro i
      change _ = n • coord (upper b x) _
      rw [coord_upper, coord_upper]
      by_cases hi : i = b <;> simp [hi]
    rw [h, RingHom.id_apply]
    exact (H1π (coeff P)).hom.map_smul n (upper b x)

theorem column_injective (b : Bool) :
    Function.Injective (column (P := P) b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨e, he⟩ := (boundary_criterion _).mp hx
  have h := (he b).trans (he (!b)).symm
  cases b <;> simpa [coord_upper] using h

def jump (f : Cycle P) :=
  (coord f (FreeGroup.of false)).1 - (coord f (FreeGroup.of true)).1

theorem image_jump {f : Cycle P} (h : Local f) :
    H1π (coeff P) f = column false (jump f) := by
  change _ = H1π (coeff P) (upper false (jump f))
  rw [← sub_eq_zero, ← map_sub, boundary_criterion]
  refine ⟨(coord f (FreeGroup.of true)).1, ?_⟩
  intro b
  change coord f (FreeGroup.of b) - coord (upper false (jump f)) (FreeGroup.of b) = _
  rw [coord_upper]
  apply Prod.ext
  · cases b <;> simp [jump]
  · simp [(local_iff f).mp h b]

theorem opposite (e : P) : column true e = -column false e := by
  have h := image_jump (local_upper true e)
  have hj : jump (upper true e) = -e := by simp [jump, coord_upper]
  rw [hj, map_neg] at h
  exact h

end Collision

end

end TruthMines.OddRadon
