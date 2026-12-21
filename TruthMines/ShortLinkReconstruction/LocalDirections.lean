module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Insert

/-!
# The local orientation alternatives on three and four corners

Zero denotes a recovered edge, one an arrow to the second argument, and
two an arrow to the first. The finite checks are universal local laws.
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

/-- The allowed configurations on a triangle: unchanged, a two-edge
transposition aimed at the fixed corner, or a cyclic three-edge change. -/
def FaceDirectionShape {A : Type*} (d : A → A → Fin 3) (i j k : A) : Prop :=
  (d i j = 0 ∧ d j k = 0 ∧ d k i = 0) ∨
  (d j i = 1 ∧ d k i = 1 ∧ d j k = 0) ∨
  (d i j = 1 ∧ d k j = 1 ∧ d k i = 0) ∨
  (d i k = 1 ∧ d j k = 1 ∧ d i j = 0) ∨
  (d i j = 1 ∧ d j k = 1 ∧ d k i = 1) ∨
  (d j i = 1 ∧ d k j = 1 ∧ d i k = 1)

instance {A : Type*} (d : A → A → Fin 3) (i j k : A) : Decidable (FaceDirectionShape d i j k) := by
  unfold FaceDirectionShape
  infer_instance

/-- The edge-pair change and the arrow  induced by a single face permutation. -/
def facePermDirection (f : Fin 3 → Fin 3) (i j : Fin 3) : Fin 3 :=
  if ({i, j} : Finset (Fin 3)) = {f i, f j} then 0 else
    if j ∈ ({f i, f j} : Finset (Fin 3)) then 1 else 2

private def FaceIsPermutation (f : Fin 3 → Fin 3) : Prop := ∀ i j, f i = f j → i = j

private instance (f : Fin 3 → Fin 3) : Decidable (FaceIsPermutation f) := by
  unfold FaceIsPermutation
  infer_instance

theorem face_permutation_direction_shape :
    ∀ f : Fin 3 → Fin 3, Function.Injective f → FaceDirectionShape (facePermDirection f) 0 1 2 := by
  have h : ∀ f : Fin 3 → Fin 3, FaceIsPermutation f → FaceDirectionShape (facePermDirection f) 0 1 2 := by
    decide
  intro f hf
  exact h f (fun _ _ hEq => hf hEq)

/-- Direction reversal. -/
def flipDirection (a : Fin 3) : Fin 3 := if a = 0 then 0 else if a = 1 then 2 else 1

def tetraPair (k : Fin 6) : Fin 4 × Fin 4 :=
  (![ (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 6 → Fin 4 × Fin 4) k

def tetraSlot (i j : Fin 4) : Fin 6 :=
  if i = 0 then (if j = 1 then 0 else if j = 2 then 1 else 2)
  else if i = 1 then (if j = 2 then 3 else 4) else 5

def tetraDirection (d : Fin 6 → Fin 3) (i j : Fin 4) : Fin 3 :=
  if i = j then 0 else if i.val < j.val then d (tetraSlot i j)
  else flipDirection (d (tetraSlot j i))

private theorem tetraSlot_pair : ∀ i j : Fin 4, i.val < j.val → tetraPair (tetraSlot i j) = (i, j) := by
  decide

theorem tetra_direction_encode (d : Fin 4 → Fin 4 → Fin 3) (hDiag : ∀ i, d i i = 0)
    (hFlip : ∀ i j, i ≠ j → d i j = flipDirection (d j i)) :
    ∀ i j, tetraDirection (fun k => d (tetraPair k).1 (tetraPair k).2) i j = d i j := by
  intro i j
  by_cases h : i = j
  · subst j
    simp [tetraDirection, hDiag]
  · by_cases h₁ : i.val < j.val
    · simp [tetraDirection, h, h₁, tetraSlot_pair i j h₁]
    · have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
      have h₂ : j.val < i.val := by omega
      rw [hFlip i j h]
      simp [tetraDirection, h, h₁, tetraSlot_pair j i h₂]

private def ValidTetra (d : Fin 4 → Fin 4 → Fin 3) : Prop :=
  FaceDirectionShape d 0 1 2 ∧ FaceDirectionShape d 0 1 3 ∧
  FaceDirectionShape d 0 2 3 ∧ FaceDirectionShape d 1 2 3

private instance (d : Fin 4 → Fin 4 → Fin 3) : Decidable (ValidTetra d) := by
  unfold ValidTetra
  infer_instance

/-- A tetrahedron can be unchanged or have exactly one singleton corner
towards which the three changed edges are all directed. -/
def TetraDirectionShape (d : Fin 4 → Fin 4 → Fin 3) : Prop :=
  (∀ i j, d i j = 0) ∨
  ∃ s : Fin 4, (∀ i, i ≠ s → d i s = 1) ∧ (∀ i j, i ≠ s → j ≠ s → d i j = 0)

instance (d : Fin 4 → Fin 4 → Fin 3) : Decidable (TetraDirectionShape d) := by
  unfold TetraDirectionShape
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem tetra_arrow_types : ∀ d : Fin 6 → Fin 3,
    ValidTetra (tetraDirection d) → TetraDirectionShape (tetraDirection d) := by decide

theorem tetra_direction_shape (d : Fin 4 → Fin 4 → Fin 3) (hDiag : ∀ i, d i i = 0)
    (hFlip : ∀ i j, i ≠ j → d i j = flipDirection (d j i))
    (h012 : FaceDirectionShape d 0 1 2) (h013 : FaceDirectionShape d 0 1 3)
    (h023 : FaceDirectionShape d 0 2 3) (h123 : FaceDirectionShape d 1 2 3) :
    TetraDirectionShape d := by
  let raw (k : Fin 6) := d (tetraPair k).1 (tetraPair k).2
  have hEq : tetraDirection raw = d := funext (fun i => funext (tetra_direction_encode d hDiag hFlip i))
  have h : ValidTetra (tetraDirection raw) := hEq.symm ▸ And.intro h012 ⟨h013, h023, h123⟩
  rw [← hEq]
  exact tetra_arrow_types raw h

#print axioms face_permutation_direction_shape
#print axioms tetra_direction_shape

end TruthMines.ShortLinkReconstruction
