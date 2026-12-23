module

public import TruthMines.OddTrace.Pull
public import TruthMines.OddTrace.Generate

/-!
# Pulling back from the two surface fields

The same graph field receives both coordinate embeddings. The
pullback along either embedding acts on the two-form of its
respective surface.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Transfer

open IntermediateField Branch

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]

def pullAlong (f : F →+* L) : Forms F →+* Forms L :=
  let _ := f.toAlgebra
  (pull F L).toRingHom

theorem along (f : F →+* L) {g σ : F} (a : Surface g σ) (s : F) :
    pullAlong f (twoForm s a) = twoForm (f s) (mapped f a) := by
  let _ := f.toAlgebra
  exact pull_form F L a s

theorem along_smul (f : F →+* L) (x : F) (w : Forms F) :
    pullAlong f (x • w) = f x • pullAlong f w := by
  let _ := f.toAlgebra
  change pull F L (x • w) = f x • pull F L w
  rw [map_smul,← IsScalarTower.algebraMap_smul L]
  rfl

variable [Algebra F L] {v j l : F} (a : Surface (algebraMap F L v) (algebraMap F L j))
  (b : Surface (algebraMap F L v) (algebraMap F L l))

def volume (s : F) := twoForm (constant F a s) (source a)

theorem pull_volume (s : F) :
    pullAlong (algebraMap (sheet F a) L) (volume a s) =
      twoForm (algebraMap F L s) a := by
  rw [volume,along]
  rfl

omit [CharZero F] [CharZero L] in
theorem contains : (sheet F b).toSubfield ≤ (Joined F a b).toSubfield := by
  let E := Joined F a b
  have h₁ : (F⟮b.x⟯).toSubfield ≤ E.toSubfield :=
    adjoin_le_subfield F _ (Set.range_subset_iff.mpr (tower_mem a.x a.y E).2.2)
      (Set.singleton_subset_iff.mpr (mem_adjoin_pair_left _ _ _))
  exact adjoin_le_subfield F⟮b.x⟯ _ (Set.range_subset_iff.mpr (fun z => h₁ z.prop))
    (Set.singleton_subset_iff.mpr (mem_adjoin_pair_right _ _ _))

def leftPull : sheet F a →+* Joined F a b := algebraMap _ _

def rightPull : sheet F b →+* Joined F a b :=
  Subfield.inclusion (contains a b)

omit [CharZero L] in
theorem right_volume (s : F) :
    pullAlong (rightPull a b) (volume b s) =
      twoForm (leftPull a b (constant F a s)) (target a b) := by
  rw [volume,along]
  rfl

end Transfer

end Twist

end

end TruthMines.OddTrace
