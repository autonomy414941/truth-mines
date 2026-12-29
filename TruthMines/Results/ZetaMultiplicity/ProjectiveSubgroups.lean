module

public import TruthMines.Results.ZetaMultiplicity.Statement
public import TruthMines.Results.ZetaMultiplicity.Projection
public import TruthMines.Results.ZetaMultiplicity.SplitTorus
import all TruthMines.Results.ZetaMultiplicity.SplitTorus

/-! # Translations and the split torus in the projective special linear group -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

variable (F) in
def translations : Subgroup SL(2,F) where
  carrier := {g | ∃ b, upper 1 b = g}
  one_mem' := ⟨0, upper_one⟩
  mul_mem' := by
    rintro _ _ ⟨b, rfl⟩ ⟨d, rfl⟩
    exact ⟨_, by rw [upper_mul, one_mul]⟩
  inv_mem' := by
    rintro _ ⟨b, rfl⟩
    exact ⟨-b, by rw [upper_inv, inv_one]⟩

def translationsEquiv : F ≃ translations F :=
  Equiv.ofBijective (fun b => ⟨upper 1 b, b, rfl⟩) (by
    constructor
    · intro a b h
      exact (upper_inj (congrArg Subtype.val h)).2
    · rintro ⟨_, a, rfl⟩
      exact ⟨a, rfl⟩)

theorem upper_neg (a : Fˣ) (b : F) : upper (-a) (-b) = -upper a b := by
  apply Subtype.ext
  change (upper (-a) (-b)).val = -(upper a b).val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

theorem upper_neg_one : upper (-1 : Fˣ) 0 = -1 := by
  simpa only [neg_zero, upper_one] using upper_neg (1 : Fˣ) 0

variable (F) in
def U := (translations F).map (proj F)

variable [Fintype F]

theorem card_translations (F : Type*) [Field F] [Fintype F] :
    Nat.card (translations F) = Fintype.card F := by
  rw [← Nat.card_congr translationsEquiv, Nat.card_eq_fintype_card]

end TruthMines.ZetaMultiplicity.Odd
