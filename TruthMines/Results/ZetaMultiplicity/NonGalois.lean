module

public import TruthMines.Results.ZetaMultiplicity.Maximal
public import TruthMines.Results.ZetaMultiplicity.Primitive
public import TruthMines.Results.ZetaMultiplicity.OddDensity

/-!
# The fixed field of the split torus normalizer

For q congruent to seven modulo eight and q ≥ 23, maximality
and nonnormality of the stabilizer make this a primitive non-Galois
extension of the field fixed by PSL₂(q).
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
  (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (hq : Fintype.card F % 8 = 7)

include hρ hq

/-- The extension is primitive and non-Galois for every q in the family except seven. -/
theorem primitive (hl : 23 ≤ Fintype.card F) :
    subfield ρ ⊤ ⋖ subfield ρ (D F) ∧
    (letI := (IntermediateField.inclusion (base_le ρ (D F))).toAlgebra
     ¬ Normal (subfield ρ ⊤) (subfield ρ (D F))) :=
  ⟨primitive_of_maximal ρ hρ (maximal (by omega) (by omega)),
    not_normal_of_action ρ hρ (not_normal F)⟩

end TruthMines.ZetaMultiplicity.Odd
