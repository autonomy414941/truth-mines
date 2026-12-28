module

public import TruthMines.Results.ZetaMultiplicity.FrobeniusConstituent
public import TruthMines.Results.ZetaMultiplicity.Affine
public import TruthMines.Results.ZetaMultiplicity.ProjectiveTorus

/-! # Transporting Frobenius pairs and the even projective quotient -/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem FrobeniusPair.map {Γ : Type} [Group Γ] {C U : Subgroup Γ} (h : FrobeniusPair C U)
    (ι : Γ →* G) (hi : Function.Injective ι) : FrobeniusPair (C.map ι) (U.map ι) := by
  constructor
  · exact (Subgroup.map_mono h.normalizes).trans (Subgroup.le_normalizer_map ι)
  · rintro _ _ ⟨c, hc, rfl⟩ hn ⟨u, hu, rfl⟩ he
    rw [← map_mul, ← map_mul] at he
    rw [h.free hc (fun e => hn (by rw [e, map_one])) hu (hi he), map_one]

namespace Odd

variable {F : Type} [Field F]

theorem proj_injective [CharP F 2] : Function.Injective (proj F) := by
  intro x y he
  rcases proj_eq_iff.mp he with h | h
  · exact h
  · rw [h]
    apply Subtype.ext
    ext i j
    exact CharTwo.neg_eq _

end Odd

end TruthMines.ZetaMultiplicity
