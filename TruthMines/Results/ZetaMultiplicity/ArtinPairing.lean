module

public import TruthMines.Results.ZetaMultiplicity.Saturation

/-! # Recovering an Artin order by pairing with the Heilbronn character -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

section
variable [(GKrel K L).Normal] [Fintype (GK K ⧸ GKrel K L)]

omit [NumberField K] in
private theorem average {A B : Artin qbar (GK K)} (ha : GKrel K L ≤ A.ρ.ker)
    (hb : GKrel K L ≤ B.ρ.ker) :
    (Nat.card (GK K ⧸ GKrel K L) : qbar) * A.pair B =
    ∑ y : GK K ⧸ GKrel K L, B.character y.out * A.character (y.out)⁻¹ := by
  rw [← pair_quotient _ _ (GKrel K L) ha hb, pair_eq_sum, mul_inv_cancel_left₀]
  · apply Finset.sum_congr rfl
    intro y _
    have he := y.out_eq
    conv_lhs => rw [← he]
    rw [← QuotientGroup.mk_inv, character_quotient, character_quotient]
  · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

variable [ComplexTheory]

theorem pairing (s : ℂ) {A : Artin qbar (GK K)} (ha : GKrel K L ≤ A.ρ.ker) :
    (Nat.card (GK K ⧸ GKrel K L) : qbar) * (A.ordL ∅ s : qbar) =
    ∑ y : GK K ⧸ GKrel K L, theta K L s y.out * A.character (y.out)⁻¹ := by
  rw [(isAdditive_ordL ∅ s).decomp _ _ (contains ha), Int.cast_sum, Finset.mul_sum]
  unfold theta
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mult, pair_comm, ← mul_assoc,
    average ha ((mem_spectrum _).mp hi), ← Irr.character_rep, mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end

end TruthMines.ZetaMultiplicity.Heilbronn
