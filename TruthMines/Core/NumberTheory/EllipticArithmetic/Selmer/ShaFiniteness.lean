module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Unramified

/-! # Finiteness criterion for the genuine all-place Tate–Shafarevich group -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

/-- **Bounded-Exponent Criterion for `Finite (pointSha F W)`**:
Over any number field `F ⊂ ℂ`, `Ш(W/F)` is finite if and only if it has bounded exponent. -/
theorem finite_pointSha_iff_bounded_exponent (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    Finite (pointSha F W) ↔ ∃ n : ℕ, n ≠ 0 ∧ ∀ x : pointSha F W, n • x = 0 := by
  constructor
  · intro hfin
    have _ : Nonempty (pointSha F W) := ⟨0⟩
    exact ⟨Nat.card (pointSha F W), Nat.card_pos.ne', fun _ => card_nsmul_eq_zero'⟩
  · rintro ⟨n, hn, hkill⟩
    have _ : Finite (pointShaN F W n) := finite_pointShaN F W hn
    exact Finite.of_injective
      (fun x : pointSha F W ↦
        (⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr (hkill x)⟩ : pointShaN F W n))
      fun _ _ hxy ↦ congrArg Subtype.val hxy

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
