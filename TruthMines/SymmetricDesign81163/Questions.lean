/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SymmetricDesign81163.Order13Exclusion

set_option autoImplicit false

/-!
# Frontier Questions on Symmetric `2-(81, 16, 3)` Designs (Triplanes of Order `13`)

Records the settled prime-order and group-order restrictions on `Aut(D)` for any symmetric
`2-(81, 16, 3)` design `D` (resolving the `p = 13` factor left open in Theorem 1.4 of Abdollahi,
Maimani, and Torabi, *Utilitas Mathematica* **78**, 2009, 243–250; `arXiv:0705.0194`) alongside
the remaining unsettled existence and order-`5` automorphism problems.
-/

namespace TruthMines.SymmetricDesign81163

/-- No symmetric `2-(81, 16, 3)` design admits an automorphism of order `13`
(equivalently, `13 ∤ |Aut(D)|`). -/
def SymmetricDesign81163Order13Exclusion : Prop :=
  ∀ (D : Triplane81163 (Fin 81) (Fin 81)),
    ¬ 13 ∣ Fintype.card (DesignAutomorphism D)

theorem symmetricDesign81163Order13Exclusion_proved :
    SymmetricDesign81163Order13Exclusion :=
  fun D => not_13_dvd_card_aut D

/-- For every symmetric `2-(81, 16, 3)` design `D`, the automorphism group order satisfies
`|Aut(D)| = 2^α · 3^β · 5^γ` with `γ ≤ 1`. -/
def SymmetricDesign81163AutomorphismOrderSpectrum : Prop :=
  ∀ (D : Triplane81163 (Fin 81) (Fin 81)),
    ∃ α β γ : Nat, γ ≤ 1 ∧
      Fintype.card (DesignAutomorphism D) = 2 ^ α * 3 ^ β * 5 ^ γ

theorem symmetricDesign81163AutomorphismOrderSpectrum_proved :
    SymmetricDesign81163AutomorphismOrderSpectrum :=
  fun D => card_aut_eq_2_pow_mul_3_pow_mul_5_pow D

/-- Open existence question for a symmetric `2-(81, 16, 3)` design (a triplane of order
`k - λ = 13`), compatible with the Bruck–Ryser–Chowla theorem since `13 = 2^2 + 3^2`. -/
def SymmetricDesign81163Existence : Prop :=
  Nonempty (Triplane81163 (Fin 81) (Fin 81))

/-- Open question asking whether a symmetric `2-(81, 16, 3)` design can admit an automorphism of
order `5` (which must fix uniquely one point and uniquely one block). -/
def SymmetricDesign81163Order5AutomorphismExistence : Prop :=
  ∃ (D : Triplane81163 (Fin 81) (Fin 81)) (α : DesignAutomorphism D),
    orderOf α = 5

end TruthMines.SymmetricDesign81163
