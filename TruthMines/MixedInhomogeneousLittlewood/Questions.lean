/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.MixedInhomogeneousLittlewood.DisproofAndSharpConstant

/-!
# Registered Frontier Questions and Settled Theorems: Mixed Inhomogeneous Littlewood Conjecture

Registers the negative resolution of Conjecture 3.1 of Sam Chow and Owen Jones
(`arXiv:2610.15809v1`, Section 3.2), the exact `1 / 4` supremum theorem for the two-sided mixed
inhomogeneous Littlewood constant, and the still-open single-prime `p`-adic inhomogeneous
Littlewood conjecture (Conjecture 1.6 of Chow and Jones, `arXiv:2610.15809v1`).
-/

set_option autoImplicit false

namespace TruthMines.MixedInhomogeneousLittlewood

/-! ## Settled questions -/

/-- **Negative Resolution of Chow–Jones Conjecture 3.1 (Mixed Inhomogeneous Littlewood,
`arXiv:2610.15809v1`, Section 3.2)**:
There exist uncountably many non-badly-approximable irrationals `α ∈ ℝ` and dividing sequences
`𝒟 = (d_ℓ)` (`d_ℓ < d_{ℓ+1}`, `d_ℓ ∣ d_{ℓ+1}`) such that for every integer shift `n₀ ∈ ℤ`,
`liminf_{n → ∞} n · |n - n₀|_𝒟 · ‖n α - (n₀ α + 1/2)‖ ≥ 1 / 8 > 0`, refuting Conjecture 3.1 under
both the `min ({1} ∪ {d_ℓ⁻¹ : d_ℓ ∣ m})` and unit-prefixed `min {d_ℓ⁻¹ : d_ℓ ∣ m}` (`d_0 = 1`)
formulations. -/
@[open_question, search_keys "mixed inhomogeneous Littlewood conjecture" "Chow Jones 2610.15809" "Conjecture 3.1" "pseudo-absolute value"]
def ChowJonesMixedInhomogeneousLittlewoodDisproof : Prop :=
  ¬ (∀ (α : ℝ), Irrational α →
      ∀ (d : ℕ → ℕ), (∀ ℓ : ℕ, 0 < d ℓ) → StrictMono d → (∀ ℓ : ℕ, d ℓ ∣ d (ℓ + 1)) →
        ∀ (n₀ : ℤ) (γ : ℝ),
          Filter.liminf
            (fun n : ℕ =>
              (n : ℝ) *
                sInf { x : ℝ | ∃ ℓ : ℕ, ((d ℓ : ℤ) ∣ ((n : ℤ) - n₀)) ∧ x = (d ℓ : ℝ)⁻¹ } *
                sInf (Set.range fun m : ℤ => |(n : ℝ) * α - γ - (m : ℝ)|))
            Filter.atTop = 0) ∧
  ¬ (∀ (α : ℝ), Irrational α →
      ∀ (d : ℕ → ℕ), (∀ ℓ : ℕ, 0 < d ℓ) → StrictMono d → (∀ ℓ : ℕ, d ℓ ∣ d (ℓ + 1)) →
        ∀ (n₀ : ℤ) (γ : ℝ),
          Filter.liminf
            (fun n : ℕ =>
              (n : ℝ) *
                sInf (insert (1 : ℝ)
                  { x : ℝ | ∃ ℓ : ℕ, ((d ℓ : ℤ) ∣ ((n : ℤ) - n₀)) ∧ x = (d ℓ : ℝ)⁻¹ }) *
                sInf (Set.range fun m : ℤ => |(n : ℝ) * α - γ - (m : ℝ)|))
            Filter.atTop = 0)

theorem chowJonesMixedInhomogeneousLittlewoodDisproof_proved :
    ChowJonesMixedInhomogeneousLittlewoodDisproof :=
  ⟨chow_jones_conjecture_3_1_false_unit_dividing_primitives,
    chow_jones_conjecture_3_1_false_mathlib_primitives⟩

/-- **Sharp `1 / 4` Supremum for the Two-Sided Mixed Inhomogeneous Littlewood Constant**:
Over all irrationals `α ∈ ℝ`, dividing sequences `d : ℕ → ℕ`, integer shifts `n₀ ∈ ℤ`, and
non-grid inhomogeneous targets `γ ∉ ℤ α + ℤ`, the supremum (and attained maximum) of
`liminf_{|n| → ∞} |n| · |n - n₀|_𝒟 · ‖n α - γ‖` equals `1 / 4`. -/
@[open_question, search_keys "mixed inhomogeneous Littlewood constant" "1/4 supremum" "Khintchine inhomogeneous constant" "Chow Jones 2610.15809"]
def MixedInhomogeneousLittlewoodSharpSupremum : Prop :=
  sSup
    { c : ℝ |
      ∃ (α : ℝ) (d : ℕ → ℕ) (n₀ : ℤ) (γ : ℝ),
        Irrational α ∧ IsDividingSeq d ∧ (∀ a b : ℤ, γ ≠ (a : ℝ) * α + (b : ℝ)) ∧
        c = Filter.liminf
          (fun n : ℤ => |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ))
          (Filter.comap Int.natAbs Filter.atTop) } =
    (1 / 4 : ℝ)

theorem mixedInhomogeneousLittlewoodSharpSupremum_proved :
    MixedInhomogeneousLittlewoodSharpSupremum :=
  mixed_inhomogeneous_sharp_supremum_one_fourth

/-! ## Open frontier questions -/

/-- **Single-Prime `p`-Adic Inhomogeneous Littlewood Conjecture**
(Chow and Jones, `arXiv:2610.15809v1`, Conjecture 1.6):
For every prime `p`, every irrational `α ∈ ℝ`, every `n₀ ∈ ℤ`, and every `γ ∈ ℝ`,
`liminf_{n → ∞} n · |n - n₀|_p · ‖n α - γ‖ = 0` (where `|m|_p = min { (p^ℓ)⁻¹ : p^ℓ ∣ m }`). -/
@[open_question, search_keys "p-adic inhomogeneous Littlewood conjecture" "Chow Jones Conjecture 1.6" "de Mathan Teulie" "Aka Gorodnik Vishe Yifrach"]
def PAdicInhomogeneousLittlewoodConjecture : Prop :=
  ∀ (p : ℕ), Nat.Prime p →
    ∀ (α : ℝ), Irrational α →
      ∀ (n₀ : ℤ) (γ : ℝ),
        Filter.liminf
          (fun n : ℕ =>
            (n : ℝ) * pseudoAbs (fun ℓ => p ^ ℓ) ((n : ℤ) - n₀) * distInt ((n : ℝ) * α - γ))
          Filter.atTop = 0

end TruthMines.MixedInhomogeneousLittlewood
