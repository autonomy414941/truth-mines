module

public import TruthMines.OddRamifiedKugaSatake.ExactEnd
public import TruthMines.OddRamifiedKugaSatake.Turn
public import TruthMines.OddRamifiedKugaSatake.Signature
public import TruthMines.OddRamifiedKugaSatake.SingleTensor
public import TruthMines.OddRamifiedKugaSatake.ComplexStructure
public import TruthMines.OddRamifiedKugaSatake.OddPrimes
public import TruthMines.OddRamifiedKugaSatake.KappaProducts

/-!
# Odd-ramified K3-type periods and the exact tensor comparison

The nonembedding statement refers to the original transfer. On the
changed transfer one gets an injective isometry into three hyperbolic
planes and a negative line. The transport statement holds for every
admissible period on this same space, and the theorem produces periods
whose entire rational Hodge endomorphism algebra is the real quadratic
field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM CliffordAlgebra
open scoped QuadraticAlgebra

theorem changed_v₀ (u : ℚ) : changed (ternary u) v₀ = -4 := by
  rw [changed_ternary, twist_apply]
  norm_num [v₀]

theorem original_v₁ (u : ℚ) : original (ternary u) v₁ = -2 := by
  rw [original_ternary, transfer_apply]
  norm_num [v₁]

/-- A single rational family with the prescribed odd local factors,
no rational Kummer embedding, exact real multiplication periods, and
rational transport of the standard tensor from the changed form. -/
theorem odd_periods (P : Finset ℕ) (hne : P.Nonempty)
    (hP : ∀ p ∈ P, Poles.Inert p) :
    ∃ u : ℚ, 0 < Spin.disc u ∧
      (∃ i : ternary u →qᵢ ambient ℚ, Function.Injective i) ∧
      (∀ m : ℚ, IsEmpty (original (ternary u) →qᵢ seven m)) ∧
      (∃ i : changed (ternary u) →qᵢ kummer ℚ, Function.Injective i) ∧
      (∀ p, ∀ hp : p ∈ P, letI : Fact p.Prime := ⟨(hP p hp).1⟩
        Nonempty (even (transfer (u : ℚ_[p])) ≃ₐ[ℚ_[p]]
          Spin.Block (2 * (1 + (u : ℚ_[p]))) × Spin.Block (2 * (1 + (u : ℚ_[p])))) ∧
        (∀ x : Spin.D (2 * (1 + (u : ℚ_[p]))), x ≠ 0 → IsUnit x)) ∧
      (∃ D : Period (ternary u), NoExtra D ∧
        ∀ L : Module.End ℚ Six, IsHodge D L ↔ ∃ c : E ℚ, L = fieldMap Six c) ∧
      Function.Injective (Spin.kappa (original (ternary u)) v₁) ∧
      Function.Injective (Spin.kappa (changed (ternary u)) v₀) ∧
      ∀ D : Period (ternary u), D.toFrame.NegativeComplement ∧ D.target.NegativeComplement ∧
        ∀ e : Six, (fun x c => Spin.kappa (original (ternary u)) e x c) ∈
          generated D.toFrame D.target v₀ := by
  obtain ⟨u, hd, hp, hi, _, _, hn, ht, hl⟩ := prescribed_arithmetic P hne hP
  have h₀ : changed (ternary u) v₀ ≠ 0 := by rw [changed_v₀]; norm_num
  have h₁ : original (ternary u) v₁ ≠ 0 := by rw [original_v₁]; norm_num
  obtain ⟨t, hs, ha⟩ := exists_slope (sigma_positive hp)
  refine ⟨u, hd, hi, hn, ht, hl, ⟨periodAt u t ha, no_extra ha hs, exact_endomorphisms ha hs⟩,
    Spin.kappa_injective h₁, Spin.kappa_injective h₀, fun D => ?_⟩
  have hx := period_index hp D.toFrame
  exact ⟨hx, Frame.push_index hx (normalize (ternary u) Weights.principal), D.generated_by_one h₀⟩

end KS

end TruthMines.OddRamifiedKugaSatake
