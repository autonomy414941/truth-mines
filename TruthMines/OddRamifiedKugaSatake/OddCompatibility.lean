module

public import TruthMines.OddRamifiedKugaSatake.OddPeriods
public import TruthMines.OddRamifiedKugaSatake.Reparametrize
public import TruthMines.OddRamifiedKugaSatake.TraceTwist
public import TruthMines.OddRamifiedKugaSatake.NoSimilarity

/-!
# Sharp tensor compatibility at any prescribed finite set of inert odd primes

For a single ternary space with all the requested local division
factors and exact real multiplication periods, the two actual
Kuga–Satake tensors require exactly two terms. Even arbitrary rational
changes of the vector input cannot reduce this to a single term.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM CliffordAlgebra Descent
open scoped QuadraticAlgebra

/-- A family of periods of K3 type in which the two-term bound is
attained. No single pair of linear maps works, with or without the
weight-one Hodge condition and even allowing a change of variables. -/
theorem odd_compatibility (P : Finset ℕ) (hne : P.Nonempty)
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
      original (ternary u) v₁ ≠ 0 ∧ changed (ternary u) v₀ ≠ 0 ∧
      ∀ D : Period (ternary u), D.toFrame.NegativeComplement ∧ D.target.NegativeComplement ∧
        ∀ e d : Six, original (ternary u) e ≠ 0 → changed (ternary u) d ≠ 0 →
          TwoTerms D.toFrame D.target e d ∧
          ∀ (f : Six ≃ₗ[ℚ] Six)
            (L : even (changed (ternary u)) →ₗ[ℚ] even (original (ternary u)))
            (F : even (original (ternary u)) →ₗ[ℚ] even (changed (ternary u))),
            ¬ ∀ x c, Spin.kappa (original (ternary u)) e x c =
              L (Spin.kappa (changed (ternary u)) d (f x) (F c)) := by
  obtain ⟨u, hd, hi, hn, ⟨i, hi'⟩, hl, hD, _, _, h⟩ := odd_periods P hne hP
  refine ⟨u, hd, hi, hn, ⟨i, hi'⟩, hl, hD, ?_, ?_, fun D => ?_⟩
  · rw [original_v₁]
    norm_num
  · rw [changed_v₀]
    norm_num
  obtain ⟨hp, ht, _⟩ := h D
  refine ⟨hp, ht, fun e d he hd' => ⟨D.optimal_pair hp ht e hd', fun f L F hh => ?_⟩⟩
  exact no_similarity hn i f
    (reparametrized f (normalize (ternary u) Weights.principal) he hd' L F hh)

end KS

end TruthMines.OddRamifiedKugaSatake
