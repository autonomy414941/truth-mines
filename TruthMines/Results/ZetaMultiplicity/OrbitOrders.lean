module

public import TruthMines.Results.ZetaMultiplicity.CriticalOrders
public import TruthMines.Results.ZetaMultiplicity.FieldActions
public import TruthMines.Results.ZetaMultiplicity.WreathDensity

/-!
# High orders detected by field automorphisms and factor permutations

The linear character counts give pointwise minorants. Using the same
minorants for both the global count and short intervals gives the
critical-line conclusions for any continuation of the zeta series.
-/

@[expose] public noncomputable section

open Finset Filter TruthMines.Core.NumberTheory ERH
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    {Z : ℂ → ℂ}

/-- For q = 2^f, field conjugacy of step r gives the threshold (f/r)(q+1). -/
theorem Split.field_orders (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    {f r d : ℕ} (hf : 3 ≤ f) (hq : Fintype.card F = 2^f) (hr : 0 < r)
    (hd : r*d = f)
    (he : ∀ a : Fˣ, IsConj (ρ (upper a 0)) (ρ (upper (a ^ (2^r)) 0)))
    (hZ : IsDedekindZeta M Z) :
    ((Fintype.card F : ℝ)+1) * Nat.totient (Fintype.card Fˣ) /
      (2*((Fintype.card Fˣ : ℝ)*Fintype.card F)) ≤
      liminf (proportion M (d * (Fintype.card F+1))) atTop ∧
    Frequent Z (d * (Fintype.card F+1)) := by
  have hc := field_certificate ρ hρ hf hq hr hd he
  refine ⟨hc.trans (certified_le _ _), frequent_of_certified _ hZ (lt_of_lt_of_le ?_ hc)⟩
  have ht := Nat.totient_pos.mpr (Fintype.card_pos (α := Fˣ))
  positivity

/-- Distinct principal-series choices up to inversion give the threshold n! (q+1)^n. -/
theorem Wreath.permutation_orders {n : ℕ}
    (ρ : (Fin n → SL(2,F)) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (hp : ∀ (σ : Equiv.Perm (Fin n)) g, IsConj (ρ g) (ρ (g ∘ σ)))
    (hn : 2*n + 2 ≤ Fintype.card F) (hZ : IsDedekindZeta M Z) :
    ((Fintype.card F : ℝ)+1)^n *
      ((∏ j ∈ range n, (Fintype.card Fˣ - (2*j+1)) : ℕ) : ℝ) /
      (2^n * ((Fintype.card Fˣ : ℝ) * Fintype.card F)^n) ≤
      liminf (proportion M (n.factorial * (Fintype.card F+1)^n)) atTop ∧
    Frequent Z (n.factorial * (Fintype.card F+1)^n) := by
  have hc := certificate ρ hρ hp
  refine ⟨hc.trans (certified_le _ _), frequent_of_certified _ hZ (lt_of_lt_of_le ?_ hc)⟩
  have ht : 0 < ∏ j ∈ range n, (Fintype.card Fˣ - (2*j+1)) := by
    apply prod_pos
    intro j hj
    rw [mem_range] at hj
    rw [Split.card_field F] at hn
    omega
  positivity

end TruthMines.ZetaMultiplicity
