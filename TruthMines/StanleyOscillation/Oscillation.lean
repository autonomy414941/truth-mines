module

public import TruthMines.StanleyOscillation.Odd
public import TruthMines.StanleyOscillation.Even

/-!
# Nonconvergence of Stanley depth for quotients by ordinary powers

One fixed proper nonzero monomial ideal on nine variables has
quotient Stanley depth at least two exactly at the odd positive powers.
-/

@[expose] public section

namespace TruthMines.StanleyOscillation

open StanleyPowers AnalyticSpread

/-- The threshold at two alternates at every positive integer. Finite
decompositions exist at all indices, including the even ones. -/
theorem quotient_oscillation :
    ∃ I : Set (V → ℕ), I.Nonempty ∧ 0 ∉ I ∧ Upper I ∧
      ∀ k : ℕ, 0 < k → (∃ P, Decomposes (ordinary I k)ᶜ P) ∧
        ((∃ P, Decomposes (ordinary I k)ᶜ P ∧ ∀ s ∈ P, 2 ≤ s.free.card) ↔ k%2 = 1) := by
  obtain ⟨hne,h₀,hu⟩ := example_ideal
  refine ⟨ideal,hne,h₀,hu,fun k hk => ⟨all_finite k,?_,odd_lower⟩⟩
  rintro ⟨P,hp,hd⟩
  by_contra hn
  obtain ⟨s,hs,hl⟩ := even_upper (by omega) hk P hp
  exact hl.not_ge (hd s hs)

end TruthMines.StanleyOscillation
