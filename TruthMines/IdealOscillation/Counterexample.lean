module

public import TruthMines.IdealOscillation.Even

/-!
# An ideal whose own Stanley depths fail to stabilize

For every sufficiently large ordinary power of one fixed proper
nonzero monomial ideal, attaining a fixed Stanley depth threshold
is equivalent to the power being odd.
-/

@[expose] public section

namespace TruthMines.IdealOscillation

open StanleyPowers StanleyIdeal

private theorem clamp_family {W : Type} [Fintype W] {D : Set (Finset W)}
    (k : ℕ) (x : W → ℕ) : clamp (cap k) x ∈ family D ↔ x ∈ family D := by
  have he : supp (clamp (cap k) x) = supp x := by
    ext i
    simp [clamp,cap]
  exact (show supp (clamp (cap k) x) ∈ D ↔ supp x ∈ D by rw [he])

private theorem finite_power {W : Type} [Fintype W] [DecidableEq W] (J : Marker W)
    (k : ℕ) : ∃ P, AnalyticSpread.Decomposes (ordinary (ideal J) k) P := by
  apply finite_spaces (M := cap k)
  intro x
  have ha : left (clamp (cap k) x) ∈ tagA J ↔ left x ∈ tagA J :=
    clamp_family (D := J.D) k (left (left x))
  have hb : left (clamp (cap k) x) ∈ tagB J ↔ left x ∈ tagB J :=
    clamp_family (D := J.D) k (right (left x))
  have he : right (clamp (cap k) x) = clamp (cap k) (right x) := rfl
  rw [power_iff, power_iff, Rule, Rule, he, clamp_quota,clamp_needA,clamp_needB,ha,hb]

/-- On one fixed variable set, a nonzero proper monomial ideal has
finite decompositions at every power. For all sufficiently large k,
its k-th power admits a decomposition with at least d free variables
in each space if and only if k is odd. -/
theorem ideal_oscillation :
    ∃ (X : Type) (_ : Fintype X) (I : Set (X → ℕ)) (d K : ℕ),
      I.Nonempty ∧ 0 ∉ I ∧ Upper I ∧
      (∀ k : ℕ, ∃ P, AnalyticSpread.Decomposes (ordinary I k) P) ∧
      ∀ k : ℕ, K ≤ k →
        ((∃ P, AnalyticSpread.Decomposes (ordinary I k) P ∧ ∀ p ∈ P, d ≤ p.free.card) ↔
          k%2 = 1) := by
  obtain ⟨W, _, _, ⟨J⟩⟩ := marker_exists
  obtain ⟨hn,h₀,hu⟩ := ideal_ok J
  refine ⟨Vars W,inferInstance,ideal J,threshold J,2*2^Fintype.card W+1,
    hn,h₀,hu,finite_power J,fun k hk => ⟨?_,odd_deep J⟩⟩
  intro hd
  by_contra he
  have := even_bound (J := J) (show k%2 = 0 by omega) hd
  omega

end TruthMines.IdealOscillation
