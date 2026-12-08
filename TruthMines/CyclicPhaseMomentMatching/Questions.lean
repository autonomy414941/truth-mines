import TruthMines.Frontier
import TruthMines.CyclicPhaseMomentMatching.Realizations

set_option autoImplicit false

/-! # Exact Acyclic Order Cost for Cyclic Three-Moment Phase-Type Matching -/

namespace TruthMines.CyclicPhaseMomentMatching

/-- Under either consistent initial-atom convention, a triple of moments with minimal PH order `n`
has minimal acyclic order `n` or `n + 1`. Orders `1` and `2` require no extra phase. For every
`n ≥ 3` some triple has minimal PH order `n` and minimal acyclic order `n + 1` under both
conventions. One example at `n = 3` is `(4, 24, 200)`. -/
@[open_question, search_keys "phase-type distribution" "acyclic moment matching" "Osogami–Harchol-Balter"]
def CyclicPhaseThreeMomentOrderGap : Prop :=
  (∀ (allowAtom : Bool) (n : ℕ), 1 ≤ n → ∀ μ₁ μ₂ μ₃ : ℝ,
    IsMinPHOrder allowAtom n μ₁ μ₂ μ₃ →
      IsMinAPHOrder allowAtom n μ₁ μ₂ μ₃ ∨ IsMinAPHOrder allowAtom (n + 1) μ₁ μ₂ μ₃) ∧
  (∀ (allowAtom : Bool) (μ₁ μ₂ μ₃ : ℝ),
    (MatchesAPH allowAtom 1 μ₁ μ₂ μ₃ ↔ MatchesPH allowAtom 1 μ₁ μ₂ μ₃) ∧
    (MatchesAPH allowAtom 2 μ₁ μ₂ μ₃ ↔ MatchesPH allowAtom 2 μ₁ μ₂ μ₃)) ∧
  (∀ n : ℕ, 3 ≤ n → ∃ μ₁ μ₂ μ₃ : ℝ,
    IsMinPHOrder false n μ₁ μ₂ μ₃ ∧
    IsMinPHOrder true n μ₁ μ₂ μ₃ ∧
    IsMinAPHOrder false (n + 1) μ₁ μ₂ μ₃ ∧
    IsMinAPHOrder true (n + 1) μ₁ μ₂ μ₃) ∧
  (IsMinPHOrder false 3 4 24 200 ∧
    IsMinPHOrder true 3 4 24 200 ∧
    IsMinAPHOrder false 4 4 24 200 ∧
    IsMinAPHOrder true 4 4 24 200)

theorem cyclicPhaseThreeMomentOrderGap_proved : CyclicPhaseThreeMomentOrderGap := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro allowAtom n hn μ₁ μ₂ μ₃ hmin
    exact minAPHOrder_eq_or_succ allowAtom hn hmin
  · intro allowAtom μ₁ μ₂ μ₃
    exact ⟨matchesAPH_iff_matchesPH_one allowAtom μ₁ μ₂ μ₃,
      matchesAPH_iff_matchesPH_two allowAtom μ₁ μ₂ μ₃⟩
  · intro n hn
    have hn_ge3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    let t : ℝ := 1 / ((n : ℝ) - 1)
    have ht0 : 0 < t := div_pos one_pos hn1_pos
    obtain ⟨_, _, h1, h2, h3, h4⟩ := feedbackLoop_min_orders hn ht0 le_rfl
    exact ⟨_, _, _, h1, h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4, _⟩ := witness_three_quarter_separation
    exact ⟨h1, h2, h3, h4⟩

/-- Sharp Bobbio–Horváth–Telek third-moment upper envelope for `n`-phase acyclic phase-type
distributions (`n ≥ 2`, with or without an initial atom at zero) on the compact normalized
second-moment strip `(n + 1) / n ≤ m₂ / m₁^2 ≤ n / (n - 1)`. -/
@[open_question, search_keys "acyclic phase-type" "Bobbio–Horváth–Telek bound" "subset mixtures"]
def AcyclicPhaseCompactStripUpperBound : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (P : PHRep n),
    IsAcyclic P.T → 0 < P.m1 → P.m2 / P.m1 ^ 2 ≤ (n : ℝ) / ((n : ℝ) - 1) →
      P.m3 / P.m1 ^ 3 ≤ aphCapNum n (aphStripT n (P.m2 / P.m1 ^ 2)) / (n : ℝ) ^ 2

theorem acyclicPhaseCompactStripUpperBound_proved : AcyclicPhaseCompactStripUpperBound :=
  fun _ hn P hacyc hm1 hx => aph_compact_strip_upper_bound hn P hacyc hm1 hx

/-- Removing an initial atom at zero while passing from `n`-phase cyclic distributions to
atom-free acyclic distributions always succeeds in at most `n + 2` phases, and on the ratio
boundary `m₁ m₃ = ((n + 2) / (n + 1)) m₂^2` above `(n + 1) / n` the minimal atom-free acyclic
order switches from `n + 1` to `n + 2` at the exact crossover `m₂ / m₁^2 = (n + 5) / (n + 2)`. -/
@[open_question, search_keys "phase-type atom removal" "acyclic order crossover" "thinned Erlang"]
def PhaseTypeAtomRemovalOrderCrossover : Prop :=
  (∀ (n : ℕ), 1 ≤ n → ∀ μ₁ μ₂ μ₃ : ℝ,
    0 < μ₁ → MatchesPH true n μ₁ μ₂ μ₃ → MatchesAPH false (n + 2) μ₁ μ₂ μ₃) ∧
  (∀ (n : ℕ), 1 ≤ n → ∀ μ₁ μ₂ μ₃ : ℝ,
    0 < μ₁ → ((n + 1 : ℝ) / n) < μ₂ / μ₁ ^ 2 →
    μ₁ * μ₃ = ((n + 2 : ℝ) / (n + 1)) * μ₂ ^ 2 →
      IsMinPHOrder true n μ₁ μ₂ μ₃ ∧
      (μ₂ / μ₁ ^ 2 < ((n + 5 : ℝ) / (n + 2)) → IsMinAPHOrder false (n + 1) μ₁ μ₂ μ₃) ∧
      (((n + 5 : ℝ) / (n + 2)) ≤ μ₂ / μ₁ ^ 2 → IsMinAPHOrder false (n + 2) μ₁ μ₂ μ₃)) ∧
  (∀ (n : ℕ), 1 ≤ n → ∃ μ₁ μ₂ μ₃ : ℝ,
    IsMinPHOrder true n μ₁ μ₂ μ₃ ∧ IsMinAPHOrder false (n + 2) μ₁ μ₂ μ₃)

theorem phaseTypeAtomRemovalOrderCrossover_proved : PhaseTypeAtomRemovalOrderCrossover := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn μ₁ μ₂ μ₃ hμ₁ hph
    exact ph_with_atom_matches_atomFree_aph_add_two hn hμ₁ hph
  · intro n hn μ₁ μ₂ μ₃ hμ₁ hx hrat
    exact mixed_boundary_min_atomFree_aph_order hn hμ₁ hx hrat
  · intro n hn
    obtain ⟨h1, h2⟩ := mixed_gap_two_witness_every_order n hn
    exact ⟨1, 4, ((n + 2 : ℝ) / (n + 1)) * 16, h1, h2⟩

end TruthMines.CyclicPhaseMomentMatching
