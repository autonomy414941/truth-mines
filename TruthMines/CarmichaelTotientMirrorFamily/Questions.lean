import TruthMines.Frontier
import TruthMines.CarmichaelTotientMirrorFamily.DichotomyCollapseAndSierpinskiResolution

/-!
# Named Questions and Frontier for Carmichael's Totient Conjecture on the Mirror Family `X_{2^s q}`

Registers the machine-checked resolution of **Open Problem 16** and **Open Problem 16(a)** of
T.-X. He, *"The Family `X_{q p^s}` for Distinct Primes `q, p` in Connection with Carmichael's
Totient Conjecture"* (`arXiv:2610.34808`, October 2026, §5.4 & Table 3), together with the
Euler-horizon non-monotonicity theorem refuting monotonicity of `s ↦ |X_{2^s q}|` at He's Table-2
prime `q = 31` (`|X_{2^39 ⋅ 31}| = 33 > 32 = |X_{2^40 ⋅ 31}|`).

Note on classical prior art: V. L. Klee (*Bull. Amer. Math. Soc.* 53 (1947), 1183–1186) already
proved that any `k` with `|X_k| = 1` satisfies `21 ∣ k`, which implies `|X_{2^s q}| ≠ 1` (He's
Open Problem 16(b)) and `|X_{q p^s}| ≠ 1`; accordingly, `mirror_family_card_ne_one` and
`distinct_primes_totient_fiber_card_ne_one` are proved in
`DichotomyCollapseAndSierpinskiResolution.lean` as self-contained consequences of the dyadic-tower
formula rather than registered here as standalone frontier novelties. Likewise, N. S. Mendelsohn
(*Math. Mag.* 49 (1976), 37–39) introduced the `2^64 - 1` covering argument for nontotients
`X_{2^s q} = ∅`, which here combines with our new one-step escape and dichotomy-collapse equivalence
to settle Open Problem 16(a).
-/

set_option autoImplicit false

namespace TruthMines.CarmichaelTotientMirrorFamily

/-! ## Settled questions -/

/-- **Exact Dyadic-Tower and Fermat-Binary Master Formula for `X_{2^s q}`**
(resolving the structural characterization of T.-X. He, `arXiv:2610.34808`, §5.4, Open Problem 16,
across all exponents `s ≥ 1` and all odd primes `q`, including all Fermat primes `q = F_j`):
1. Every odd `F` satisfies `φ(F) = 2^d` iff `fermatBitValid d` and `F = fermatProduct d`, with
   Euler's `F_5 = 2^32 + 1` phase transition `oddTotientFiberFinset (2 ^ 32) = ∅`.
2. For every odd prime `q` and every `s ≥ 1`,
   `|X_{2^s q}| = 2 * oddMirrorCardFormula s q + ∑_{t ∈ [1, s - 1]} oddMirrorCardFormula t q`. -/
@[open_question, search_keys "2610.34808" "Open Problem 16" "Carmichael totient mirror family X_{2^s q}"]
def CarmichaelMirrorFamilyMasterFormula : Prop :=
  (∀ F d : ℕ, (F % 2 = 1 ∧ F.totient = 2 ^ d) ↔ (fermatBitValid d ∧ F = fermatProduct d)) ∧
  (¬ (fermatNumber 5).Prime ∧ oddTotientFiberFinset (2 ^ 32) = ∅) ∧
  (∀ s q : ℕ, q.Prime → q % 2 = 1 → 1 ≤ s →
    (totientFiberFinset (2 ^ s * q)).card =
      2 * oddMirrorCardFormula s q +
        (Finset.Icc 1 (s - 1)).sum (fun t => oddMirrorCardFormula t q))

theorem carmichaelMirrorFamilyMasterFormula_proved :
    CarmichaelMirrorFamilyMasterFormula :=
  ⟨fun _ _ => odd_totient_eq_two_pow_iff,
   oddTotient_two_pow_thirtyTwo_empty,
   fun _ _ hq hq_odd hs => mirror_family_master_card_eq hq hq_odd hs⟩

/-- **Unconditional Resolution of He's Open Problem 16(a): One-Step Escape and Complete `{0, 2}`
Dichotomy Collapse**
(T.-X. He, `arXiv:2610.34808`, §5.4, Open Problem 16(a)):
1. One-step escape: whenever `X_{2^s q} ≠ ∅` for an odd prime `q` and `s ≥ 1`, every strictly
   larger exponent `s' > s` satisfies `3 ≤ |X_{2^{s'} q}|` (so no odd prime `q` can ever realize
   `|X_{2^s q}| = 2` without escaping `{0, 2}` at `s + 1`).
2. Complete dichotomy collapse: `(∀ s ≥ 1, |X_{2^s q}| ∈ {0, 2}) ↔ (∀ s ≥ 1, X_{2^s q} = ∅)`.
3. Explicit coprime congruence realization: every prime
   `q ≡ 15511380746462593381 [MOD 2^64 - 1]` satisfies `X_{2^s q} = ∅` for all `s ≥ 1`, yielding
   infinitely many odd primes `q` with `∀ s ≥ 1, |X_{2^s q}| ∈ {0, 2}` (all identically `0`). -/
@[open_question, search_keys "2610.34808" "Open Problem 16(a)" "mirror family zero or two dichotomy collapse"]
def CarmichaelMirrorDichotomyCollapseResolution : Prop :=
  (∀ q s s' : ℕ, q.Prime → q % 2 = 1 → 1 ≤ s → s < s' →
    (totientFiberFinset (2 ^ s * q)).Nonempty →
    3 ≤ (totientFiberFinset (2 ^ s' * q)).card) ∧
  (∀ q : ℕ, q.Prime → q % 2 = 1 →
    ((∀ s : ℕ, 1 ≤ s →
      (totientFiberFinset (2 ^ s * q)).card = 0 ∨
      (totientFiberFinset (2 ^ s * q)).card = 2) ↔
     (∀ s : ℕ, 1 ≤ s → totientFiberFinset (2 ^ s * q) = ∅))) ∧
  (∀ q : ℕ, q.Prime →
    q ≡ sierpinskiMirrorResidue [MOD sierpinskiMirrorModulus] →
    q % 2 = 1 ∧ ∀ s : ℕ, 1 ≤ s → totientFiberFinset (2 ^ s * q) = ∅) ∧
  Set.Infinite {q : ℕ | q.Prime ∧ q % 2 = 1 ∧
    ∀ s : ℕ, 1 ≤ s →
      (totientFiberFinset (2 ^ s * q)).card = 0 ∨
      (totientFiberFinset (2 ^ s * q)).card = 2}

theorem carmichaelMirrorDichotomyCollapseResolution_proved :
    CarmichaelMirrorDichotomyCollapseResolution :=
  ⟨fun _ _ _ hq hq_odd hs hss' hne =>
    mirror_family_next_step_card_ge_three hq hq_odd hs hss' hne,
   fun _ hq hq_odd => mirror_family_zero_or_two_iff_always_empty hq hq_odd,
   fun _ hq hmod => mirror_family_empty_of_sierpinski_modEq hq hmod,
   infinite_primes_mirror_family_zero_or_two⟩

/-- **Pre-Horizon Linear Growth, Post-Horizon Permanent Floor, and Strict Euler-Horizon
Non-Monotonicity of `s ↦ |X_{2^s q}|` at He's Table-2 Prime `q = 31`**
(advancing T.-X. He, `arXiv:2610.34808`, §5.3–5.4 & Table 2):
1. Whenever `(2^a q + 1)` is prime (`a ≥ 1`), `d + 2 ≤ |X_{2^{a + d} q}|` for all `d < 32`, and
   `32 ≤ |X_{2^s q}|` permanently for all `s ≥ a + 32`.
2. For He's Table-2 prime `q = 31` (which satisfies `|X_{2^s ⋅ 31}| = 0` for `1 ≤ s ≤ 4`):
   `|X_{2^s ⋅ 31}| = 0` for `1 ≤ s ≤ 7`, `|X_{2^s ⋅ 31}| = s - 6` for `8 ≤ s ≤ 39`,
   `|X_{2^39 ⋅ 31}| = 33`, and `|X_{2^40 ⋅ 31}| = 32 < 33 = |X_{2^39 ⋅ 31}|`, proving that
   `s ↦ |X_{2^s q}|` is strictly non-monotone across Euler's `F_5 = 2^32 + 1` threshold. -/
@[open_question, search_keys "2610.34808" "X_{2^s q} non-monotone" "Euler Fermat horizon totient fiber"]
def CarmichaelMirrorEulerHorizonNonMonotonicity : Prop :=
  (∀ q a d : ℕ, q.Prime → q % 2 = 1 → 1 ≤ a → (2 ^ a * q + 1).Prime → d < 32 →
    d + 2 ≤ (totientFiberFinset (2 ^ (a + d) * q)).card) ∧
  (∀ q a s : ℕ, q.Prime → q % 2 = 1 → 1 ≤ a → (2 ^ a * q + 1).Prime → a + 32 ≤ s →
    32 ≤ (totientFiberFinset (2 ^ s * q)).card) ∧
  (∀ s : ℕ, 1 ≤ s → s ≤ 7 → (totientFiberFinset (2 ^ s * 31)).card = 0) ∧
  (∀ s : ℕ, 8 ≤ s → s ≤ 39 → (totientFiberFinset (2 ^ s * 31)).card = s - 6) ∧
  (totientFiberFinset (2 ^ 39 * 31)).card = 33 ∧
  (totientFiberFinset (2 ^ 40 * 31)).card = 32 ∧
  (∃ q s : ℕ, q.Prime ∧ q % 2 = 1 ∧ 1 ≤ s ∧
    (totientFiberFinset (2 ^ (s + 1) * q)).card <
      (totientFiberFinset (2 ^ s * q)).card)

theorem carmichaelMirrorEulerHorizonNonMonotonicity_proved :
    CarmichaelMirrorEulerHorizonNonMonotonicity :=
  ⟨fun _ _ _ hq hq_odd ha hℓ hd =>
    mirror_family_linear_growth_below_fermat_horizon hq hq_odd ha hℓ hd,
   fun _ _ _ hq hq_odd ha hℓ hs =>
    mirror_family_permanent_floor_above_fermat_horizon hq hq_odd ha hℓ hs,
   thirtyOne_mirror_exact_trajectory.1,
   thirtyOne_mirror_exact_trajectory.2.1,
   thirtyOne_mirror_exact_trajectory.2.2.1,
   thirtyOne_mirror_exact_trajectory.2.2.2,
   mirror_family_euler_horizon_non_monotone⟩

/-! ## Open next questions in the vein -/

/-- **Carmichael's Totient Function Conjecture**
(R. D. Carmichael 1907 & 1922; R. K. Guy, *Unsolved Problems in Number Theory*, Problem B39):
For every positive integer `k ≥ 1`, the totient fiber `X_k = {n ∈ ℕ : φ(n) = k}` never has
cardinality `1`. -/
@[open_question, search_keys "Carmichael's totient function conjecture" "Guy Problem B39" "totient multiplicity never 1"]
def CarmichaelTotientConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → (totientFiberFinset k).card ≠ 1

/-- **Erdős Problem #51 (Unboundedness of Minimal Totient Preimage Ratio `n_k / k`)**:
Does there exist an infinite set of totient values `k` (with `X_k` nonempty) such that the ratio
`min(X_k) / k` grows above any prescribed natural bound `M`? -/
@[open_question, search_keys "Erdos Problem 51" "smallest n with phi(n) = a" "minimal totient preimage ratio"]
def ErdosMinimalTotientPreimageRatioUnbounded : Prop :=
  ∀ M K₀ : ℕ, ∃ k : ℕ, K₀ ≤ k ∧ 1 ≤ k ∧
    ∃ hne : (totientFiberFinset k).Nonempty,
      M * k < (totientFiberFinset k).min' hne

end TruthMines.CarmichaelTotientMirrorFamily
