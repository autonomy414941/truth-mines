import TruthMines.Frontier
import TruthMines.RamanujanTauPrimeValuesAndAbcBounds.HyperellipticLatticeBarriers

/-!
# Frontier Registry for Prime Values of Ramanujan's `τ`-Function and `abc` Bounds

Registers four settled propositions (including one formal refutation of sub-`13/22` hyperelliptic
lattice relaxation bounds) and four open frontier conjectures around Lehmer's `τ(n) ≠ 0` conjecture,
Xiong (`arXiv:2311.12073v4`), and Angdinata, Chen, Ono et al. (`arXiv:2603.29970v3`).
-/

set_option autoImplicit false

namespace TruthMines.RamanujanTauPrimeValuesAndAbcBounds

/-! ## Settled questions (proved or formally refuted in this package) -/

/-- Unconditional odd-square parity characterization `Odd (τ(n)) ↔ ∃ k, n = (2k + 1)^2` on the
canonical `q`-product `ramanujanTau` (`Proposition 6` of `arXiv:2603.29970v3` and `arXiv:2311.12073v4`). -/
@[open_question, search_keys "ramanujanTau" "Proposition 6" "odd square" "2603.29970" "2311.12073"]
def RamanujanTauOddSquareParity : Prop :=
  ∀ n : ℕ, Odd (ramanujanTau n) ↔ ∃ k : ℕ, n = (2 * k + 1) ^ 2

theorem ramanujanTauOddSquareParity_settled : RamanujanTauOddSquareParity :=
  odd_ramanujanTau_iff_exists_odd_sq

/-- Universal fixed-layer `abc` upper bound `S_k(X) = O_{k, η}(X^{2/9 + η})` across all even
prime-power layers `k ≥ 1`, simultaneously upgrading `k = 1` from `O(X^{13/22})` (`4/9 + η` on `E_2`)
and breaking Xiong's `O(X^{1/2})` Thue bound on every fixed layer `k ≥ 3`. -/
@[open_question, search_keys "Ramanujan tau" "prime values" "2603.29970" "2/9" "Cassini"]
def RamanujanTauAbcAllLayersTwoNinthsBound : Prop :=
  AbcConjecture →
    ∀ (τ : ℕ → ℤ), IsWeightTwelveHeckeEigenSeq τ →
      ∀ k : ℕ, 1 ≤ k →
        ∀ η : ℝ, 0 < η →
          ∃ C : ℝ, 0 < C ∧
            ∀ X : ℝ, 1 ≤ X →
              (tauLayerPrimeValueCount τ k X : ℝ) ≤ C * X ^ ((2 : ℝ) / 9 + η)

theorem ramanujanTauAbcAllLayersTwoNinthsBound_settled :
    RamanujanTauAbcAllLayersTwoNinthsBound :=
  fun hAbc _ hH k hk η hη ↦ abc_all_layers_prime_value_count_bound hAbc hH k hk η hη

/-- Upgrade of `Theorem 1` of Angdinata, Chen, Ono et al. (`arXiv:2603.29970v3`) from
`S(X) = O(X^{13/22})` to `S(X) = O(X^{1/2} log X)` under the same `abc` and higher-layer inputs
(with `Proposition 6` proved unconditionally and Xiong's bound invoked only for `k ≥ 4`). -/
@[open_question, search_keys "ABC implies that Ramanujan's tau function misses almost all primes" "2603.29970" "13/22" "X^{1/2}"]
def RamanujanTauTheoremOneHalfLogUpgrade : Prop :=
  AbcConjecture →
    IsWeightTwelveHeckeEigenSeq ramanujanTau →
      NoUnitValuesAfterOne ramanujanTau →
        XiongPropositionNine ramanujanTau →
          ∃ X_start C_total : ℝ, 2 ≤ X_start ∧ 0 < C_total ∧
            ∀ X : ℝ, X_start ≤ X →
              (tauPrimeValueCount ramanujanTau X : ℝ) ≤
                C_total * X ^ ((1 : ℝ) / 2) * Real.log X

theorem ramanujanTauTheoremOneHalfLogUpgrade_settled :
    RamanujanTauTheoremOneHalfLogUpgrade :=
  ramanujanTau_theorem_one_log_upgrade

/-- Candidate sub-`13/22` power bound on the `Lemma 11` hyperelliptic curve lattice relaxation
`N_2(X)` (formally refuted below by our `Ω(X^{13/22})` box construction). -/
@[open_question, search_keys "hyperelliptic twists" "2603.29970" "Lemma 11" "13/22" "x^11 - y^2"]
def HyperellipticLatticeRelaxationSubThirteenTwentySecondsClaim : Prop :=
  ∃ θ : ℝ, θ < (13 : ℝ) / 22 ∧
    ∃ X_min C : ℝ, 0 < C ∧
      ∀ X : ℝ, X_min ≤ X → (firstHyperellipticBoxCount X : ℝ) ≤ C * X ^ θ

theorem hyperellipticLatticeRelaxationSubThirteenTwentySecondsClaim_refuted :
    ¬ HyperellipticLatticeRelaxationSubThirteenTwentySecondsClaim := by
  rintro ⟨θ, hθ, hex⟩
  exact no_sub_thirteen_twentySeconds_bound_on_first_lattice hθ hex

/-! ## Open frontier conjectures -/

/-- **Lehmer's Nonvanishing Conjecture (1947)**: `τ(n) ≠ 0` for all `n ≥ 1`
(`RamanujanTau.lehmer_ramanujan_tau`). -/
@[open_question, search_keys "Lehmer's conjecture" "Ramanujan's tau function" "lehmer_ramanujan_tau" "1947"]
def LehmerRamanujanTauNonvanishingConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ramanujanTau n ≠ 0

/-- **Folklore Prime-Values Infinitude Conjecture** (Lehmer 1965; Lygeros–Rozier 2013;
`arXiv:2603.29970v3` Section 1): infinitely many primes arise as `|τ(n)|`. -/
@[open_question, search_keys "primality of Ramanujan's tau-function" "2603.29970" "2311.12073" "251^2"]
def RamanujanTauInfinitelyManyPrimeValuesConjecture : Prop :=
  ∀ N : ℕ, ∃ n ℓ : ℕ, N ≤ ℓ ∧ 1 ≤ n ∧ ℓ.Prime ∧ |ramanujanTau n| = (ℓ : ℤ)

/-- **Unconditional Zero-Density Prime-Values Conjecture**: `S(X) = o(X / log X)` unconditionally
(without assuming `AbcConjecture`), closing Xiong's remaining `2/11` density window in the four
residue classes `ℓ ≡ 1, 3, 5, 22 (mod 23)` (`arXiv:2311.12073v4`). -/
@[open_question, search_keys "Boyuan Xiong" "Prime values of Ramanujan's tau function" "2311.12073" "2/11"]
def RamanujanTauUnconditionalZeroDensityPrimesConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ X_start : ℝ, 2 ≤ X_start ∧
      ∀ X : ℝ, X_start ≤ X →
        (tauPrimeValueCount ramanujanTau X : ℝ) ≤ ε * (X / Real.log X)

/-- **Sato–Tate `X^{1/11} / (log X)^2` True-Order Conjecture** (`arXiv:2603.29970v3`, Section 4):
`S(X) ≍ X^{1/11} / (log X)^2` as `X → ∞`. -/
@[open_question, search_keys "expected order of S(X)" "2603.29970" "X^{1/11}" "(log X)^2" "Sato-Tate"]
def RamanujanTauSatoTateOneEleventhOrderConjecture : Prop :=
  ∃ X_start C_low C_high : ℝ, 2 ≤ X_start ∧ 0 < C_low ∧ 0 < C_high ∧
    ∀ X : ℝ, X_start ≤ X →
      C_low * (X ^ ((1 : ℝ) / 11) / (Real.log X) ^ 2) ≤
        (tauPrimeValueCount ramanujanTau X : ℝ) ∧
      (tauPrimeValueCount ramanujanTau X : ℝ) ≤
        C_high * (X ^ ((1 : ℝ) / 11) / (Real.log X) ^ 2)

end TruthMines.RamanujanTauPrimeValuesAndAbcBounds
