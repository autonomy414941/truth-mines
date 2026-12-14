import TruthMines.RamanujanTauPrimeValuesAndAbcBounds.SharpAbcLayerExponentsAndTheorem1Upgrade

/-!
# Frontier Registry for Prime Values of Ramanujan's `τ`-Function and `abc` Bounds

Registers three settled propositions and four open frontier conjectures around Lehmer's `τ(n) ≠ 0` conjecture,
Xiong (`arXiv:2311.12073v4`), and Angdinata, Chen, Ono et al. (`arXiv:2603.29970v3`).
-/

set_option autoImplicit false

namespace TruthMines.RamanujanTauPrimeValuesAndAbcBounds

/-! ## Settled questions -/

/-- Unconditional odd-square parity characterization `Odd (τ(n)) ↔ ∃ k, n = (2k + 1)^2` on the
canonical `q`-product `ramanujanTau` (`Proposition 6` of `arXiv:2603.29970v3` and `arXiv:2311.12073v4`). -/
def RamanujanTauOddSquareParity : Prop :=
  ∀ n : ℕ, Odd (ramanujanTau n) ↔ ∃ k : ℕ, n = (2 * k + 1) ^ 2

theorem ramanujanTauOddSquareParity_settled : RamanujanTauOddSquareParity :=
  odd_ramanujanTau_iff_exists_odd_sq

/-- Universal fixed-layer `abc` upper bound `S_k(X) = O_{k, η}(X^{2/9 + η})` across all even
prime-power layers `k ≥ 1`, simultaneously upgrading `k = 1` from `O(X^{13/22})` (`4/9 + η` on `E_2`)
and breaking Xiong's `O(X^{1/2})` Thue bound on every fixed layer `k ≥ 3`. -/
def RamanujanTauAbcAllLayers2Over9Bound : Prop :=
  AbcConjecture →
    ∀ (τ : ℕ → ℤ), IsWeight12HeckeEigenSeq τ →
      ∀ k : ℕ, 1 ≤ k →
        ∀ η : ℝ, 0 < η →
          ∃ C : ℝ, 0 < C ∧
            ∀ X : ℝ, 1 ≤ X →
              (tauLayerPrimeValueCount τ k X : ℝ) ≤ C * X ^ ((2 : ℝ) / 9 + η)

theorem ramanujanTauAbcAllLayers2Over9Bound_settled :
    RamanujanTauAbcAllLayers2Over9Bound :=
  fun hAbc _ hH k hk η hη ↦ abc_all_layers_prime_value_count_bound hAbc hH k hk η hη

/-- Upgrade of `Theorem 1` of Angdinata, Chen, Ono et al. (`arXiv:2603.29970v3`) from
`S(X) = O(X^{13/22})` to `S(X) = O(X^{1/2} log X)` under the same `abc` and higher-layer inputs
(with `Proposition 6` proved unconditionally and Xiong's bound invoked only for `k ≥ 4`). -/
def RamanujanTauTheorem1HalfLogUpgrade : Prop :=
  AbcConjecture →
    IsWeight12HeckeEigenSeq ramanujanTau →
      NoUnitValuesAfterOne ramanujanTau →
        XiongProposition9 ramanujanTau →
          ∃ X_start C_total : ℝ, 2 ≤ X_start ∧ 0 < C_total ∧
            ∀ X : ℝ, X_start ≤ X →
              (tauPrimeValueCount ramanujanTau X : ℝ) ≤
                C_total * X ^ ((1 : ℝ) / 2) * Real.log X

theorem ramanujanTauTheorem1HalfLogUpgrade_settled :
    RamanujanTauTheorem1HalfLogUpgrade :=
  ramanujanTau_theorem_1_log_upgrade

/-! ## Open frontier conjectures -/

/-- **Lehmer's Nonvanishing Conjecture (1947)**: `τ(n) ≠ 0` for all `n ≥ 1`
(`RamanujanTau.lehmer_ramanujan_tau`). -/
def LehmerRamanujanTauNonvanishingConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ramanujanTau n ≠ 0

/-- **Folklore Prime-Values Infinitude Conjecture** (Lehmer 1965; Lygeros–Rozier 2013;
`arXiv:2603.29970v3` Section 1): infinitely many primes arise as `|τ(n)|`. -/
def RamanujanTauInfinitelyManyPrimeValuesConjecture : Prop :=
  ∀ N : ℕ, ∃ n ℓ : ℕ, N ≤ ℓ ∧ 1 ≤ n ∧ ℓ.Prime ∧ |ramanujanTau n| = (ℓ : ℤ)

/-- **Unconditional Zero-Density Prime-Values Conjecture**: `S(X) = o(X / log X)` unconditionally
(without assuming `AbcConjecture`), closing Xiong's remaining `2/11` density window in the four
residue classes `ℓ ≡ 1, 3, 5, 22 (mod 23)` (`arXiv:2311.12073v4`). -/
def RamanujanTauUnconditionalZeroDensityPrimesConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ X_start : ℝ, 2 ≤ X_start ∧
      ∀ X : ℝ, X_start ≤ X →
        (tauPrimeValueCount ramanujanTau X : ℝ) ≤ ε * (X / Real.log X)

/-- **Sato–Tate `X^{1/11} / (log X)^2` True-Order Conjecture** (`arXiv:2603.29970v3`, Section 4):
`S(X) ≍ X^{1/11} / (log X)^2` as `X → ∞`. -/
def RamanujanTauSatoTateOrder1Over11Conjecture : Prop :=
  ∃ X_start C_low C_high : ℝ, 2 ≤ X_start ∧ 0 < C_low ∧ 0 < C_high ∧
    ∀ X : ℝ, X_start ≤ X →
      C_low * (X ^ ((1 : ℝ) / 11) / (Real.log X) ^ 2) ≤
        (tauPrimeValueCount ramanujanTau X : ℝ) ∧
      (tauPrimeValueCount ramanujanTau X : ℝ) ≤
        C_high * (X ^ ((1 : ℝ) / 11) / (Real.log X) ^ 2)

end TruthMines.RamanujanTauPrimeValuesAndAbcBounds
