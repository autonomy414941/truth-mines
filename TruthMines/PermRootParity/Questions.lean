import TruthMines.Frontier
import TruthMines.PermRootParity.SufficiencyClassification

/-!
# Named Questions and Frontier for the Parity of `k`-th Roots of Permutations

This module registers the settled theorems resolving Conjecture 1.4 of L. M. Rivera,
*"On the parity of $k$th roots of permutations"* (`arXiv:2611.38356v1`, November 2026),
together with the exact `p`-adic valuation theorem, smooth-exponent and small-`c` zero
classifications, the complete universal sufficiency classification
`SignedRootSufficiencyExactSet` (`c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`), the canonical product zero
classification `CanonicalProductSignedRootZeros`, and the remaining open unrepresentability
conjecture for `#frontier` and `#frontier_json`.
-/

set_option autoImplicit false

namespace TruthMines.PermRootParity

/-! ## Settled questions -/

/-- **Conjecture 1.4 of L. M. Rivera** (`arXiv:2611.38356v1`, Section 1):
For every positive even integer `k` and every `c ≥ 2`, vanishing of the signed root enumerator
`signedRootCount k c = 0` forces `c * (c - 1) ∣ k` (proved in `MainTheorems.lean` via
`signedRootCount_eq_zero_dvd`). -/
@[open_question, search_keys "2611.38356" "parity of kth roots of permutations" "signedRootCount_eq_zero_dvd"]
def RiveraSignedRootDivisibility : Prop :=
  ∀ k c : ℕ, 0 < k → Even k → 2 ≤ c → signedRootCount k c = 0 → c * (c - 1) ∣ k

theorem riveraSignedRootDivisibility_proved : RiveraSignedRootDivisibility :=
  fun _ _ hk _ hc hT => signedRootCount_eq_zero_dvd hk hc hT

/-- **Exact `p`-adic Valuation of `signedRootCount` at Prime-Power Multiples**
(developed here via Artin–Hasse factorization of `signedRootEGF` to settle Conjecture 1.4 of
`arXiv:2611.38356v1`):
For every positive integer `k` and prime `p`, whenever `p ^ (padicValNat p k + 1)` divides
either `c` (`c ≥ 1`) or `c - 1` (`c ≥ 2`), `signedRootCount k c` is nonzero and its exact
`p`-adic valuation equals `ν_p(c!) + pValFloor p (ν_p(k)) (c / p ^ (ν_p(k) + 1))`. -/
@[open_question, search_keys "2611.38356" "Artin-Hasse" "signed number of solutions"]
def SignedRootExactPadicValuation : Prop :=
  ∀ (k c p : ℕ) [Fact p.Prime], 0 < k →
    (1 ≤ c → p ^ (padicValNat p k + 1) ∣ c →
      signedRootCount k c ≠ 0 ∧
        (padicValInt p (signedRootCount k c) : ℤ) =
          (padicValNat p (Nat.factorial c) : ℤ) +
            pValFloor p (padicValNat p k) (c / p ^ (padicValNat p k + 1))) ∧
    (2 ≤ c → p ^ (padicValNat p k + 1) ∣ c - 1 →
      signedRootCount k c ≠ 0 ∧
        (padicValInt p (signedRootCount k c) : ℤ) =
          (padicValNat p (Nat.factorial c) : ℤ) +
            pValFloor p (padicValNat p k) (c / p ^ (padicValNat p k + 1)))

theorem signedRootExactPadicValuation_proved : SignedRootExactPadicValuation := by
  intro k c p _ hk
  exact ⟨fun hc hdvd => padicValInt_signedRootCount_eq_of_dvd hk hc hdvd,
    fun hc hdvd => padicValInt_signedRootCount_eq_of_dvd_sub_one hk hc hdvd⟩

/-- **Exact Zero Classification for `{2, 3}`-Smooth Exponents**
(stated in Section 1 and proved via Table 1 in Section 4 of `arXiv:2611.38356v1`; proved here
without table enumeration via `signedRootCount_eq_zero_dvd` and `signedRootCount_eq_zero_of_dvd_small`):
For every `a ≥ 1`, `b ≥ 0`, and `c ≥ 2`, `signedRootCount (2 ^ a * 3 ^ b) c = 0` holds if and
only if `c = 2`, or `c = 3` with `b ≥ 1`, or `c = 4` with `a ≥ 2` and `b ≥ 1`, or `c = 9` with
`a ≥ 3` and `b ≥ 2`. -/
@[open_question, search_keys "2611.38356" "parity of kth roots of permutations" "consecutive smooth numbers"]
def TwoThreeSmoothSignedRootZeros : Prop :=
  ∀ a b c : ℕ, 1 ≤ a → 2 ≤ c →
    (signedRootCount (2 ^ a * 3 ^ b) c = 0 ↔
      c = 2 ∨ (c = 3 ∧ 1 ≤ b) ∨ (c = 4 ∧ 2 ≤ a ∧ 1 ≤ b) ∨ (c = 9 ∧ 3 ≤ a ∧ 2 ≤ b))

theorem twoThreeSmoothSignedRootZeros_proved : TwoThreeSmoothSignedRootZeros :=
  fun _ _ _ ha hc => signedRootCount_two_three_smooth_eq_zero_iff ha hc

/-- **Exact Divisibility Equivalence for Small `c`**
(recorded for `c ≤ 40` in the caption of Table 2, Section 4 of `arXiv:2611.38356v1`, and proved
conceptually here via the complementary missing-divisor factorization in `Recurrence.lean` and
`signedRootCount_eq_zero_dvd` in `MainTheorems.lean`):
For every positive integer `k` and every `c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`,
`signedRootCount k c = 0` holds if and only if `c * (c - 1) ∣ k`. -/
@[open_question, search_keys "2611.38356" "parity of kth roots of permutations" "signed root enumerator"]
def SmallSufficiencySignedRootZeros : Prop :=
  ∀ k c : ℕ, 0 < k → c ∈ ({2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ) →
    (signedRootCount k c = 0 ↔ c * (c - 1) ∣ k)

theorem smallSufficiencySignedRootZeros_proved : SmallSufficiencySignedRootZeros :=
  fun _ _ hk hc => signedRootCount_eq_zero_iff_dvd_of_mem_small hk hc

/-- **Exact Set of Universally Sufficient Values of `c`**
(settling the universal sufficiency classification for Conjecture 1.4 of `arXiv:2611.38356v1`):
For every `c ≥ 2`, divisibility `c * (c - 1) ∣ k` implies `signedRootCount k c = 0` for every
positive integer `k` if and only if `c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`. -/
@[open_question, search_keys "2611.38356" "parity of kth roots of permutations" "signed root enumerator"]
def SignedRootSufficiencyExactSet : Prop :=
  ∀ c : ℕ, 2 ≤ c →
    ((∀ k : ℕ, 0 < k → c * (c - 1) ∣ k → signedRootCount k c = 0) ↔
      c ∈ ({2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ))

theorem signedRootSufficiencyExactSet_proved : SignedRootSufficiencyExactSet :=
  fun _ hc => forall_dvd_signedRootCount_eq_zero_iff hc

/-- **Canonical Product Zero Classification (`k = c * (c - 1)`)**:
For every `c ≥ 2`, the signed root enumerator at the minimal admissible exponent `k = c * (c - 1)`
vanishes (`signedRootCount (c * (c - 1)) c = 0`) if and only if
`c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`. -/
@[open_question, search_keys "2611.38356" "parity of kth roots of permutations" "canonical product signed root zeros"]
def CanonicalProductSignedRootZeros : Prop :=
  ∀ c : ℕ, 2 ≤ c →
    (signedRootCount (c * (c - 1)) c = 0 ↔
      c ∈ ({2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ))

theorem canonicalProductSignedRootZeros_proved : CanonicalProductSignedRootZeros :=
  fun _ hc => signedRootCount_mul_pred_eq_zero_iff hc

/-! ## Open next question in the vein -/

/-- **Unrepresentability Characterization of Zeros of `signedRootCount`**:
For all positive `k` and `c ≥ 2`, does `signedRootCount k c = 0` hold if and only if neither `c`
nor `c - 1` can be written as a sum of positive non-divisors of `k`? The reverse direction is
proved in `Recurrence.lean` as `signedRootCount_eq_zero_of_unrepresentable`. -/
@[open_question, search_keys "2611.38356" "parity of kth roots of permutations" "signed root enumerator"]
def SignedRootUnrepresentabilityCharacterization : Prop :=
  ∀ k c : ℕ, 0 < k → 2 ≤ c →
    (signedRootCount k c = 0 ↔
      (¬ ∃ l : List ℕ, (∀ d ∈ l, 1 ≤ d ∧ ¬ d ∣ k) ∧ l.sum = c) ∧
      (¬ ∃ l : List ℕ, (∀ d ∈ l, 1 ≤ d ∧ ¬ d ∣ k) ∧ l.sum = c - 1))

end TruthMines.PermRootParity
