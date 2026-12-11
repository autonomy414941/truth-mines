import TruthMines.Frontier
import TruthMines.DavenportConstantHomocyclicBounds.SharpenedHomocyclicBounds

/-!
# Named Questions and Frontier for the Davenport Constant of Homocyclic Abelian Groups

Registers the settled refutation of the 1969 van Emde Boas–Kruyswijk conjecture on the Davenport
constant `D(C_n^r)` of finite homocyclic groups, its complete prime-power exponent dichotomy
combining Olson's group-ring barrier with sharpened Chinese-remainder multiplicity-exempt rewiring
(`sharpenedRankThreshold P Q = 9 * (2 * (P * Q) + 1 - P - Q) - 1`, strictly improving Theorem 1.1
of Gao–Geroldinger–Wang–Zeng `arXiv:2611.24775v5` across every non-prime-power exponent `n`), and
the five-halves linear rank bound `R_{2k} = 5 * k` for odd `k ≥ 3`, alongside open low-rank and
linear-rank frontier questions.
-/

set_option autoImplicit false

namespace TruthMines.DavenportConstantHomocyclicBounds

/-! ## Settled questions -/

/-- **The 1969 van Emde Boas–Kruyswijk Homocyclic Davenport Conjecture**:
For every integer `n ≥ 2` and every rank `r ≥ 1`, does the Davenport constant of `C_n^r` equal the
classical lower bound `r * (n - 1) + 1`? -/
@[open_question, search_keys "van Emde Boas Kruyswijk conjecture" "Davenport constant homocyclic groups" "2611.24775"]
def VanEmdeBoasKruyswijkHomocyclicConjecture : Prop :=
  VanEmdeBoasKruyswijkConjecture

/-- Refutation of `VanEmdeBoasKruyswijkHomocyclicConjecture`. -/
theorem vanEmdeBoasKruyswijkHomocyclicConjecture_disproved :
    ¬ VanEmdeBoasKruyswijkHomocyclicConjecture :=
  not_vanEmdeBoasKruyswijkConjecture

/-- **Complete Prime-Power Exponent Dichotomy for the van Emde Boas–Kruyswijk Equality**:
For every integer `n ≥ 2`, the equality `D(C_n^r) = r * (n - 1) + 1` holds across all positive
ranks `r ≥ 1` if and only if `n` is a prime power (`IsPrimePow n`). -/
@[open_question, search_keys "Davenport constant homocyclic prime power dichotomy" "Olson group ring Davenport constant" "2611.24775"]
def VanEmdeBoasKruyswijkPrimePowerDichotomy : Prop :=
  ∀ n : ℕ, 2 ≤ n → ((∀ r : ℕ, 1 ≤ r → VanEmdeBoasKruyswijkAt n r) ↔ IsPrimePow n)

/-- Proof of `VanEmdeBoasKruyswijkPrimePowerDichotomy`. -/
theorem vanEmdeBoasKruyswijkPrimePowerDichotomy_proved :
    VanEmdeBoasKruyswijkPrimePowerDichotomy :=
  fun _ hn => completeExponentDichotomy_vanEmdeBoasKruyswijk hn

/-- **Sharpened Composite Homocyclic Davenport Lower Bound (`R_n^* = 9(2n + 1 - P - Q) - 1`)**:
For all coprime integers `P, Q > 1` (`n = P * Q`) and every rank `r ≥ 1`, `C_{P*Q}^r` admits a
zero-sumfree sequence of length `r * (P * Q - 1) + (r - 1) / (9 * (2 * (P * Q) + 1 - P - Q) - 2)`,
strictly improving the composite rank threshold `9 * (2 * n + 1 - P - Q)` of
Gao–Geroldinger–Wang–Zeng (`arXiv:2611.24775v5`, Theorem 1.1) by one rank across every
non-prime-power exponent. -/
@[open_question, search_keys "2611.24775" "Gao Geroldinger Wang Zeng" "Davenport constant composite homocyclic rank threshold"]
def SharpenedCompositeHomocyclicDavenportBound : Prop :=
  (∀ P Q : ℕ, 1 < P → 1 < Q → Nat.Coprime P Q →
    sharpenedRankThreshold P Q < 9 * (2 * (P * Q) + 1 - P - Q)) ∧
  (∀ P Q r : ℕ, 1 < P → 1 < Q → Nat.Coprime P Q → 1 ≤ r →
    AdmitsZeroSumFreeOfLength (HomocyclicGroup (P * Q) r)
      (r * (P * Q - 1) + (r - 1) / (sharpenedRankThreshold P Q - 1)))

/-- Proof of `SharpenedCompositeHomocyclicDavenportBound`. -/
theorem sharpenedCompositeHomocyclicDavenportBound_proved :
    SharpenedCompositeHomocyclicDavenportBound :=
  ⟨fun P Q hP hQ _ => sharpenedRankThreshold_lt_prior P Q hP hQ,
   fun _ _ _ hP hQ hcop hr => admitsZeroSumFree_sharpened_coprime hP hQ hcop hr⟩

/-- **Five-Halves Linear Rank Davenport Bound for Odd-Double Exponents (`n = 2k`, odd `k ≥ 3`)**:
For every odd integer `k ≥ 3` (`n = 2 * k ≡ 2 (mod 4)`) and every rank `r ≥ 1`, `C_{2k}^r` admits
a zero-sumfree sequence of length `r * (2 * k - 1) + (r - 1) / (5 * k - 1)`; in particular,
`D(C_{2k}^r) > r * (2 * k - 1) + 1` for every rank `r ≥ 5 * k`. -/
@[open_question, search_keys "2611.24775" "Davenport constant C_{2k}^r" "odd double homocyclic zero-sumfree star leaf"]
def OddDoubleStarLeafLinearDavenportBound : Prop :=
  ∀ k r : ℕ, 3 ≤ k → Odd k → 1 ≤ r →
    AdmitsZeroSumFreeOfLength (HomocyclicGroup (2 * k) r)
      (r * (2 * k - 1) + (r - 1) / (oddDoubleRankThreshold k - 1))

/-- Proof of `OddDoubleStarLeafLinearDavenportBound`. -/
theorem oddDoubleStarLeafLinearDavenportBound_proved :
    OddDoubleStarLeafLinearDavenportBound :=
  fun _ _ hk hodd hr => admitsZeroSumFree_odd_double_star_leaf hk hodd hr

/-! ## Open next questions in the vein -/

/-- **The Rank-Two Homocyclic Davenport Conjecture (`D(C_n^2) = 2n - 1`)**:
Does the classical equality `D(C_n^2) = 2 * (n - 1) + 1 = 2 * n - 1` hold for every integer
`n ≥ 2` (known for prime powers by Olson and up to small composite orders, and equivalent to Olson's
rank-two conjecture for arbitrary finite abelian groups `C_{n_1} ⊕ C_{n_2}`)? -/
@[open_question, search_keys "Davenport constant C_n plus C_n" "D(C_n^2) = 2n - 1" "rank two Davenport constant"]
def CompositeRankTwoDavenportConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → VanEmdeBoasKruyswijkAt n 2

/-- **Uniform Linear-in-Exponent Counterexample Rank Threshold for All Non-Prime-Powers**:
Does there exist an absolute constant `C ≥ 1` such that for every non-prime-power integer `n ≥ 6`,
`VanEmdeBoasKruyswijkAt n r` already fails at some rank `r ≤ C * n` (improving the universal
`O(n)` threshold `sharpenedRankThreshold P Q = 9 * (2 * n + 1 - P - Q) - 1` down to a small
constant multiple such as `C ≤ 3` matching the `n = 2k` Star-Leaf slope `5 / 2`)? -/
@[open_question, search_keys "linear rank threshold Davenport constant homocyclic" "van Emde Boas Kruyswijk minimal counterexample rank" "2611.24775"]
def SubThreeLinearRankHomocyclicCounterexampleThreshold : Prop :=
  ∀ n : ℕ, 6 ≤ n → ¬ IsPrimePow n → ∃ r : ℕ, 1 ≤ r ∧ r ≤ 3 * n ∧ ¬ VanEmdeBoasKruyswijkAt n r

end TruthMines.DavenportConstantHomocyclicBounds
