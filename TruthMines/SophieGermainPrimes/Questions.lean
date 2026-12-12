import TruthMines.Frontier
import TruthMines.SophieGermainPrimes.SophieGermainFermatFirstCaseTheorem
import TruthMines.SophieGermainPrimes.CunninghamChainLengthAndSieveBarriers
import TruthMines.SophieGermainPrimes.MaynardSelbergSimplexAndAdmissibility

/-!
# Named Questions and Frontier for Sophie Germain Primes and Cunningham Chains

Registers settled unconditional theorems (Sophie Germain's Case-I Fermat theorem across all
Sophie Germain primes, Artin primitive-root full order on the `p ≡ 1 (mod 4)` safe-prime family,
exact local forbidden-residue law `ν_k(q) = min(k, ord_q(2))` for arbitrary-length Cunningham
linear tuples, tight rational sandwich `13859 / 10000 < M_2 ≤ 1388 / 1000 < 2` for the two-tuple
Maynard–Selberg sieve constant on `{n, 2n + 1}`, and universal termination of Cunningham chains)
alongside open frontier conjectures in `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.SophieGermainPrimes

/-! ## Settled questions -/

/-- **Unconditional Case I of Fermat's Last Theorem for All Sophie Germain Primes**:
For every Sophie Germain prime `p`, `x ^ p + y ^ p + z ^ p = 0` in `ℤ` forces `p` to divide at
least one of `x, y, z`. -/
@[open_question, search_keys "Sophie Germain theorem" "Fermat's Last Theorem first case" "Sophie Germain prime"]
def FermatFirstCaseForAllSophieGermainPrimes : Prop :=
  ∀ p : ℕ, IsSophieGermainPrime p →
    ∀ x y z : ℤ, x ^ p + y ^ p + z ^ p = 0 →
      (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y ∨ (p : ℤ) ∣ z

theorem fermatFirstCaseForAllSophieGermainPrimes_proved :
    FermatFirstCaseForAllSophieGermainPrimes :=
  fun _ hsg x y z hsum => fermat_first_case_of_sophieGermainPrime hsg x y z hsum

/-- **Full Multiplicative Order of `2` Modulo `2 * p + 1` for `p ≡ 1 (mod 4)` Sophie Germain Primes**:
Every safe prime `2 * p + 1` with `IsSophieGermainPrime p` and `p % 4 = 1` admits `2` as a
primitive root (`orderOf (2 : ZMod (2 * p + 1)) = 2 * p`). -/
@[open_question, search_keys "safe prime primitive root" "Artin primitive root conjecture" "Sophie Germain prime mod four"]
def SafePrimePrimitiveRoot2AtMod4Eq1 : Prop :=
  ∀ p : ℕ, IsSophieGermainPrime p → p % 4 = 1 →
    orderOf (2 : ZMod (2 * p + 1)) = 2 * p

theorem safePrimePrimitiveRoot2AtMod4Eq1_proved :
    SafePrimePrimitiveRoot2AtMod4Eq1 :=
  fun _ hsg hp4 => (orderOf_2_eq_2_mul_of_sophieGermain_mod_4_eq_1 hsg hp4).1

/-- **Exact Local Forbidden-Residue Law `ν_k(q) = min(k, ord_q(2))` for Arbitrary-Length Cunningham Linear Tuples**:
For every odd prime `q` and every length `k`, the forbidden residue set of the length-`k`
first-kind Cunningham tuple `2^j * x + (2^j - 1)` in `ZMod q` has exact size
`min k (orderOf (2 : ZMod q)) < q`. -/
@[open_question, search_keys "Cunningham chain admissibility" "local sieve density Cunningham" "forbidden residues 2^j n + 2^j - 1"]
def CunninghamFirstTupleExactLocalDensityLaw : Prop :=
  ∀ q k : ℕ, q.Prime → q ≠ 2 →
    (cunninghamFirstForbiddenSet q k).card = min k (orderOf (2 : ZMod q)) ∧
    (cunninghamFirstForbiddenSet q k).card < q

theorem cunninghamFirstTupleExactLocalDensityLaw_proved :
    CunninghamFirstTupleExactLocalDensityLaw :=
  fun _ k hq hodd =>
    ⟨card_cunninghamFirstForbiddenSet_eq_min_orderOf hq hodd k,
     card_cunninghamFirstForbiddenSet_lt hq hodd k⟩

/-- **Maynard–Selberg Two-Simplex Schur Spectral Barrier (`13859 / 10000 < M_2 ≤ 1388 / 1000 < 2`)**:
The two-dimensional Maynard–Selberg sieve operator on `Δ₂` admits an explicit degree-five
polynomial Schur eigenweight certifying the pointwise `1388 / 1000 < 2` upper bound
(strictly below the Generalized Elliott–Halberstam threshold `M_2 > 2`) while achieving Rayleigh
ratio `> 13859 / 10000`. -/
@[open_question, search_keys "Maynard-Tao sieve M_2" "Polymath 8b two-simplex" "Sophie Germain sieve barrier"]
def MaynardSelberg2SimplexSpectralSandwich : Prop :=
  (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    (∫ s in (0 : ℝ)..(1 - t), (schurSimplexProfile t + schurSimplexProfile s)) ≤
      (1388 / 1000 : ℝ) * schurSimplexProfile t) ∧
  ((13859 / 10000 : ℝ) *
      (∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..(1 - t), (schurSimplexKernel t s) ^ 2)) <
    2 * (∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..(1 - t), schurSimplexKernel t s) ^ 2))

theorem maynardSelberg2SimplexSpectralSandwich_proved :
    MaynardSelberg2SimplexSpectralSandwich :=
  ⟨fun _ ht₀ ht₁ => integral_schurSimplexProfile_le ht₀ ht₁,
   maynardSelbergWitnessRatio_gt⟩

/-- **Universal Finite Termination of Cunningham Chains of Both Kinds**:
No starting integer `p` generates an infinite Cunningham chain of the first or second kind. -/
@[open_question, search_keys "infinite Cunningham chain" "Cunningham chain termination" "2p + 1 orbit"]
def CunninghamChainsAlwaysTerminate : Prop :=
  (∀ p : ℕ, ¬ ∀ j : ℕ, Nat.Prime (cunninghamFirstTerm j p)) ∧
  (∀ p : ℕ, ¬ ∀ j : ℕ, Nat.Prime (cunninghamSecondTerm j p))

theorem cunninghamChainsAlwaysTerminate_proved :
    CunninghamChainsAlwaysTerminate :=
  ⟨not_forall_prime_cunninghamFirstTerm, not_forall_prime_cunninghamSecondTerm⟩

/-! ## Open next questions in the vein -/

/-- **Infinitude of Sophie Germain Primes (`p` and `2 * p + 1` Both Prime)**:
Are there infinitely many primes `p` such that `2 * p + 1` is also prime? -/
@[open_question, search_keys "Sophie Germain primes conjecture" "infinitely many Sophie Germain primes" "safe primes infinitude"]
def InfinitelyManySophieGermainPrimes : Prop :=
  SophieGermainPrimeInfinitudeConjecture

/-- **Arbitrarily Long Cunningham Chains of the First Kind**:
For every target length `len : ℕ`, does there exist a prime `p` initiating a Cunningham chain of
the first kind of length `len` (`∀ j < len, Nat.Prime (2 ^ j * (p + 1) - 1)`)? -/
@[open_question, search_keys "arbitrarily long Cunningham chains" "Cunningham chain first kind" "Dickson's conjecture Cunningham"]
def ArbitrarilyLongCunninghamChainsFirstKind : Prop :=
  ∀ len : ℕ, ∃ p : ℕ, IsCunninghamChainFirstKind len p

/-- **Infinitude of `p ≡ 1 (mod 4)` Sophie Germain Primes (Infinitely Many Safe Primes with Primitive Root `2`)**:
Are there infinitely many Sophie Germain primes `p` satisfying `p % 4 = 1`? -/
@[open_question, search_keys "Sophie Germain primes 1 mod 4" "Artin conjecture safe primes" "primitive root 2 safe prime"]
def InfinitelyManySophieGermainPrimesMod4Eq1 : Prop :=
  {p : ℕ | IsSophieGermainPrime p ∧ p % 4 = 1}.Infinite

end TruthMines.SophieGermainPrimes
