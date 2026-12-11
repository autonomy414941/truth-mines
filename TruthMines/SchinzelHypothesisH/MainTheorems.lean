import TruthMines.SchinzelHypothesisH.Consequences
import TruthMines.SchinzelHypothesisH.ParitySieveBarrier
import TruthMines.SchinzelHypothesisH.FunctionFieldSwanBarrier

/-!
# Main Theorems on Schinzel's Hypothesis H: Exact Reductions, Finite Decidability, Unconditional Linear Slice, and Sieve / Function-Field Barriers

Provides a unified top-level entry point combining all unconditional equivalences, decidability
criteria, conditional prime-pattern deductions, and machine-checked analytic and algebraic barrier
theorems for **Schinzel's Hypothesis H** (`TruthMines.SchinzelHypothesisH`).
-/

set_option autoImplicit false

namespace TruthMines.SchinzelHypothesisH

open Polynomial

/-- **Four-Way Non-Weakening Equivalence of Schinzel's Hypothesis H**:
`ℤ[X]`-irreducible `HypothesisH`, `ℚ[X]`-irreducible `HypothesisHQ`, the single-witness statement
`HypothesisHAtLeastOneNat`, and the pairwise-distinct coprime-progression strengthening
`HypothesisHCoprimeProgressionsDistinct` are all mutually equivalent. -/
theorem schinzel_four_way_equivalence :
    (HypothesisH ↔ HypothesisHQ) ∧
    (HypothesisH ↔ HypothesisHAtLeastOneNat) ∧
    (HypothesisH ↔ HypothesisHCoprimeProgressionsDistinct) :=
  ⟨hypothesisH_iff_Q,
   hypothesisH_iff_atLeastOneNat,
   hypothesisH_iff_coprimeProgressionsDistinct⟩

/-- **Finite `(D + 1)`-Point GCD Decidability & Sharp Total-Degree Prime Threshold**:
For every finite family `F ⊆ ℤ[X]` with positive leading coefficients (`P_F = prodPoly F`),
Condition `(S)` is equivalent to `windowGcd F a = 1` on any `(D + 1)` consecutive integers and to
`localRootCount F p < p` for primes `p ≤ ∑ f ∈ F, deg(f)`. -/
theorem schinzel_fixed_divisor_gcd_and_degree_criterion {F : Finset ℤ[X]}
    (hlc : ∀ f ∈ F, 0 < f.leadingCoeff) (a : ℤ) :
    (HasNoFixedPrimeDivisor F ↔ windowGcd F a = 1) ∧
    (HasNoFixedPrimeDivisor F ↔ ∀ p : ℕ, Nat.Prime p → localRootCount F p < p) :=
  ⟨hasNoFixedPrimeDivisor_iff_windowGcd_eq_one (prodPoly_ne_zero hlc) a,
   hasNoFixedPrimeDivisor_iff_localRootCount_lt⟩

/-- **Unconditional Single-Linear-Polynomial Case of Hypothesis H (Dirichlet's Theorem)**:
Every singleton Schinzel tuple `{f}` of degree `1` takes positive prime values at infinitely many
`n : ℕ`. -/
theorem schinzel_linear_singleton_holds_unconditionally :
    ∀ f : ℤ[X], IsSchinzelTupleZ {f} → f.natDegree = 1 →
      Set.Infinite {n : ℕ | IsPositivePrimeInt (f.eval (n : ℤ))} :=
  fun _ hf hdeg => schinzel_singleton_degree_one_unconditional hf hdeg

/-- **Unified Schinzel–Sierpiński Classical Prime-Pattern Consequences under `HypothesisH`**:
Under `HypothesisH`, every positive rational `q > 0` admits infinitely many prime-shifted quotient
representations `(p₁ - 1) / (p₂ - 1) = q` and `(p₁ + 1) / (p₂ + 1) = q`, arbitrary-length
Cunningham chains of both kinds exist infinitely often, infinitely many twin primes exist, and
infinitely many primes of the form `n² + 1` exist. -/
theorem hypothesisH_implies_classical_prime_patterns (hH : HypothesisH) :
    (∀ q : ℚ, 0 < q →
      Set.Infinite {n : ℕ | 0 < n ∧ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
        p₁ = 2 * q.num.toNat * n + 1 ∧ p₂ = 2 * q.den * n + 1 ∧
        ((p₁ : ℚ) - 1) / ((p₂ : ℚ) - 1) = q}) ∧
    (∀ q : ℚ, 0 < q →
      Set.Infinite {n : ℕ | 0 < n ∧ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
        p₁ + 1 = 2 * q.num.toNat * n ∧ p₂ + 1 = 2 * q.den * n ∧
        ((p₁ : ℚ) + 1) / ((p₂ : ℚ) + 1) = q}) ∧
    (∀ m : ℕ, Set.Infinite {n : ℕ | ∀ j < m, Nat.Prime (2 ^ j * n + (2 ^ j - 1))}) ∧
    (∀ m : ℕ, Set.Infinite {n : ℕ | 2 ≤ n ∧ ∀ j < m, Nat.Prime (2 ^ j * n - (2 ^ j - 1))}) ∧
    Set.Infinite {n : ℕ | Nat.Prime (2 * n + 1) ∧ Nat.Prime (2 * n + 3)} ∧
    Set.Infinite {n : ℕ | Nat.Prime (n ^ 2 + 1)} :=
  ⟨fun _ hq => dickson_implies_prime_sub_one_ratios hH.dickson hq,
   fun _ hq => dickson_implies_prime_add_one_ratios hH.dickson hq,
   dickson_implies_cunningham_chains_first_kind hH.dickson,
   dickson_implies_cunningham_chains_second_kind hH.dickson,
   dickson_implies_twin_primes hH.dickson,
   bunyakovsky_implies_landau_n_sq_add_one hH.bunyakovsky⟩

/-- **Unified Selberg–Bombieri Sub-Exhaustive Sieve Parity Barrier for `k`-Tuples**:
For every arity `k ≥ 1` and every finite set `S` of at least two primes, the target-parity ensemble
`targetParityEnsemble k S` and opposite-parity ensemble `oppositeParityEnsemble k S` have equal
cardinality and agree on **every** `AddCommMonoid`-valued sieve linear functional `w : Finset S → R`
of level `< |S|` (`w Finset.univ = 0`), even though `targetParityEnsemble k S` contains
simultaneous prime `k`-tuples while `oppositeParityEnsemble k S` contains `(k + 1)`-almost-prime
semiprime witnesses and **zero** simultaneous prime `k`-tuples. -/
theorem selberg_bombieri_sieve_parity_barrier {k : ℕ} (hk : 1 ≤ k)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (hcard : 2 ≤ S.card) :
    (targetParityEnsemble k S).card = (oppositeParityEnsemble k S).card ∧
    (∃ e ∈ targetParityEnsemble k S, ∀ i : Fin k, Nat.Prime (tupleCoord S e i)) ∧
    (∃ e ∈ oppositeParityEnsemble k S, totalMultiplicity e = k + 1) ∧
    (∀ e ∈ oppositeParityEnsemble k S, ¬ (∀ i : Fin k, Nat.Prime (tupleCoord S e i))) ∧
    (∀ {R : Type} [AddCommMonoid R] (w : Finset S → R), w Finset.univ = 0 →
      (∑ e ∈ targetParityEnsemble k S,
        ∑ T : Finset S, if sieveModulus T ∣ tupleProd S e then w T else 0) =
      (∑ e ∈ oppositeParityEnsemble k S,
        ∑ T : Finset S, if sieveModulus T ∣ tupleProd S e then w T else 0)) := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases oppositeParityEnsemble_exists_semiprime_witness hk hS hcard with ⟨e_semi, he_mem, he_tot, _⟩
  exact
    ⟨card_targetParityEnsemble_eq_opposite hk hne,
     targetParityEnsemble_exists_simultaneous_primes k hS hne,
     ⟨e_semi, he_mem, he_tot⟩,
     fun _ he => oppositeParityEnsemble_no_simultaneous_primes hS he,
     fun w hw => parityBlind_sieveFunctional_eq hk hS w hw⟩

/-- **Unified Function-Field Swan–Stickelberger Barrier (`𝔽₃[t][X]`)**:
`swanPoly = X¹² + (t⁴ + t³)` is monic of degree `12`, irreducible in `(𝔽₃[t])[X]`, and satisfies
Condition `(S)` (`∀ π, ¬ IsUnit π → ∃ u, ¬ (π ∣ swanPoly.eval u)`), yet takes **zero** irreducible
values on `𝔽₃[t]`. -/
theorem swan_function_field_barrier :
    swanPoly.Monic ∧
    swanPoly.natDegree = 12 ∧
    Irreducible swanPoly ∧
    (∀ π : F3Poly, ¬ IsUnit π → ∃ u : F3Poly, ¬ (π ∣ swanPoly.eval u)) ∧
    (∀ u : F3Poly, ¬ Irreducible (swanPoly.eval u)) :=
  ⟨swanPoly_monic,
   swanPoly_natDegree,
   swanPoly_irreducible,
   swanPoly_noFixedNonUnitDivisor,
   not_irreducible_swanPoly_eval⟩

end TruthMines.SchinzelHypothesisH
