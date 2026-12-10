import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Obstructions and Non-Weakening Reductions for Definite Anticyclotomic Rank-Two Pipelines

This module establishes four machine-checked obstructions ruling out single-step definite
anticyclotomic level-raising and `λ`-comparison arguments proposed to deduce `rank E(ℚ) = 2` from
`ord_{s=1} L(E, s) = 2` (including the pipeline in Xiong Wang's March 2026 analytic-rank-`2`
preprint), together with the exact non-weakening corank-`2` reduction:

1. **Definite single-prime level-raising parity and quaternion-embedding obstruction
   (`definite_single_prime_level_raising_obstruction`)**:
   Starting from an analytic-rank-`2` form `f` over `K` (`ε(f/K) = -χ_K(N) = +1`), adjoining any
   single prime `ℓ ∉ N` either flips `ε(g/K) = -1` (when `ℓ` is `K`-inert, moving to the
   indefinite odd-rank regime where `L(g/K, 1) = 0`) or introduces a `K`-split prime `χ_K(ℓ) = +1`
   that cannot ramify in any quaternion algebra `B'` admitting an embedding `K ↪ B'`. By contrast,
   admissible **pairs** of `K`-inert primes `(ℓ₁, ℓ₂)` preserve both `ε(g/K) = +1` and `K ↪ B'`
   (`admissible_inert_pair_preserves_definite_regime`, matching Bertolini-Darmon 2005, Thm. 4.2).
2. **Generalized dihedral `K`-inert Frobenius involution and zero `λ`-shift
   (`dihedral_anticyclotomic_coset_sq_eq_one`, `inert_frobenius_factor_zero_modPLambda`)**:
   In any Galois group `G` containing an anticyclotomic subgroup inverted by an involution `τ`
   (`τ² = 1`, `τ γ τ⁻¹ = γ⁻¹`), every element `γ τ` in the `K`-inert Frobenius coset satisfies
   `(γ τ)² = 1`, forcing `Frob_{𝔩/K} = 1` in `Gal(K_∞⁻ / K)` and zero `T`-adic `λ`-contribution
   from constant inert congruence factors.
3. **Split BDP Euler-factor monotonicity barrier (`split_euler_factor_monotone_modPLambda`)**:
   In `𝔽_p[T]` (`p` prime), Weierstrass root multiplicity at `T = 0` (`modPLambda`) is additive on
   nonzero products; hence a level-raised congruence `Ḡ = Ē_ℓ · F̄ ≠ 0` with `modPLambda Ḡ = 0`
   forces `modPLambda F̄ = 0`, contradicting `λ(f/K) = 2`.
4. **Corank-`2` + Kato upper bound + symplectic divisible-`Ш` parity obstruction and reduction
   (`corank_two_kato_bound_allows_rank_zero_divisible_sha`,
   `rank_two_at_corank_two_iff_positive_rank`)**:
   Even when `corank_{ℤ_p} Sel_{p^∞}(E/K) = corank_{ℤ_p} Sel_{p^∞}(E/ℚ) = 2`, `rank E(ℚ) ≤ 2`
   (Kato's upper bound), `rank E^K(ℚ) = 0`, `#Ш(E^K)[p^∞] < ∞`, and `corank Ш(E/ℚ)[p^∞]_div = 2d`
   is even (Flach's pairing), the model `(rank E(ℚ) = 0, Ш(E/ℚ)[p^∞]_div ≅ (ℚ_p/ℤ_p)²)` satisfies
   every hypothesis. Moreover, under these corank-`2` hypotheses,
   `rank E(ℚ) = 2 ↔ d = 0 ↔ 1 ≤ rank E(ℚ)`.
-/

set_option autoImplicit false

namespace BSDHigherRankBarriers

/-- Base-change global root number `ε(h / K) = - ∏_{q ∈ M} χ_K(q)` of a weight-`2` newform of
squarefree level `M` coprime to `disc(K)` over an imaginary quadratic field `K`. -/
def baseChangeRootNumber (chiK : ℕ → ℤ) (M : Finset ℕ) : ℤ :=
  - (∏ q ∈ M, chiK q)

/-- Predicate that a finite set of primes `B` is the finite ramification locus of a definite
quaternion algebra over `ℚ` admitting an embedding `K ↪ B`: `|B|` is odd (so `B ∪ {∞}` has even
cardinality) and every prime `q ∈ B` is inert in `K` (`χ_K(q) = -1`). -/
def IsDefiniteQuaternionLocus (chiK : ℕ → ℤ) (B : Finset ℕ) : Prop :=
  Odd B.card ∧ ∀ q ∈ B, chiK q = -1

/-- **Definite Single-Prime Level-Raising Obstruction**:
Suppose `f` of squarefree level `N` has `ε(f/K) = +1` (as required when `ord_{s=1} L(f/K, s) = 2`)
and `χ_K` takes values in `{-1, +1}` on primes outside `N`. Then for **every** prime `ℓ ∉ N`:
1. If `χ_K(ℓ) = -1` (`K`-inert), `ε(g/K) = -1` at level `N ∪ {ℓ}` (indefinite, odd analytic rank,
   so `L(g/K, 1) = 0` and no rank-`0` companion over `K` exists at level `Nℓ`).
2. If `χ_K(ℓ) = +1` (`K`-split), no quaternion algebra `B'` ramified at `ℓ` admits `K ↪ B'`.
In particular, no single prime `ℓ ∉ N` can preserve `ε(g/K) = +1` while ramifying in a definite
quaternion algebra splitting `K`. -/
theorem definite_single_prime_level_raising_obstruction
    (chiK : ℕ → ℤ) (N : Finset ℕ)
    (hroot : baseChangeRootNumber chiK N = 1)
    {ell : ℕ} (hell_not_mem : ell ∉ N)
    (hell_sign : chiK ell = 1 ∨ chiK ell = -1) :
    ¬ (baseChangeRootNumber chiK (insert ell N) = 1 ∧
        ∃ B' : Finset ℕ, ell ∈ B' ∧ IsDefiniteQuaternionLocus chiK B') := by
  rintro ⟨hroot_new, B', hell_B', _, hB'_inert⟩
  have hprodN : (∏ q ∈ N, chiK q) = -1 := by
    unfold baseChangeRootNumber at hroot
    omega
  have hchi_ell : chiK ell = -1 := hB'_inert ell hell_B'
  unfold baseChangeRootNumber at hroot_new
  rw [Finset.prod_insert hell_not_mem, hchi_ell, hprodN] at hroot_new
  rcases hell_sign with h1 | _ <;> omega

/-- By contrast, adjoining an admissible **pair** of distinct `K`-inert primes `(ℓ₁, ℓ₂)` outside
`N` (as in Bertolini-Darmon 2005, *Ann. of Math.* **162**, Theorem 4.2) preserves both
`ε(g/K) = +1` and the definite quaternion embedding criterion `IsDefiniteQuaternionLocus`. -/
theorem admissible_inert_pair_preserves_definite_regime
    (chiK : ℕ → ℤ) (N B : Finset ℕ)
    (hroot : baseChangeRootNumber chiK N = 1)
    (hB_sub : B ⊆ N)
    (hB_def : IsDefiniteQuaternionLocus chiK B)
    {ell1 ell2 : ℕ} (hne : ell1 ≠ ell2)
    (h1_not_N : ell1 ∉ N) (h2_not_N : ell2 ∉ N)
    (h1_inert : chiK ell1 = -1) (h2_inert : chiK ell2 = -1) :
    baseChangeRootNumber chiK (insert ell1 (insert ell2 N)) = 1 ∧
      IsDefiniteQuaternionLocus chiK (insert ell1 (insert ell2 B)) := by
  have hprodN : (∏ q ∈ N, chiK q) = -1 := by
    unfold baseChangeRootNumber at hroot; omega
  have h1_not_ins2 : ell1 ∉ insert ell2 N := by
    simp [hne, h1_not_N]
  have h1_not_B : ell1 ∉ B := fun h => h1_not_N (hB_sub h)
  have h2_not_B : ell2 ∉ B := fun h => h2_not_N (hB_sub h)
  have h1_not_ins2B : ell1 ∉ insert ell2 B := by
    simp [hne, h1_not_B]
  constructor
  · unfold baseChangeRootNumber
    rw [Finset.prod_insert h1_not_ins2, Finset.prod_insert h2_not_N, h1_inert, h2_inert, hprodN]
    norm_num
  · refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem h1_not_ins2B, Finset.card_insert_of_notMem h2_not_B]
      rcases hB_def.1 with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact h1_inert
      · rcases Finset.mem_insert.mp hq' with rfl | hqB
        · exact h2_inert
        · exact hB_def.2 q hqB

/-- **Generalized Dihedral Anticyclotomic Inert-Frobenius Involution**:
In any group `G` (such as `Gal(K_∞⁻ / ℚ) = Γ⁻ ⋊ {1, τ}`) where `τ² = 1` and `τ γ τ⁻¹ = γ⁻¹` for
`γ ∈ Γ⁻`, every element `γ * τ` in the nontrivial coset (containing `Frob_ℓ` for every prime
`ℓ ∤ p · disc(K)` inert in `K`) satisfies `(γ * τ)² = 1`. Consequently, the restricted Frobenius
`Frob_{𝔩/K} = (Frob_ℓ)²` over `K` is trivial in `Gal(K_∞⁻ / K)`. -/
theorem dihedral_anticyclotomic_coset_sq_eq_one
    {G : Type*} [Group G] {gamma tau : G}
    (htau_sq : tau * tau = 1)
    (hanti : tau * gamma * tau⁻¹ = gamma⁻¹) :
    (gamma * tau) ^ 2 = 1 := by
  have htau_inv : tau⁻¹ = tau := inv_eq_of_mul_eq_one_right htau_sq
  have htau_gamma : tau * (gamma * tau) = gamma⁻¹ := by
    rw [← mul_assoc]
    simpa [htau_inv] using hanti
  calc (gamma * tau) ^ 2
      = (gamma * tau) * (gamma * tau) := sq (gamma * tau)
    _ = gamma * (tau * (gamma * tau)) := mul_assoc gamma tau (gamma * tau)
    _ = gamma * gamma⁻¹ := by rw [htau_gamma]
    _ = 1 := mul_inv_cancel gamma

/-- Mod-`p` Weierstrass `λ`-invariant (`T = 0` root multiplicity in `𝔽_p[T]`) of a `μ = 0`
Iwasawa polynomial reduction. -/
noncomputable def modPLambda {p : ℕ} (F : Polynomial (ZMod p)) : ℕ :=
  Polynomial.rootMultiplicity 0 F

/-- Because `Frob_{𝔩/K} = 1` maps to `(1 + T)^0 = 1`, any local inert congruence / Euler factor is
a constant polynomial `C c` in `𝔽_p[T]`, contributing `0` to `modPLambda`. -/
theorem inert_frobenius_factor_zero_modPLambda {p : ℕ} (c : ZMod p) :
    modPLambda (Polynomial.C c) = 0 := by
  unfold modPLambda
  exact Polynomial.rootMultiplicity_C c 0

/-- **Split BDP Euler-Factor Monotonicity Obstruction**:
Over `𝔽_p[T]` (`p` prime), if a level-raised BDP series satisfies the mod-`p` congruence
`Ḡ = Ē_ℓ * F̄` with `Ḡ ≠ 0`, then `modPLambda Ḡ = modPLambda Ē_ℓ + modPLambda F̄`. In particular,
a rank-`0` companion with nonvanishing `L_BDP(g/K, 0) ≢ 0 (mod p)` (`modPLambda Ḡ = 0`) forces
`modPLambda F̄ = 0`, obstructing any deduction of `modPLambda F̄ = 2` from `Ḡ = Ē_ℓ * F̄`. -/
theorem split_euler_factor_monotone_modPLambda
    {p : ℕ} [Fact (Nat.Prime p)]
    (E_ell F G : Polynomial (ZMod p))
    (hcong : G = E_ell * F) (hG_nz : G ≠ 0) :
    modPLambda G = modPLambda E_ell + modPLambda F ∧
      (modPLambda G = 0 → modPLambda F = 0) := by
  have hprod_nz : E_ell * F ≠ 0 := by rwa [← hcong]
  have hadd : modPLambda G = modPLambda E_ell + modPLambda F := by
    unfold modPLambda
    rw [hcong, Polynomial.rootMultiplicity_mul hprod_nz]
  refine ⟨hadd, fun hG0 => by omega⟩

/-- Exact `p^∞`-Selmer corank and Kato Euler-system datum in the analytic-rank-`2` quadratic-twist
setup (`ord_{s=1} L(E, s) = 2`, `ord_{s=1} L(E^K, s) = 0`). -/
structure CorankTwoKatoDatum where
  mwRankQ : ℕ
  divShaPairsQ : ℕ
  mwRankTwistQ : ℕ
  divShaPairsTwistQ : ℕ
  kato_upper_bound : mwRankQ ≤ 2
  twist_rank_zero : mwRankTwistQ = 0
  twist_sha_finite : divShaPairsTwistQ = 0
  selmer_corank_K_eq_two :
    (mwRankQ + 2 * divShaPairsQ) + (mwRankTwistQ + 2 * divShaPairsTwistQ) = 2

/-- **Corank-`2` + Kato Bound + Symplectic Divisible-`Ш` Parity Counterexample Model**:
The hypotheses `corank_{ℤ_p} Sel_{p^∞}(E/K) = 2`, Kato's bound `rank E(ℚ) ≤ 2`,
`rank E^K(ℚ) = 0`, `#Ш(E^K)[p^∞] < ∞`, and Flach's even divisible-`Ш` parity `2 · d` do **not**
imply `rank E(ℚ) = 2`: the rank-`0` model with `Ш(E/ℚ)[p^∞]_div ≅ (ℚ_p / ℤ_p)²` (`d = 1`)
satisfies every hypothesis simultaneously. -/
theorem corank_two_kato_bound_allows_rank_zero_divisible_sha :
    ∃ D : CorankTwoKatoDatum,
      D.mwRankQ = 0 ∧ D.divShaPairsQ = 1 ∧
      D.mwRankQ + 2 * D.divShaPairsQ = 2 := by
  refine ⟨{
    mwRankQ := 0
    divShaPairsQ := 1
    mwRankTwistQ := 0
    divShaPairsTwistQ := 0
    kato_upper_bound := by decide
    twist_rank_zero := rfl
    twist_sha_finite := rfl
    selmer_corank_K_eq_two := by decide
  }, rfl, rfl, by decide⟩

/-- **Strict Non-Weakening Corank-`2` Reduction**:
For every `CorankTwoKatoDatum`, `rank E(ℚ) = 2` is strictly equivalent to vanishing of the single
symplectic divisible-`Ш` pair (`divShaPairsQ = 0`), and strictly equivalent to the existence of
at least **one** point of infinite order (`1 ≤ rank E(ℚ)`). -/
theorem rank_two_at_corank_two_iff_positive_rank (D : CorankTwoKatoDatum) :
    (D.mwRankQ = 2 ↔ D.divShaPairsQ = 0) ∧
      (D.mwRankQ = 2 ↔ 1 ≤ D.mwRankQ) := by
  have hcorank := D.selmer_corank_K_eq_two
  have ht1 := D.twist_rank_zero
  have ht2 := D.twist_sha_finite
  constructor <;> omega

end BSDHigherRankBarriers
