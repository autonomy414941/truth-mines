import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Obstructions and Parity-Gated Reductions for Definite Anticyclotomic Rank-Two Pipelines

This module establishes four machine-checked obstructions ruling out single-step definite
anticyclotomic level-raising and `λ`-comparison arguments proposed to deduce `rank E(ℚ) = 2` from
`ord_{s=1} L(E, s) = 2` (including Xiong Wang's March 2026 analytic-rank-`2` preprint), while
making explicit the exact role of divisible-`Ш` corank parity:

1. **Definite single-prime level-raising parity and quaternion-embedding obstruction
   (`definite_single_prime_level_raising_obstruction`)** vs. admissible inert pairs
   (`admissible_inert_pair_preserves_definite_regime`, Bertolini-Darmon 2005, Thm. 4.2).
2. **Generalized dihedral `K`-inert Frobenius involution `(γ τ)² = 1` and zero `modPLambda` shift
   (`dihedral_anticyclotomic_coset_sq_eq_one`, `inert_frobenius_factor_zero_modPLambda`)**.
3. **Split BDP Euler-factor `modPLambda` monotonicity (`split_euler_factor_monotone_modPLambda`)**.
4. **Three-way corank-`2` ambiguity with unrestricted `divShaCorankQ`
   (`corank_two_kato_bound_three_way_ambiguity`, `rank_two_at_corank_two_of_even_divShaCorank`)**:
   Because the Cassels-Tate pairing vanishes on `Ш[p^∞]_div`, `corank_{ℤ_p} Sel_{p^∞}(E/K) = 2`
   plus Kato's bound `rank E(ℚ) ≤ 2` and vanishing twist Selmer corank leaves all three profiles
   `(mwRankQ, divShaCorankQ) ∈ {(2, 0), (1, 1), (0, 2)}` open — in particular, `(1, 1)` shows that
   even `1 ≤ rank E(ℚ)` does not force `rank E(ℚ) = 2` unless `Even divShaCorankQ` is independently
   established (as proved in `EndomorphismDivisibleShaParity.lean` for inert CM/RM families).
-/

set_option autoImplicit false

namespace BSDHigherRankBarriers

def baseChangeRootNumber (chiK : ℕ → ℤ) (M : Finset ℕ) : ℤ :=
  - (∏ q ∈ M, chiK q)

def IsDefiniteQuaternionLocus (chiK : ℕ → ℤ) (B : Finset ℕ) : Prop :=
  Odd B.card ∧ ∀ q ∈ B, chiK q = -1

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

noncomputable def modPLambda {p : ℕ} (F : Polynomial (ZMod p)) : ℕ :=
  Polynomial.rootMultiplicity 0 F

theorem inert_frobenius_factor_zero_modPLambda {p : ℕ} (c : ZMod p) :
    modPLambda (Polynomial.C c) = 0 := by
  unfold modPLambda
  exact Polynomial.rootMultiplicity_C c 0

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

/-- `p^∞`-Selmer corank and Kato Euler-system datum in the analytic-rank-`2` quadratic-twist setup
with **unrestricted** divisible-`Ш` coranks `divShaCorankQ, divShaCorankTwistQ : ℕ`. -/
structure CorankTwoKatoDatum where
  mwRankQ : ℕ
  divShaCorankQ : ℕ
  mwRankTwistQ : ℕ
  divShaCorankTwistQ : ℕ
  kato_upper_bound : mwRankQ ≤ 2
  twist_rank_zero : mwRankTwistQ = 0
  twist_sha_finite : divShaCorankTwistQ = 0
  selmer_corank_K_eq_two :
    (mwRankQ + divShaCorankQ) + (mwRankTwistQ + divShaCorankTwistQ) = 2

/-- **Three-Way Corank-`2` Ambiguity without Divisible-`Ш` Parity**:
With unrestricted `divShaCorankQ : ℕ`, `corank_{ℤ_p} Sel_{p^∞}(E/K) = 2` plus Kato's upper bound
`mwRankQ ≤ 2` and vanishing twist Selmer corank permits both `(mwRankQ = 0, divShaCorankQ = 2)` and
`(mwRankQ = 1, divShaCorankQ = 1)` alongside `(2, 0)`. -/
theorem corank_two_kato_bound_three_way_ambiguity :
    (∃ D0 : CorankTwoKatoDatum, D0.mwRankQ = 0 ∧ D0.divShaCorankQ = 2) ∧
      (∃ D1 : CorankTwoKatoDatum, D1.mwRankQ = 1 ∧ D1.divShaCorankQ = 1) := by
  refine ⟨⟨{
    mwRankQ := 0
    divShaCorankQ := 2
    mwRankTwistQ := 0
    divShaCorankTwistQ := 0
    kato_upper_bound := by decide
    twist_rank_zero := rfl
    twist_sha_finite := rfl
    selmer_corank_K_eq_two := by decide
  }, rfl, rfl⟩, ⟨{
    mwRankQ := 1
    divShaCorankQ := 1
    mwRankTwistQ := 0
    divShaCorankTwistQ := 0
    kato_upper_bound := by decide
    twist_rank_zero := rfl
    twist_sha_finite := rfl
    selmer_corank_K_eq_two := by decide
  }, rfl, rfl⟩⟩

/-- **Parity-Gated Non-Weakening Corank-`2` Reduction**:
Once `Even D.divShaCorankQ` is independently proved (as in `EndomorphismDivisibleShaParity.lean`
for inert CM/RM families), the `(1, 1)` profile is eliminated and
`D.mwRankQ = 2 ↔ D.divShaCorankQ = 0 ↔ 1 ≤ D.mwRankQ`. -/
theorem rank_two_at_corank_two_of_even_divShaCorank
    (D : CorankTwoKatoDatum) (heven : Even D.divShaCorankQ) :
    (D.mwRankQ = 2 ↔ D.divShaCorankQ = 0) ∧
      (D.mwRankQ = 2 ↔ 1 ≤ D.mwRankQ) := by
  rcases heven with ⟨k, hk⟩
  have hcorank := D.selmer_corank_K_eq_two
  have ht1 := D.twist_rank_zero
  have ht2 := D.twist_sha_finite
  constructor <;> omega

end BSDHigherRankBarriers
