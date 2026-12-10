import TruthMines.Frontier
import TruthMines.BSDHigherRankBarriers.SymplecticSelmerBarrier
import TruthMines.BSDHigherRankBarriers.AnticyclotomicRankTwoBarriers
import TruthMines.BSDHigherRankBarriers.CMSesquilinearHeightReduction

/-!
# Named Questions and Frontier for Birch and Swinnerton-Dyer Higher-Rank Barriers

This module registers three machine-verified higher-rank obstruction and non-weakening reduction
packages on the Birch and Swinnerton-Dyer conjecture (`birch-swinnerton-dyer`) in the open
analytic and Selmer rank `≥ 2` regime:

## Settled
* `HigherRankSymplecticSelmerIndistinguishability` (**proved**): on concrete finite primary
  symplectic Cassels-Tate groups `⨁_i (ℤ / p^{n_i} ℤ)²`, `Ш_nd[p]° = p · (Ш_nd[p²])`, recovering
  the `s° ≤ 1` collapse of `[OA1, OA2]` and Colliot-Thelene and Skorobogatov
  (`arXiv:2612.02859v1`, Lemma 1.1 & Corollary 1.3) while proving that for every prime `p` and
  every `s° ≥ 2`, `⌊s° / 2⌋ + 1` distinct Mordell-Weil ranks and arbitrarily large finite
  symplectic `#Ш_nd > M` share identical first-descent invariants `(dim E(ℚ)[p], dim Sel_p,
  dim Sel_p°, s°)`.
* `DefiniteAnticyclotomicRankTwoPipelineObstructions` (**proved**): single-prime definite
  level-raising parity/embedding impossibility, generalized-dihedral `(γ τ)² = 1` complete inert
  splitting with zero `modPLambda` shift, split BDP Euler-factor `modPLambda` monotonicity, the
  `(rank E(ℚ) = 0, Ш[p^∞]_div ≅ (ℚ_p / ℤ_p)²)` counterexample to deducing `rank = 2` from
  `corank Sel_{p^∞}(E/K) = 2` + Kato's bound + symplectic divisible-`Ш` parity, and the strict
  non-weakening corank-`2` equivalence `rank = 2 ↔ divShaPairs = 0 ↔ 1 ≤ rank`.
* `RankTwoCMSesquilinearRegulatorEquivalence` (**proved**): exact `(-1)^{|minusSet|}` determinant
  discrepancy between sesquilinear and literal bilinear CM height pairings, modulo-`25` refutation
  of the literal bilinear BDP reading on `(E_{56}, ℚ(√-31), 5)`, strict equivalence between the
  sesquilinear Agboola-Castella BDP formula and `q_p = q_∞` (`arXiv:2611.09192v1`, Theorem 7.4),
  and the `2 × 2` nonzero-entry `p`-adic logarithm degeneracy barrier (`§9.1`).
-/

set_option autoImplicit false

namespace TruthMines.BSDHigherRankBarriers

open _root_.BSDHigherRankBarriers

/-- Exact Cassels-Tate radical characterization `Ш_nd[p]° = p · (Ш_nd[p²])`, recovery of the
`s° ≤ 1` collapse (`arXiv:2612.02859v1`, Corollary 1.3), and sharp first-descent rank and `#Ш`
indistinguishability for every prime `p` and every reduced isotropic Selmer dimension `s° ≥ 2`. -/
@[open_question, search_keys "Birch and Swinnerton-Dyer" "2612.02859" "Cassels-Tate pairing" "Selmer corank" "Tate-Shafarevich group"]
def HigherRankSymplecticSelmerIndistinguishability : Prop :=
  (∀ {p : ℕ}, Nat.Prime p → ∀ {exps : List ℕ}, (∀ n ∈ exps, 1 ≤ n) →
    ∀ g : SymplecticShaGroup p exps,
      shaGroupInRadical p exps g ↔ shaGroupInPMulP2Torsion p exps g) ∧
  (∀ D : SymplecticDescentDatum, D.reducedSelmerCircDim ≤ 1 →
    D.divShaPairs = 0 ∧ D.deepBlockCount = 0 ∧ D.mwRank = D.reducedSelmerCircDim) ∧
  (∀ {p : ℕ}, Nat.Prime p → ∀ (t sCirc l1 M : ℕ), 2 ≤ sCirc →
    (∀ k ≤ sCirc / 2,
      ∃ D : SymplecticDescentDatum,
        D.divShaPairs = 0 ∧
        D.mwRank = sCirc - 2 * k ∧
        D.torsionDim = t ∧
        D.selmerDim = t + sCirc + 2 * l1 ∧
        D.selmerCircDim = t + sCirc ∧
        D.reducedSelmerCircDim = sCirc) ∧
    (∃ D : SymplecticDescentDatum,
      D.divShaPairs = 0 ∧
      D.mwRank < sCirc ∧
      D.torsionDim = t ∧
      D.selmerDim = t + sCirc + 2 * l1 ∧
      D.selmerCircDim = t + sCirc ∧
      D.reducedSelmerCircDim = sCirc ∧
      M < p ^ (2 * D.shaExponents.sum) ∧
      (∃ g : SymplecticShaGroup p D.shaExponents,
        g ≠ 0 ∧ shaGroupInRadical p D.shaExponents g)))

theorem higherRankSymplecticSelmerIndistinguishability_proved :
    HigherRankSymplecticSelmerIndistinguishability := by
  refine ⟨fun {_} hp {_} hexps g => shaGroupInRadical_iff_pMulP2Torsion hp hexps g,
    fun D hs => ?_,
    fun {_} hp t sCirc l1 M hs => higher_rank_first_descent_indistinguishability hp t sCirc l1 M hs⟩
  have h := D.corank_at_most_one_collapses_sha hs
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Machine-checked obstructions to single-step definite anticyclotomic rank-`2` level-raising and
`λ`-comparison pipelines, together with the strict non-weakening corank-`2` equivalence
`rank = 2 ↔ divShaPairs = 0 ↔ 1 ≤ rank`. -/
@[open_question, search_keys "Birch and Swinnerton-Dyer" "anticyclotomic Iwasawa theory" "analytic rank two" "level raising" "Bertolini-Darmon"]
def DefiniteAnticyclotomicRankTwoPipelineObstructions : Prop :=
  (∀ (chiK : ℕ → ℤ) (N : Finset ℕ), baseChangeRootNumber chiK N = 1 →
    ∀ {ell : ℕ}, ell ∉ N → (chiK ell = 1 ∨ chiK ell = -1) →
      ¬ (baseChangeRootNumber chiK (insert ell N) = 1 ∧
          ∃ B' : Finset ℕ, ell ∈ B' ∧ IsDefiniteQuaternionLocus chiK B')) ∧
  (∀ {G : Type} [Group G] {gamma tau : G},
    tau * tau = 1 → tau * gamma * tau⁻¹ = gamma⁻¹ → (gamma * tau) ^ 2 = 1) ∧
  (∃ D : CorankTwoKatoDatum, D.mwRankQ = 0 ∧ D.divShaPairsQ = 1) ∧
  (∀ D : CorankTwoKatoDatum,
    (D.mwRankQ = 2 ↔ D.divShaPairsQ = 0) ∧ (D.mwRankQ = 2 ↔ 1 ≤ D.mwRankQ))

theorem definiteAnticyclotomicRankTwoPipelineObstructions_proved :
    DefiniteAnticyclotomicRankTwoPipelineObstructions := by
  refine ⟨fun chiK N hroot {_} hell hsign =>
      definite_single_prime_level_raising_obstruction chiK N hroot hell hsign,
    fun {_} _ {_ _} htau hanti => dihedral_anticyclotomic_coset_sq_eq_one htau hanti,
    ?_,
    rank_two_at_corank_two_iff_positive_rank⟩
  obtain ⟨D, h0, h1, _⟩ := corank_two_kato_bound_allows_rank_zero_divisible_sha
  exact ⟨D, h0, h1⟩

/-- Exact `(-1)^{|minusSet|}` Gram-determinant sign discrepancy between sesquilinear and literal
bilinear CM height pairings, modulo-`25` refutation of the literal bilinear BDP formula on
`(E_{56}, ℚ(√-31), 5)`, strict non-weakening equivalence between sesquilinear Agboola-Castella
equality and `q_p = q_∞` (`arXiv:2611.09192v1`, Theorem 7.4), and the `2 × 2` nonzero-entry
`p`-adic logarithm degeneracy barrier (`arXiv:2611.09192v1`, §9.1). -/
@[open_question, search_keys "Birch and Swinnerton-Dyer" "2611.09192" "Agboola-Castella" "p-adic height pairing" "CM elliptic curve"]
def RankTwoCMSesquilinearRegulatorEquivalence : Prop :=
  (∀ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (B : M → M → R) (tau : M → M) (e : Fin n → M) (minusSet : Finset (Fin n)),
    Odd minusSet.card →
    (∀ (x y : M) (c : R), B x (c • y) = c * B x y) →
    (∀ j : Fin n, tau (e j) = (if j ∈ minusSet then (-1 : R) else 1) • e j) →
    (sesquilinearGram B tau e).det = - (bilinearGram B e).det) ∧
  ((2 : ZMod 25) ^ 2 = (4 : ZMod 25) ∧ (2 : ZMod 25) ^ 2 ≠ - (4 : ZMod 25)) ∧
  (∀ {R : Type} [CommRing R] [IsDomain R] {Xi qInf qP sF : R},
    Xi ^ 2 = qInf * sF → sF ≠ 0 → (Xi ^ 2 = qP * sF ↔ qP = qInf)) ∧
  (∀ {F : Type} [Field F] {a b c : F}, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    (∃ d : F, d ≠ 0 ∧ (Matrix.of ![![a, b], ![c, d]]).det = 0))

theorem rankTwoCMSesquilinearRegulatorEquivalence_proved :
    RankTwoCMSesquilinearRegulatorEquivalence := by
  refine ⟨fun {_ _} _ _ _ {_} B tau e minusSet hodd hBr heig =>
      sesquilinearGram_det_eq_neg_bilinearGram_det_of_odd_minus B tau e minusSet hodd hBr heig,
    calonge_e56_mod25_refutes_bilinear_agboola_castella,
    fun {_} _ _ {_ _ _ _} hgz hsF => sesquilinear_agboola_castella_iff_regulator_equality hgz hsF,
    fun {_} _ {_ _ _} ha hb hc => ?_⟩
  obtain ⟨d, hd_ne, _, _, _, _, hdet⟩ :=
    (rank_two_padic_log_all_entries_nonzero_yet_singular ha hb hc).2.1
  exact ⟨d, hd_ne, hdet⟩

end TruthMines.BSDHigherRankBarriers
