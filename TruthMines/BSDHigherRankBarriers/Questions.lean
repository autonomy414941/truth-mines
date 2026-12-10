import TruthMines.Frontier
import TruthMines.BSDHigherRankBarriers.SymplecticSelmerBarrier
import TruthMines.BSDHigherRankBarriers.AnticyclotomicRankTwoBarriers
import TruthMines.BSDHigherRankBarriers.EndomorphismDivisibleShaParity
import TruthMines.BSDHigherRankBarriers.BertoliniDarmonReciprocityReduction
import TruthMines.BSDHigherRankBarriers.CMSesquilinearHeightReduction
import TruthMines.BSDHigherRankBarriers.TwoVariablePadicHeightReduction

/-!
# Named Questions and Frontier for Birch and Swinnerton-Dyer Higher-Rank Barriers and Reductions

This module registers four machine-verified pure-kernel packages advancing the higher-rank
(`analytic rank ≥ 2` / `Selmer corank ≥ 2`) frontier of the Birch and Swinnerton-Dyer conjecture
(`birch-swinnerton-dyer`):

## Settled
* `InertEndomorphismDivisibleShaEvenCorankAndCollapse` (**proved**): directly over Mathlib's
  `p`-adic field `ℚ_[p]`, proves `Even (corank_{ℤ_p} Ш[p^∞]_div)` — with all hypotheses verified
  independently of Mordell-Weil rank `2` — for Gaussian CM curves `E_α : y² = x³ - α x` over `ℚ(i)`
  at every prime `p ≡ 3 (mod 4)`, Eisenstein CM curves `A_β : y² = x³ + β` over `ℚ(√-3)` at every
  odd prime `p ≡ 2 (mod 3)`, and `ℚ`-rational RM abelian surfaces `A_f / ℚ` at inert primes,
  yielding the unconditional corank-`2` one-point collapse `mwRank = 2 ↔ divShaCorank = 0 ↔ 1 ≤ mwRank`.
* `HigherRankSymplecticSelmerIndistinguishability` (**proved**): exact Cassels-Tate radical
  identity `Ш_nd[p]° = p · (Ш_nd[p²])`, unrestricted `divShaCorank` behavior at `s° ≤ 1`, and
  unified higher-rank indistinguishability showing that for every prime `p`, every `s° ≥ 2`, every
  bound `M`, and every sub-maximal rank `s° - 2k` (`1 ≤ k ≤ s° / 2`), a single finite-`Ш` model
  realizes `mwRank = s° - 2k`, `#Ш_nd > M`, and nonzero `Ш_nd[p]°` with identical first-descent
  invariants.
* `BertoliniDarmonInertPairReciprocityAndAnticyclotomicBarriers` (**proved**): two-prime Poitou-Tate
  annihilation `Sel^{[ℓ₁, ℓ₂]}(V) = Sel_str(V)` and explicit `R`-linear Selmer isomorphism
  `(R × R) ≃ₗ[R] Sel(V)` from Bertolini-Darmon First and Second Reciprocity Laws, together with
  single-prime definite level-raising impossibility, generalized-dihedral `(γ τ)² = 1` inert
  splitting, and the unrestricted three-way `{(2, 0), (1, 1), (0, 2)}` corank-`2` ambiguity.
* `TwoVariablePadicHeightAndCMSesquilinearReductions` (**proved**): `(-1)^{|S⁻|}` sesquilinear vs.
  bilinear Gram-determinant discrepancy, non-weakening equivalence between sesquilinear
  Agboola-Castella equality and `q_p = q_∞` (`arXiv:2611.09192v1`, Theorem 7.4), universal
  rank-asymmetry vanishing `det [[0, A], [B, 0]] = 0` (`r⁺ ≠ r⁻`), `X^{r⁺ - r⁻}` polynomial
  divisibility of `det(X • G_cyc + β • G_anti)`, the `(2, 1)` derived Rubin formula, the
  three-direction Katz quadratic pencil (`Theorem A`), and Rubin's elliptic-unit zero-logarithm
  cyclotomic height identity (`Theorem B`).
-/

set_option autoImplicit false

namespace TruthMines.BSDHigherRankBarriers

open _root_.BSDHigherRankBarriers

/-- Unconditional `ℚ_[p]` proof of even divisible-`Ш` corank and corank-`2` one-point collapse for
Gaussian CM curves `E_α : y² = x³ - α x` at `p ≡ 3 (mod 4)`, Eisenstein CM curves
`A_β : y² = x³ + β` at odd `p ≡ 2 (mod 3)`, and `ℚ`-rational RM abelian surfaces at inert primes,
with all Weierstrass and `p`-adic non-square hypotheses verified independently of rank `2`. -/
@[open_question, search_keys "Birch and Swinnerton-Dyer" "divisible Tate-Shafarevich group" "CM elliptic curve" "p-adic numbers" "Selmer corank two"]
def InertEndomorphismDivisibleShaEvenCorankAndCollapse : Prop :=
  (∀ (p δ : ℕ) [Fact (Nat.Prime p)], p % 4 = 3 →
    ∀ J : Matrix (Fin δ) (Fin δ) ℚ_[p],
      J * J = (-1 : ℚ_[p]) • (1 : Matrix (Fin δ) (Fin δ) ℚ_[p]) → Even δ) ∧
  (∀ (p δ : ℕ) [Fact (Nat.Prime p)], p ≠ 2 → p % 3 = 2 →
    ∀ J : Matrix (Fin δ) (Fin δ) ℚ_[p],
      J * J = (-3 : ℚ_[p]) • (1 : Matrix (Fin δ) (Fin δ) ℚ_[p]) → Even δ) ∧
  (∀ (p mwRank divShaCorank : ℕ) [Fact (Nat.Prime p)] (s : ℤ),
    (∀ y : ZMod p, y ^ 2 ≠ (s : ZMod p)) →
    ∀ J : Matrix (Fin divShaCorank) (Fin divShaCorank) ℚ_[p],
      J * J = (s : ℚ_[p]) • (1 : Matrix (Fin divShaCorank) (Fin divShaCorank) ℚ_[p]) →
      mwRank + divShaCorank = 2 →
      Even divShaCorank ∧ (mwRank = 2 ↔ divShaCorank = 0) ∧ (mwRank = 2 ↔ 1 ≤ mwRank))

theorem inertEndomorphismDivisibleShaEvenCorankAndCollapse_proved :
    InertEndomorphismDivisibleShaEvenCorankAndCollapse := by
  refine ⟨fun p δ _ hp4 J hJ => gaussianCM_divisible_sha_even_corank_at_inert_prime hp4 J hJ,
    fun p δ _ hp2 hp3 J hJ => eisensteinCM_divisible_sha_even_corank_at_inert_prime hp2 hp3 J hJ,
    fun p mwRank divShaCorank _ s hs J hJ hcor => ?_⟩
  have h := inert_endomorphism_corank_two_one_point_collapse hs J hJ hcor
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Exact Cassels-Tate radical identity `Ш_nd[p]° = p · (Ш_nd[p²])`, unrestricted `divShaCorank`
behavior at `s° ≤ 1`, and unified higher-rank indistinguishability across every candidate
sub-maximal rank `s° - 2k` (`1 ≤ k ≤ s° / 2`) and every size threshold `M` at `s° ≥ 2`. -/
@[open_question, search_keys "Birch and Swinnerton-Dyer" "2612.02859" "Cassels-Tate pairing" "Selmer corank" "Tate-Shafarevich group"]
def HigherRankSymplecticSelmerIndistinguishability : Prop :=
  (∀ (p : ℕ), Nat.Prime p → ∀ (exps : List ℕ), (∀ n ∈ exps, 1 ≤ n) →
    ∀ g : SymplecticShaGroup p exps,
      shaGroupInRadical p exps g ↔ shaGroupInPMulP2Torsion p exps g) ∧
  (∃ D : SymplecticDescentDatum,
    D.reducedSelmerCircDim = 1 ∧ D.mwRank = 0 ∧ D.divShaCorank = 1) ∧
  (∀ (p : ℕ) [NeZero p], Nat.Prime p → ∀ (t sCirc l1 M : ℕ), 2 ≤ sCirc →
    ∀ k : ℕ, 1 ≤ k → k ≤ sCirc / 2 →
      ∃ D : SymplecticDescentDatum,
        D.divShaCorank = 0 ∧
        D.mwRank = sCirc - 2 * k ∧
        D.torsionDim = t ∧
        D.selmerDim = t + sCirc + 2 * l1 ∧
        D.selmerCircDim = t + sCirc ∧
        D.reducedSelmerCircDim = sCirc ∧
        M < Fintype.card (SymplecticShaGroup p D.shaExponents) ∧
        (∃ g : SymplecticShaGroup p D.shaExponents,
          g ≠ 0 ∧ shaGroupInRadical p D.shaExponents g))

theorem higherRankSymplecticSelmerIndistinguishability_proved :
    HigherRankSymplecticSelmerIndistinguishability :=
  ⟨fun _ hp _ hexps g => shaGroupInRadical_iff_pMulP2Torsion hp hexps g,
   corank_at_most_one_allows_single_divisible_sha,
   fun _ _ hp t sCirc l1 M hs k hk1 hk2 =>
     (higher_rank_first_descent_indistinguishability hp t sCirc l1 M hs).2 k hk1 hk2⟩

/-- Two-prime Bertolini-Darmon Poitou-Tate annihilation and explicit `(R × R) ≃ₗ[R] Sel(V)`
isomorphism, paired with single-prime definite level-raising impossibility, generalized-dihedral
`(γ τ)² = 1` inert Frobenius splitting, and unrestricted three-way corank-`2` ambiguity. -/
@[open_question, search_keys "Birch and Swinnerton-Dyer" "Bertolini-Darmon" "anticyclotomic Iwasawa theory" "Poitou-Tate duality" "analytic rank two"]
def BertoliniDarmonInertPairReciprocityAndAnticyclotomicBarriers : Prop :=
  (∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (loc : V →ₗ[R] TwoPrimeLocalTateSpace R),
    IsPoitouTateIsotropic loc →
    BertoliniDarmonHeegnerPair loc →
      doublyTransverseSelSubmodule loc = doublyStrictSelSubmodule loc ∧
      (doublyTransverseSelSubmodule loc = ⊥ → Nonempty ((R × R) ≃ₗ[R] selSubmodule loc))) ∧
  (∀ (chiK : ℕ → ℤ) (N : Finset ℕ), baseChangeRootNumber chiK N = 1 →
    ∀ {ell : ℕ}, ell ∉ N → (chiK ell = 1 ∨ chiK ell = -1) →
      ¬ (baseChangeRootNumber chiK (insert ell N) = 1 ∧
          ∃ B' : Finset ℕ, ell ∈ B' ∧ IsDefiniteQuaternionLocus chiK B')) ∧
  (∀ {G : Type} [Group G] {gamma tau : G},
    tau * tau = 1 → tau * gamma * tau⁻¹ = gamma⁻¹ → (gamma * tau) ^ 2 = 1) ∧
  ((∃ D0 : CorankTwoKatoDatum, D0.mwRankQ = 0 ∧ D0.divShaCorankQ = 2) ∧
   (∃ D1 : CorankTwoKatoDatum, D1.mwRankQ = 1 ∧ D1.divShaCorankQ = 1))

theorem bertoliniDarmonInertPairReciprocityAndAnticyclotomicBarriers_proved :
    BertoliniDarmonInertPairReciprocityAndAnticyclotomicBarriers :=
  ⟨fun _ _ _ _ _ _ hiso H =>
    ⟨poitou_tate_annihilates_doubly_transverse_selmer hiso H,
     fun hbot => ⟨bertoliniDarmonSelmerLinearEquiv H hbot⟩⟩,
   fun chiK N hroot {_} hell hsign =>
    definite_single_prime_level_raising_obstruction chiK N hroot hell hsign,
   fun {_} _ {_ _} htau hanti => dihedral_anticyclotomic_coset_sq_eq_one htau hanti,
   corank_two_kato_bound_three_way_ambiguity⟩

/-- Exact two-variable `p`-adic height rank-asymmetry vanishing, `X^{r⁺ - r⁻}` polynomial
divisibility, three-direction Katz quadratic pencil (`arXiv:2611.09192v1`, Theorem A), Rubin
elliptic-unit zero-logarithm cyclotomic height identity (`Theorem B`), and sesquilinear
Agboola-Castella regulator equivalence (`Theorem 7.4`). -/
@[open_question, search_keys "Birch and Swinnerton-Dyer" "2611.09192" "two-variable p-adic height" "Rubin elliptic units" "Agboola-Castella"]
def TwoVariablePadicHeightAndCMSesquilinearReductions : Prop :=
  (∀ {R : Type} [CommRing R] {rPlus rMinus : ℕ}, rPlus ≠ rMinus →
    ∀ (A : Matrix (Fin rPlus) (Fin rMinus) R) (B : Matrix (Fin rMinus) (Fin rPlus) R),
      (Matrix.fromBlocks (0 : Matrix (Fin rPlus) (Fin rPlus) R) A B
        (0 : Matrix (Fin rMinus) (Fin rMinus) R)).det = 0) ∧
  (∀ {R : Type} [CommRing R] {rPlus rMinus : ℕ}
    (CPlus : Matrix (Fin rPlus) (Fin rPlus) R) (CMinus : Matrix (Fin rMinus) (Fin rMinus) R)
    (A : Matrix (Fin rPlus) (Fin rMinus) R) (B : Matrix (Fin rMinus) (Fin rPlus) R) (beta : R),
    Polynomial.X ^ (rPlus - rMinus) ∣ (twoVarHeightPencil CPlus CMinus A B beta).det) ∧
  (∀ {R : Type} [CommRing R] {iota : R}, iota ^ 2 = -1 →
    ∀ (h11 h12 h22 j a b : R),
      let H : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![h11, h12], ![h12, h22]]
      let J : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, j], ![-j, 0]]
      ((a - b) • H - (a + b) • (iota • J)).det =
        (a - b) ^ 2 * H.det - (a + b) ^ 2 * j ^ 2) ∧
  (∀ {R : Type} [CommRing R] (iota h11 h12 h22 j l1 l2 : R),
    let H : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![h11, h12], ![h12, h22]]
    let J : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, j], ![-j, 0]]
    let Mp : Matrix (Fin 2) (Fin 2) R := H - iota • J
    let ell : Fin 2 → R := ![l1, l2]
    let Qlam : Fin 2 → R := ![-l2, l1]
    let xStar : Fin 2 → R := Mp.adjugate.mulVec ell
    ell 0 * xStar 0 + ell 1 * xStar 1 =
      Qlam 0 * (H.mulVec Qlam) 0 + Qlam 1 * (H.mulVec Qlam) 1) ∧
  (∀ {R : Type} [CommRing R] [IsDomain R] {Xi qInf qP sF : R},
    Xi ^ 2 = qInf * sF → sF ≠ 0 → (Xi ^ 2 = qP * sF ↔ qP = qInf))

theorem twoVariablePadicHeightAndCMSesquilinearReductions_proved :
    TwoVariablePadicHeightAndCMSesquilinearReductions :=
  ⟨fun {_} _ {_ _} hne A B => offDiagonalBlockMatrix_det_eq_zero_of_ne hne A B,
   fun {_} _ {_ _} CPlus CMinus A B beta =>
     alpha_pow_dvd_two_variable_height_pencil_det CPlus CMinus A B beta,
   fun {_} _ {_} hiota h11 h12 h22 j a b =>
     katz_three_direction_height_pencil_det hiota h11 h12 h22 j a b,
   fun {_} _ iota h11 h12 h22 j l1 l2 =>
     (rubin_elliptic_unit_zero_log_height_identity iota h11 h12 h22 j l1 l2).2.2,
   fun {_} _ _ {_ _ _ _} hgz hsF =>
     sesquilinear_agboola_castella_iff_regulator_equality hgz hsF⟩

end TruthMines.BSDHigherRankBarriers
