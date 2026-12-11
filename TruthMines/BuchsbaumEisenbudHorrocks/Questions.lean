import Mathlib.RingTheory.Noetherian.Defs
import TruthMines.Frontier
import TruthMines.BuchsbaumEisenbudHorrocks.UniformizerTransferAndBockstein
import TruthMines.BuchsbaumEisenbudHorrocks.SymplecticKoszulModTwoCeiling
import TruthMines.BuchsbaumEisenbudHorrocks.VandermondeSocleBlowupBarrier

/-!
# Named Questions and Frontier for the Buchsbaum–Eisenbud–Horrocks and Mixed-Characteristic Total Rank Conjectures

The **Buchsbaum–Eisenbud–Horrocks (BEH) Rank Conjecture** (Buchsbaum and Eisenbud, *Amer. J. Math.*
99 (1977), 447–485; Horrocks, 1979) predicts that for every `c`-dimensional regular local ring
`(R, m)` and every nonzero finite-length `R`-module `M`, the `i`-th Betti number satisfies
`βᵢ^R(M) ≥ C(c, i)` for all `0 ≤ i ≤ c`. Avramov's weaker **Total Rank Conjecture** predicts
`∑_{i=0}^c βᵢ^R(M) ≥ 2^c`.

Following Walker (*Ann. of Math.* 186 (2017), resolving `p ≠ 2`) and VandeBogert–Walker (*Duke Math.
J.* 174 (2025), `arXiv:2305.09771`, resolving equicharacteristic `2` and proving `≥ 2^(c - 1)` in
mixed characteristic `(0, 2)` via mod-`2` reduction `P / 2P`), **mixed characteristic `(0, 2)` is
the sole remaining open case of the Total Rank Conjecture**, while the individual BEH Rank
Conjecture remains open in all characteristics for `c ≥ 5`.

This module registers:
* **Settled results**:
  1. `UntwistedUniformizerPowerBehAndTotalRankTransfer`: non-weakening uniformizer-power mapping-cone
     transfer of both individual BEH binomial bounds and the full `2^(d + 1)` Total Rank bound from
     `R / (π)` to `R` for arbitrary powers `π^a` (`a ≥ 1`) on `π`-torsion-free base modules.
  2. `CodimThreeGorensteinUfdBehAndTotalRankEight`: unconditional individual BEH bounds
     `βᵢ ≥ C(3, i)` and Total Rank bound `∑_{i=0}^3 βᵢ ≥ 8 = 2^3` for codimension-three Gorenstein
     resolutions over arbitrary local UFD domains (including mixed characteristic `(0, 2)`).
  3. `AllCodimModTwoBocksteinTotalRankCeiling`: for **every** codimension `c ≥ 3` (even or odd) and
     every field `k` of characteristic `2`, there exists a strictly minimal free complex `G` over
     `k[x₁, ..., x_{c-1}]` concentrated in `[0, c]` with the exact mod-`2` Bockstein homology
     profile (`H₀ ≅_k k`, `H₁ ≅_k k`, `H_{≥ 2} = 0`) and exact total Betti rank
     `2^(c - 1) + 2^(c / 2) < 2^c`, proving that VandeBogert–Walker Corollary 1.10 (`≥ 2^(c - 1)`)
     is asymptotically optimal among purely characteristic-two mod-`2` reduction arguments up to
     the vanishing relative term `2^{-⌈c/2⌉} → 0`.
  4. `MixedCharTwistedLiftConstantRankVsModTwoSocleBlowup`: functorial mixed-characteristic `(0, 2)`
     Vandermonde–Gorenstein twisted complete intersections over `ℤ[t][x, y, z]` achieving constant
     Koszul total Betti rank `16 = 2^4` for all `s ≥ 1` while their literal mod-`2` special fibers
     over `𝔽₂(t)[x, y, z]` exhibit unbounded socle growth `dim_k Soc(Q_s) ≥ 2s + 3 → ∞`.
* **Open frontier conjectures**:
  1. `MixedCharTwoTotalRankConjecture`: the remaining mixed-characteristic `(0, 2)` case of
     Avramov's Total Rank Conjecture `∑_{i=0}^c βᵢ^R(M) ≥ 2^c`.
  2. `BuchsbaumEisenbudHorrocksRankConjecture`: the individual binomial Betti bound
     `βᵢ^R(M) ≥ C(c, i)` for finite-length modules over `c`-dimensional regular local rings.
-/

set_option autoImplicit false

namespace TruthMines.BuchsbaumEisenbudHorrocks

/-! ## Settled questions -/

/-- **Non-Weakening Untwisted Uniformizer-Power BEH and Total Rank Transfer**:
For every commutative ring `R`, ideal `m`, nonzerodivisor `π ∈ m`, exponent `a ≥ 1`, and minimal
acyclic free resolution `G` of length `d` of a `π`-torsion-free `R`-module, both individual BEH
binomial bounds `βⱼ ≥ C(d, j)` and the `2^d` Total Rank bound on `G ⊗_R (R ⧸ (π))` transfer
unconditionally to `G.scalarCone (π ^ a)` of length `d + 1`. -/
@[open_question, search_keys "Buchsbaum-Eisenbud-Horrocks" "Total Rank Conjecture" "mixed characteristic" "mapping cone" "uniformizer transfer"]
def UntwistedUniformizerPowerBehAndTotalRankTransfer : Prop :=
  ∀ (R : Type) [CommRing R] (m : Ideal R) (π : R),
    π ∈ m → (∀ r : R, π * r = 0 → r = 0) →
    ∀ (G : BoundedFreeComplex R) (d a : ℕ), 1 ≤ a →
      G.IsMinimal m → G.IsAcyclicPos → G.SupportedUpTo d →
      (∀ x : Fin (G.rank 0) → R,
        π • x ∈ LinearMap.range (G.diff 0) → x ∈ LinearMap.range (G.diff 0)) →
      ((∀ j : ℕ, j ≤ d →
          Nat.choose d j ≤ (G.mapRing (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).rank j) →
        (∀ i : ℕ, i ≤ d + 1 → Nat.choose (d + 1) i ≤ (G.scalarCone (π ^ a)).rank i)) ∧
      (2 ^ d ≤ (G.mapRing (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).totalRank d →
        2 ^ (d + 1) ≤ (G.scalarCone (π ^ a)).totalRank (d + 1))

/-- Proof of `UntwistedUniformizerPowerBehAndTotalRankTransfer`. -/
theorem untwistedUniformizerPowerBehAndTotalRankTransfer_proved :
    UntwistedUniformizerPowerBehAndTotalRankTransfer := by
  intro R _ m π hπ_mem hπ_reg G d a ha hG_min hG_acyc hG_supp hG_tf
  refine ⟨fun hbeh => ?_, fun htot => ?_⟩
  · exact (BoundedFreeComplex.untwistedUniformizerPower_beh_transfer
      hπ_mem hπ_reg ha hG_min hG_acyc hG_supp hG_tf hbeh).2.2.2.2
  · exact (BoundedFreeComplex.untwistedUniformizerPower_totalRank_transfer
      hπ_mem hπ_reg ha hG_min hG_acyc hG_supp hG_tf htot).2.2.2

/-- **Codimension-Three Gorenstein UFD Individual BEH and Total Rank Lower Bound (`≥ 8`)**:
Over every local unique factorization domain `(R, m)` (including mixed-characteristic `(0, 2)`
regular local rings), every minimal codimension-three Gorenstein resolution `P` of a proper
codimension-three quotient (`rank 0 = 1`, `rank 3 = 1`, `ker d₂ = 0`, nonzero `d₀` with no common
divisor in `m`) satisfies `βᵢ ≥ C(3, i)` for all `i ≤ 3` and `∑_{i=0}^3 βᵢ ≥ 8 = 2^3`. -/
@[open_question, search_keys "Buchsbaum-Eisenbud-Horrocks" "codimension three Gorenstein" "Buchsbaum-Eisenbud structure theorem" "total rank eight" "mixed characteristic"]
def CodimThreeGorensteinUfdBehAndTotalRankEight : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (m : Ideal R),
    (1 : R) ∉ m → (∀ r : R, ¬ IsUnit r → r ∈ m) →
    ∀ (P : BoundedFreeComplex R),
      P.rank 0 = 1 → P.rank 3 = 1 →
      P.IsMinimal m → P.IsAcyclicPos →
      LinearMap.ker (P.diff 2) = ⊥ →
      (∃ (v : Fin (P.rank 1) → R) (j : Fin (P.rank 0)), P.diff 0 v j ≠ 0) →
      (∀ a ∈ m, ¬ ∀ (v : Fin (P.rank 1) → R) (j : Fin (P.rank 0)), a ∣ P.diff 0 v j) →
      (∀ i : ℕ, i ≤ 3 → Nat.choose 3 i ≤ P.rank i) ∧ 8 ≤ P.totalRank 3

/-- Proof of `CodimThreeGorensteinUfdBehAndTotalRankEight`. -/
theorem codimThreeGorensteinUfdBehAndTotalRankEight_proved :
    CodimThreeGorensteinUfdBehAndTotalRankEight :=
  fun _ _ _ _ _ hm_proper hm_local _ hr_bot hr_top hmin hacyc hker hnz hcop =>
    BoundedFreeComplex.codimThreeGorenstein_totalRank_ge_eight
      hm_proper hm_local hr_bot hr_top hmin hacyc hker hnz hcop

/-- **All-Codimension Characteristic-Two Symplectic-Koszul Mod-Two Bockstein Ceiling**:
For every mixed-characteristic codimension `c ≥ 3` (even or odd) and every field `k` of
characteristic `2`, there exists a strictly minimal free complex `G` over `k[x₁, ..., x_{c-1}]`
concentrated in `[0, c]` with the exact mod-`2` Bockstein homology profile
(`H₀(G) ≅_k k`, `H₁(G) ≅_k k`, `H_{≥ 2}(G) = 0`) whose total Betti rank equals
`2^(c - 1) + 2^(c / 2) < 2^c` (for instance `6 < 8` at `c = 3` and `12 < 16` at `c = 4`). -/
@[open_question, search_keys "VandeBogert" "Walker" "2305.09771" "Total Rank Conjecture" "characteristic two" "Symplectic-Koszul"]
def AllCodimModTwoBocksteinTotalRankCeiling : Prop :=
  ∀ (c : ℕ), 3 ≤ c →
    ∀ (k : Type) [Field k] [CharP k 2],
      ∃ G : BoundedFreeComplex (MvPolynomial (Fin (c - 1)) k),
        let m := RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin (c - 1)) k →+* k)
        G.SupportedUpTo c ∧
        G.IsMinimal m ∧
        Nonempty (G.zerothHomology ≃ₗ[k] k) ∧
        Nonempty (G.posHomology 0 ≃ₗ[k] k) ∧
        (∀ j : ℕ, LinearMap.ker (G.diff (j + 1)) = LinearMap.range (G.diff (j + 2))) ∧
        G.totalRank c = 2 ^ (c - 1) + 2 ^ (c / 2) ∧
        2 ^ (c - 1) < G.totalRank c ∧
        G.totalRank c < 2 ^ c

/-- Proof of `AllCodimModTwoBocksteinTotalRankCeiling`. -/
theorem allCodimModTwoBocksteinTotalRankCeiling_proved :
    AllCodimModTwoBocksteinTotalRankCeiling :=
  fun _ hc k _ _ => modTwoBocksteinCeiling_all_codim hc k

private instance factPrimeTwoQuestions : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **Mixed-Characteristic `(0, 2)` Constant Total Rank vs. Mod-Two Special-Fiber Socle Blowup**:
The functorial mod-`2` specialization `ℤ[t] →+* 𝔽₂(t)` (`2 ↦ 0`, `t ↦ X`) sends the family of
codimension-four mixed-characteristic `(0, 2)` twisted complete intersections
`(x^(2s + 1), y^(2s + 1), z^(2s + 1), 2 - f_s)` over `ℤ[t][x, y, z]`—each minimally resolved with
constant Koszul total Betti rank `16 = 2^4`—to the characteristic-two compressed Gorenstein
quotients `Q_s = 𝔽₂(t)[x, y, z] / (x^(2s + 1), y^(2s + 1), z^(2s + 1), f_s)` whose socle dimension
satisfies `dim_{𝔽₂(t)} Soc(Q_s) ≥ 2s + 3` for all `s ≥ 1`. -/
@[open_question, search_keys "Buchsbaum-Eisenbud-Horrocks" "mixed characteristic two" "compressed Gorenstein" "Vandermonde Hankel" "socle dimension blowup"]
def MixedCharTwistedLiftConstantRankVsModTwoSocleBlowup : Prop :=
  let B := Polynomial ℤ
  let k := RatFunc (ZMod 2)
  let modTwoHom : B →+* k :=
    Polynomial.eval₂RingHom (Int.castRingHom k) (RatFunc.X : k)
  modTwoHom (2 : B) = 0 ∧
  modTwoHom (Polynomial.X : B) = (RatFunc.X : k) ∧
  ∀ {s : ℕ}, 1 ≤ s →
    let rLift := twistedUniformizerSeq (fun _ : Fin 3 => 2 * s + 1) (2 : B)
      (vandermondeDualPoly s (Polynomial.X : B))
    let K := iteratedScalarCone rLift
    let M := Ideal.span (insert (MvPolynomial.C (2 : B))
      (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) B)))
    K.SupportedUpTo 4 ∧
    K.IsMinimal M ∧
    (∀ i : ℕ, LinearMap.ker (K.diff i) = LinearMap.range (K.diff (i + 1))) ∧
    K.totalRank 4 = 16 ∧
    Ideal.span (Set.range (MvPolynomial.map modTwoHom ∘ rLift)) =
      vandermondeSpecialFiberIdeal s (RatFunc.X : k) ∧
    2 * s + 3 ≤ Module.finrank k (vandermondeSpecialFiberSocle s (RatFunc.X : k))

/-- Proof of `MixedCharTwistedLiftConstantRankVsModTwoSocleBlowup`. -/
theorem mixedCharTwistedLiftConstantRankVsModTwoSocleBlowup_proved :
    MixedCharTwistedLiftConstantRankVsModTwoSocleBlowup :=
  exactVandermondeLift_constantRank_and_specialFiber

/-! ## Open frontier questions -/

/-- Exact predicate characterizing a `c`-dimensional Noetherian regular local ring `(R, m)`:
`R` is Noetherian, `m` is the unique maximal ideal of `R` (`m.IsMaximal` and every non-unit of `R`
lies in `m`), and `m` is generated by a regular sequence of length `c`. -/
def IsRegularLocalRingOfDim (R : Type) [CommRing R] (m : Ideal R) (c : ℕ) : Prop :=
  IsNoetherianRing R ∧
  m.IsMaximal ∧
  (∀ r : R, ¬ IsUnit r → r ∈ m) ∧
  ∃ x : Fin c → R, IsRegularSequence x ∧ m = Ideal.span (Set.range x)

/-- **Mixed-Characteristic `(0, 2)` Total Rank Conjecture**:
For every `c`-dimensional regular local ring `(R, m)` of mixed characteristic `(0, 2)` (`R` has
characteristic `0` while the residue field `R ⧸ m` has characteristic `2`) and every minimal free
resolution `P` of length `c` of a nonzero finite-length `R`-module (`m^N · H₀(P) = 0`), does the
total Betti rank satisfy `∑_{i=0}^c βᵢ^R(H₀(P)) ≥ 2^c`?
This is the sole remaining open case of Avramov's Total Rank Conjecture after Walker (2017) and
VandeBogert–Walker (2025). -/
@[open_question, search_keys "Total Rank Conjecture" "mixed characteristic two" "VandeBogert" "Walker" "Avramov" "Buchsbaum-Eisenbud-Horrocks"]
def MixedCharTwoTotalRankConjecture : Prop :=
  ∀ (R : Type) [CommRing R] (m : Ideal R) (c : ℕ),
    IsRegularLocalRingOfDim R m c →
    CharZero R →
    CharP (R ⧸ m) 2 →
    ∀ (P : BoundedFreeComplex R),
      P.SupportedUpTo c →
      P.IsMinimal m →
      P.IsAcyclicPos →
      Nontrivial P.zerothHomology →
      (∃ N : ℕ, ∀ a ∈ m ^ N, ∀ z : P.zerothHomology, a • z = 0) →
      2 ^ c ≤ P.totalRank c

/-- **Buchsbaum–Eisenbud–Horrocks Individual Rank Conjecture (1977/1979)**:
For every `c`-dimensional regular local ring `(R, m)` and every minimal free resolution `P` of
length `c` of a nonzero finite-length `R`-module (`m^N · H₀(P) = 0`), does the `i`-th Betti number
satisfy the binomial lower bound `βᵢ^R(H₀(P)) ≥ C(c, i)` for all `0 ≤ i ≤ c`? -/
@[open_question, search_keys "Buchsbaum-Eisenbud-Horrocks conjecture" "Horrocks rank conjecture" "binomial Betti bounds" "finite length modules" "regular local ring"]
def BuchsbaumEisenbudHorrocksRankConjecture : Prop :=
  ∀ (R : Type) [CommRing R] (m : Ideal R) (c : ℕ),
    IsRegularLocalRingOfDim R m c →
    ∀ (P : BoundedFreeComplex R),
      P.SupportedUpTo c →
      P.IsMinimal m →
      P.IsAcyclicPos →
      Nontrivial P.zerothHomology →
      (∃ N : ℕ, ∀ a ∈ m ^ N, ∀ z : P.zerothHomology, a • z = 0) →
      ∀ i : ℕ, i ≤ c → Nat.choose c i ≤ P.rank i

end TruthMines.BuchsbaumEisenbudHorrocks
