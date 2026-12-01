import TruthMines.Frontier
import TruthMines.PropertyD.Defs
import TruthMines.PropertyD.GaloisRing
import TruthMines.PropertyD.Construction
import TruthMines.PropertyD.Necessity
import TruthMines.PropertyD.SimpleProducts
import TruthMines.PropertyD.SolvableEscape
import TruthMines.PropertyD.PerfectSemidirect
import TruthMines.PropertyD.QuotientCenterlessProd

/-!
# Named Questions and Frontier for Property D in Finite Groups

This module registers the settled theorems arising from Angsuman Das,
*Finite groups with no two normal subgroups of the same order*, `arXiv:2611.36043v1` (2026)
(building on Marius Tărnăuceanu's class `𝒢`, 2005, MR 2360443):

## Settled
1. `DasProblem7_1` — Complete positive resolution of Problem 7.1: for every positive integer `n`,
   a non-cyclic finite group of order `n` with property `D` exists iff a non-nilpotent finite group
   of order `n` exists.
2. `PropertyDOrderCharacterization` — Explicit arithmetic characterization of those orders `n ≥ 1`
   via Pazderski's condition (`∃ distinct primes p, q ∣ n, 1 ≤ k ≤ v_p(n), q ∣ p^k - 1`).
3. `SimpleProductPropertyDCharacterization` — Complete characterization for direct products of
   finite non-abelian simple groups (Problem 7.3, first concrete class): subset-product injectivity.
4. `AlternatingTripleNotPropertyD` — Infinite family `A_m × A_{m!/2 - 1} × A_{m!/2}` (`m ≥ 5`)
   showing pairwise distinct non-abelian simple factor orders do not suffice for property `D`.
5. `QuasisimplePropertyDCharacterization` — Complete characterization for finite quasisimple
   perfect groups (Problem 7.3): `HasPropertyD G ↔ IsCyclic (Subgroup.center G)`.
6. `CentralExtSimpleProductPropertyDCharacterization` — Complete characterization for finite
   central extensions `G` with `G / Z(G) ≃* ∏ i, S i` (`S i` finite non-abelian simple).
7. `SolvablePropertyDEscapesDasCriteria` — Shows that the `< 200` coverage of Das's four structural
   criteria (Section 7, motivating Problem 7.2) does not extend to all finite solvable groups:
   there exists a finite solvable property-`D` group (witnessed at order
   `2^23 * 5 * 17 * 11 = 7,843,348,480`) simultaneously escaping Proposition 4.1, Theorem 5.1 /
   Remark 5.2, Theorem 5.4, and Theorem 6.1.

## Open directions left outside this formalization
- Problem 7.2: classification of finite solvable groups with property `D` (beyond cyclic Fitting
  subgroup).
- Problem 7.3 (general case): non-solvable groups and non-semisimple perfect groups outside central
  extensions of direct products of finite non-abelian simple groups.
-/

set_option autoImplicit false

namespace TruthMines.PropertyD

/-! ## Settled questions -/

/-- **Das Problem 7.1 (`arXiv:2611.36043v1`, Section 7)**:
For every positive integer `n`, there exists a finite non-cyclic group of order `n` with property
`D` if and only if there exists a finite non-nilpotent group of order `n`. -/
@[open_question, search_keys "2611.36043" "Angsuman Das" "property D" "Problem 7.1"]
def DasProblem7_1 : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    ((∃ (G : Type) (_ : Group G) (_ : Finite G),
        Nat.card G = n ∧ HasPropertyD G ∧ ¬ IsCyclic G) ↔
     (∃ (G : Type) (_ : Group G) (_ : Finite G),
        Nat.card G = n ∧ ¬ Group.IsNilpotent G))

theorem dasProblem7_1_proved : DasProblem7_1 :=
  fun _ hn => das_problem_7_1 hn

/-- **Arithmetic Characterization of Non-Cyclic Property-`D` Orders (`arXiv:2611.36043v1`, Problem 7.1)**:
For every positive integer `n`, there exists a finite non-cyclic group of order `n` with property
`D` if and only if `PazderskiCondition n` holds. -/
@[open_question, search_keys "2611.36043" "Pazderski" "property D"]
def PropertyDOrderCharacterization : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    ((∃ (G : Type) (_ : Group G) (_ : Finite G),
        Nat.card G = n ∧ HasPropertyD G ∧ ¬ IsCyclic G) ↔
     PazderskiCondition n)

theorem propertyDOrderCharacterization_proved : PropertyDOrderCharacterization :=
  fun _ hn => hasPropertyD_noncyclic_order_iff hn

/-- **Partial case of Problem 7.3 (Direct Products of Non-Abelian Simple Groups)**:
A finite direct product `∏ i, S i` of finite non-abelian simple groups has property `D` if and only
if the subset-product map `I ↦ ∏ i ∈ I, Nat.card (S i)` is injective on `Finset ι` (Problem 7.3 in
general remains open). -/
@[open_question, search_keys "2611.36043" "Problem 7.3" "direct product" "simple"]
def SimpleProductPropertyDCharacterization : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (S : ι → Type) [∀ i, Group (S i)] [∀ i, Finite (S i)],
    (∀ i, IsSimpleGroup (S i)) →
    (∀ i, ¬ IsMulCommutative (S i)) →
    (HasPropertyD (∀ i, S i) ↔
      Function.Injective (fun I : Finset ι => ∏ i ∈ I, Nat.card (S i)))

theorem simpleProductPropertyDCharacterization_proved :
    SimpleProductPropertyDCharacterization :=
  fun _ _ _ _ _ _ hsimple hnonab =>
    hasPropertyD_pi_nonabelian_simple_iff hsimple hnonab

/-- **Partial case of Problem 7.3 (Pairwise Distinct Factor Orders Do Not Suffice)**:
For every `m ≥ 5`, `A_m × A_{m!/2 - 1} × A_{m!/2}` is a direct product of three finite non-abelian
simple groups with pairwise distinct orders that fails property `D` (Problem 7.3 in general remains
open). -/
@[open_question, search_keys "2611.36043" "Problem 7.3" "alternating"]
def AlternatingTripleNotPropertyD : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    (∀ i : Fin 3, IsSimpleGroup (altTriple m i) ∧ ¬ IsMulCommutative (altTriple m i)) ∧
    Function.Injective (fun i : Fin 3 => Nat.card (altTriple m i)) ∧
    ¬ HasPropertyD (∀ i : Fin 3, altTriple m i)

theorem alternatingTripleNotPropertyD_proved : AlternatingTripleNotPropertyD :=
  fun _ hm => alternating_triple_not_hasPropertyD hm

/-- **Partial case of Problem 7.3 (Quasisimple Perfect Groups)**:
A finite perfect group `G` (`commutator G = ⊤`) whose central quotient `G ⧸ Z(G)` is simple has
property `D` if and only if its center `Z(G)` is cyclic (Problem 7.3 in general remains open). -/
@[open_question, search_keys "2611.36043" "Problem 7.3" "quasisimple" "perfect"]
def QuasisimplePropertyDCharacterization : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ → IsSimpleGroup (G ⧸ Subgroup.center G) →
    (HasPropertyD G ↔ IsCyclic (Subgroup.center G))

theorem quasisimplePropertyDCharacterization_proved : QuasisimplePropertyDCharacterization :=
  fun _ _ _ hperf hsimple => hasPropertyD_quasisimple_iff hperf hsimple

/-- **Partial case of Problem 7.3 (Central Extensions of Direct Products of Non-Abelian Simple Groups)**:
Exact arithmetic characterization of property `D` for every finite group `G` whose central quotient
`G ⧸ Z(G)` is isomorphic to a finite direct product of finite non-abelian simple groups (Problem 7.3
in general remains open). -/
@[open_question, search_keys "2611.36043" "Problem 7.3" "central extension"]
def CentralExtSimpleProductPropertyDCharacterization : Prop :=
  ∀ (G : Type) [Group G] [Finite G]
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (S : ι → Type) [∀ i, Group (S i)] [∀ i, Finite (S i)],
    (∀ i, IsSimpleGroup (S i)) →
    (∀ i, ¬ IsMulCommutative (S i)) →
    ∀ e : G ⧸ Subgroup.center G ≃* ∀ i, S i,
      let π : G →* ∀ i, S i := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center G))
      let G_of : Finset ι → Subgroup G := fun I => (coordSubgroup I).comap π
      let E_of : Finset ι → Subgroup G := fun I => ⁅G_of I, G_of I⁆
      HasPropertyD G ↔
        ∀ (I₁ I₂ : Finset ι) (C₁ C₂ : Subgroup G),
          E_of I₁ ⊓ Subgroup.center G ≤ C₁ → C₁ ≤ Subgroup.center G →
          E_of I₂ ⊓ Subgroup.center G ≤ C₂ → C₂ ≤ Subgroup.center G →
          Nat.card C₁ * ∏ i ∈ I₁, Nat.card (S i) = Nat.card C₂ * ∏ i ∈ I₂, Nat.card (S i) →
          I₁ = I₂ ∧ C₁ = C₂

theorem centralExtSimpleProductPropertyDCharacterization_proved :
    CentralExtSimpleProductPropertyDCharacterization :=
  fun _ _ _ _ _ _ _ _ _ hsimple hnonab e =>
    hasPropertyD_central_ext_pi_simple_iff hsimple hnonab e

/-- **Solvable Property-`D` Group Not Covered by Das's Four Structural Criteria (`arXiv:2611.36043v1`)**:
There exists a finite solvable group `G` (realized at order `2^23 * 5 * 17 * 11 = 7,843,348,480`)
with property `D` that simultaneously fails all four structural criteria from Sections 4–6 of Das v1
(Proposition 4.1, Theorem 5.1 / Remark 5.2, Theorem 5.4, and Theorem 6.1). -/
@[open_question, search_keys "2611.36043" "solvable" "property D"]
def SolvablePropertyDEscapesDasCriteria : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G),
    Group.IsSolvable G ∧
    HasPropertyD G ∧
    ¬ (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic (P : Subgroup G)) ∧
    ¬ (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧
        (Nat.card N).Coprime (Nat.card (G ⧸ N))) ∧
    ¬ (∃ N : Subgroup G, IsMinimalNormal N ∧ ∀ M : Subgroup G, IsMinimalNormal M → M = N) ∧
    ¬ (∃ N : Subgroup G, IsMinimalNormal N ∧
        ∀ K : Subgroup G, K.Normal → K ⊓ N = ⊥ → ¬ (Nat.card N ∣ Nat.card K))

theorem solvablePropertyDEscapesDasCriteria_proved : SolvablePropertyDEscapesDasCriteria := by
  obtain ⟨G, hGrp, hFin, _, hsolv, hD, h1, h2, h3, h4⟩ :=
    exists_solvable_propertyD_escaping_all_das_criteria
  exact ⟨G, hGrp, hFin, hsolv, hD, h1, h2, h3, h4⟩

/-- **Partial case of Problem 7.3 (Infinite Family of Centerless Non-Semisimple Perfect Property-`D` Groups)**:
For every odd integer `n ≥ 5`, there exists a finite centerless perfect group `G` of order
`2^(n - 1) * (n! / 2)` (realized by `V_n ⋊ A_n`, starting at order `960` for `n = 5`) with
property `D` and a nontrivial abelian normal subgroup (Problem 7.3 in general remains open). -/
@[open_question, search_keys "2611.36043" "Problem 7.3" "perfect" "non-semisimple"]
def CenterlessNonSemisimplePerfectPropertyDFamily : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n →
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = 2 ^ (n - 1) * (n.factorial / 2) ∧
      HasPropertyD G ∧
      commutator G = ⊤ ∧
      Subgroup.center G = ⊥ ∧
      ∃ V : Subgroup G, V.Normal ∧ V ≠ ⊥ ∧ IsMulCommutative V

theorem centerlessNonSemisimplePerfectPropertyDFamily_proved :
    CenterlessNonSemisimplePerfectPropertyDFamily :=
  fun n hn hodd => exists_centerless_nonsemisimple_perfect_propertyD n hn hodd

/-- **Partial case of Problem 7.3 (Quotient-Centerless Direct Product Characterization)**:
Whenever every quotient of a finite group `G` has trivial center (`EveryQuotientCenterless G`),
for any finite group `H`, `G × H` has property `D` if and only if the normal-subgroup order
product map `(N₁, N₂) ↦ Nat.card N₁ * Nat.card N₂` is injective (with no coprimality or
simplicity hypothesis on `G` or `H`; Problem 7.3 in general remains open). -/
@[open_question, search_keys "2611.36043" "Problem 7.3" "direct product" "quotient-centerless"]
def QuotientCenterlessProdPropertyDCharacterization : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
    EveryQuotientCenterless G →
    (HasPropertyD (G × H) ↔
      ∀ (N₁ N₁' : Subgroup G) (N₂ N₂' : Subgroup H),
        N₁.Normal → N₁'.Normal → N₂.Normal → N₂'.Normal →
        Nat.card N₁ * Nat.card N₂ = Nat.card N₁' * Nat.card N₂' →
        N₁ = N₁' ∧ N₂ = N₂')

theorem quotientCenterlessProdPropertyDCharacterization_proved :
    QuotientCenterlessProdPropertyDCharacterization :=
  fun _ _ _ _ _ _ hG => hasPropertyD_prod_iff_of_everyQuotientCenterless hG

/-- **Partial case of Problem 7.3 (Two-Parameter Non-Monolithic Perfect Property-`D` Family)**:
For every pair of odd integers `5 ≤ n < m`, there exists a finite centerless perfect group `G`
of order `(2^(n - 1) * (n! / 2)) * (2^(m - 1) * (m! / 2))` (realized by
`(V_n ⋊ A_n) × (V_m ⋊ A_m)`, starting at order `960 * 161280 = 154,828,800` for `(5, 7)`) with
property `D` and two distinct minimal normal abelian subgroups (Problem 7.3 in general remains
open). -/
@[open_question, search_keys "2611.36043" "Problem 7.3" "perfect" "non-monolithic"]
def NonMonolithicPerfectPropertyDFamily : Prop :=
  ∀ n m : ℕ, 5 ≤ n → n < m → Odd n → Odd m →
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = (2 ^ (n - 1) * (n.factorial / 2)) * (2 ^ (m - 1) * (m.factorial / 2)) ∧
      HasPropertyD G ∧
      commutator G = ⊤ ∧
      Subgroup.center G = ⊥ ∧
      ∃ V₁ V₂ : Subgroup G,
        IsMinimalNormal V₁ ∧ IsMinimalNormal V₂ ∧ V₁ ≠ V₂ ∧
        IsMulCommutative V₁ ∧ IsMulCommutative V₂

theorem nonMonolithicPerfectPropertyDFamily_proved :
    NonMonolithicPerfectPropertyDFamily :=
  fun n m hn hnm hodd_n hodd_m =>
    exists_nonmonolithic_perfect_propertyD_family n m hn hnm hodd_n hodd_m

end TruthMines.PropertyD
