module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow

/-!
# Statements for Property D in Finite Groups

Defines `HasPropertyD`, `PazderskiCondition`, `coordSubgroup`, `altTriple`, `IsMinimalNormal`,
and `EveryQuotientCenterless`, and registers the ten settled claims arising from Angsuman Das,
*Finite groups with no two normal subgroups of the same order*, `arXiv:2611.36043v1`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PropertyD

/-- A finite group `G` has property `D` if distinct normal subgroups have distinct cardinalities. -/
def HasPropertyD (G : Type*) [Group G] : Prop :=
  ∀ N₁ N₂ : Subgroup G, N₁.Normal → N₂.Normal → Nat.card N₁ = Nat.card N₂ → N₁ = N₂

/-- Pazderski's arithmetic condition for the existence of a non-nilpotent finite group of order `n`:
there exist distinct primes `p, q ∣ n` and `1 ≤ k ≤ v_p(n)` with `q ∣ p^k - 1`. -/
def PazderskiCondition (n : ℕ) : Prop :=
  ∃ p q k : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n ∧
    1 ≤ k ∧ k ≤ n.factorization p ∧ q ∣ p ^ k - 1

/-- Coordinate subproduct `{x : ∀ i, S i | ∀ i ∉ I, x i = 1}` supported on `I : Finset ι`. -/
def coordSubgroup {ι : Type*} {S : ι → Type*} [∀ i, Group (S i)] (I : Finset ι) :
    Subgroup (∀ i, S i) where
  carrier := {x | ∀ i, i ∉ I → x i = 1}
  one_mem' _ _ := rfl
  mul_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  inv_mem' {x} hx i hi := by simp [hx i hi]

/-- The three alternating groups `A_m, A_{N-1}, A_N` where `N = m! / 2`. -/
def altTriple (m : ℕ) : Fin 3 → Type
  | 0 => alternatingGroup (Fin m)
  | 1 => alternatingGroup (Fin (m.factorial / 2 - 1))
  | 2 => alternatingGroup (Fin (m.factorial / 2))

instance altTripleGroup (m : ℕ) : ∀ i : Fin 3, Group (altTriple m i)
  | 0 => inferInstanceAs (Group (alternatingGroup (Fin m)))
  | 1 => inferInstanceAs (Group (alternatingGroup (Fin (m.factorial / 2 - 1))))
  | 2 => inferInstanceAs (Group (alternatingGroup (Fin (m.factorial / 2))))

instance altTripleFinite (m : ℕ) : ∀ i : Fin 3, Finite (altTriple m i)
  | 0 => inferInstanceAs (Finite (alternatingGroup (Fin m)))
  | 1 => inferInstanceAs (Finite (alternatingGroup (Fin (m.factorial / 2 - 1))))
  | 2 => inferInstanceAs (Finite (alternatingGroup (Fin (m.factorial / 2))))

/-- A subgroup `N : Subgroup G` is a minimal normal subgroup of `G` if it is normal, nontrivial,
and contains no strictly smaller nontrivial normal subgroup of `G`. -/
def IsMinimalNormal {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ K : Subgroup G, K.Normal → K < N → K = ⊥

/-- A group `G` is *quotient-centerless* if every quotient `G ⧸ N` has trivial center. -/
def EveryQuotientCenterless (G : Type*) [Group G] : Prop :=
  ∀ (N : Subgroup G), N.Normal → ∀ g : G, (∀ x : G, g * x * g⁻¹ * x⁻¹ ∈ N) → g ∈ N

/-- **Das Problem 7.1 (`arXiv:2611.36043v1`, Section 7)**:
For every positive integer `n`, there exists a finite non-cyclic group of order `n` with property
`D` if and only if there exists a finite non-nilpotent group of order `n`. -/
def Claim.dasProblem7_1 : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    ((∃ (G : Type) (_ : Group G) (_ : Finite G),
        Nat.card G = n ∧ HasPropertyD G ∧ ¬ IsCyclic G) ↔
     (∃ (G : Type) (_ : Group G) (_ : Finite G),
        Nat.card G = n ∧ ¬ Group.IsNilpotent G))

/-- **Arithmetic Characterization of Non-Cyclic Property-`D` Orders (`arXiv:2611.36043v1`, Problem 7.1)**. -/
def Claim.propertyDOrderCharacterization : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    ((∃ (G : Type) (_ : Group G) (_ : Finite G),
        Nat.card G = n ∧ HasPropertyD G ∧ ¬ IsCyclic G) ↔
     PazderskiCondition n)

/-- **Partial case of Problem 7.3 (Direct Products of Non-Abelian Simple Groups)**. -/
def Claim.simpleProductPropertyDCharacterization.{u, v} : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι]
    (S : ι → Type v) [∀ i, Group (S i)] [∀ i, Finite (S i)],
    (∀ i, IsSimpleGroup (S i)) →
    (∀ i, ¬ IsMulCommutative (S i)) →
    (HasPropertyD (∀ i, S i) ↔
      Function.Injective (fun I : Finset ι => ∏ i ∈ I, Nat.card (S i)))

/-- **Partial case of Problem 7.3 (Pairwise Distinct Factor Orders Do Not Suffice)**. -/
def Claim.alternatingTripleNotPropertyD : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    (∀ i : Fin 3, IsSimpleGroup (altTriple m i) ∧ ¬ IsMulCommutative (altTriple m i)) ∧
    Function.Injective (fun i : Fin 3 => Nat.card (altTriple m i)) ∧
    ¬ HasPropertyD (∀ i : Fin 3, altTriple m i)

/-- **Partial case of Problem 7.3 (Quasisimple Perfect Groups)**. -/
def Claim.quasisimplePropertyDCharacterization.{u} : Prop :=
  ∀ (G : Type u) [Group G] [Finite G],
    commutator G = ⊤ → IsSimpleGroup (G ⧸ Subgroup.center G) →
    (HasPropertyD G ↔ IsCyclic (Subgroup.center G))

/-- **Partial case of Problem 7.3 (Central Extensions of Direct Products of Non-Abelian Simple Groups)**. -/
def Claim.centralExtSimpleProductPropertyDCharacterization.{u, v, w} : Prop :=
  ∀ (G : Type u) [Group G] [Finite G]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (S : ι → Type w) [∀ i, Group (S i)] [∀ i, Finite (S i)],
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

/-- **Solvable Property-`D` Group Not Covered by Das's Four Structural Criteria (`arXiv:2611.36043v1`)**. -/
def Claim.solvablePropertyDEscapesDasCriteria : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G),
    Group.IsSolvable G ∧
    HasPropertyD G ∧
    ¬ (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic (P : Subgroup G)) ∧
    ¬ (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧
        (Nat.card N).Coprime (Nat.card (G ⧸ N))) ∧
    ¬ (∃ N : Subgroup G, IsMinimalNormal N ∧ ∀ M : Subgroup G, IsMinimalNormal M → M = N) ∧
    ¬ (∃ N : Subgroup G, IsMinimalNormal N ∧
        ∀ K : Subgroup G, K.Normal → K ⊓ N = ⊥ → ¬ (Nat.card N ∣ Nat.card K))

/-- **Partial case of Problem 7.3 (Infinite Family of Centerless Non-Semisimple Perfect Property-`D` Groups)**. -/
def Claim.centerlessNonSemisimplePerfectPropertyDFamily : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n →
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = 2 ^ (n - 1) * (n.factorial / 2) ∧
      HasPropertyD G ∧
      commutator G = ⊤ ∧
      Subgroup.center G = ⊥ ∧
      ∃ V : Subgroup G, V.Normal ∧ V ≠ ⊥ ∧ IsMulCommutative V

/-- **Partial case of Problem 7.3 (Quotient-Centerless Direct Product Characterization)**. -/
def Claim.quotientCenterlessProdPropertyDCharacterization.{u, v} : Prop :=
  ∀ (G : Type u) (H : Type v) [Group G] [Group H] [Finite G] [Finite H],
    EveryQuotientCenterless G →
    (HasPropertyD (G × H) ↔
      ∀ (N₁ N₁' : Subgroup G) (N₂ N₂' : Subgroup H),
        N₁.Normal → N₁'.Normal → N₂.Normal → N₂'.Normal →
        Nat.card N₁ * Nat.card N₂ = Nat.card N₁' * Nat.card N₂' →
        N₁ = N₁' ∧ N₂ = N₂')

/-- **Partial case of Problem 7.3 (Two-Parameter Non-Monolithic Perfect Property-`D` Family)**. -/
def Claim.nonMonolithicPerfectPropertyDFamily : Prop :=
  ∀ n m : ℕ, 5 ≤ n → n < m → Odd n → Odd m →
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = (2 ^ (n - 1) * (n.factorial / 2)) * (2 ^ (m - 1) * (m.factorial / 2)) ∧
      HasPropertyD G ∧
      commutator G = ⊤ ∧
      Subgroup.center G = ⊥ ∧
      ∃ V₁ V₂ : Subgroup G,
        IsMinimalNormal V₁ ∧ IsMinimalNormal V₂ ∧ V₁ ≠ V₂ ∧
        IsMulCommutative V₁ ∧ IsMulCommutative V₂

end TruthMines.Results.PropertyD
