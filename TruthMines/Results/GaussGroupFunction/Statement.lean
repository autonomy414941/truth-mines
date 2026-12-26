module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Sylow
public import TruthMines.Results.GaussGroupFunction.Statement.Groups

/-!
# Statements for the Group-Theoretical Gauss Function

Defines the subgroup-automorphism sum `gaussSum G = ∑ H ≤ G, |Aut(H)|`, the group-theoretical
Gauss function `gaussFun G = gaussSum G / |G|`, the four candidate classification families
`IsBelowThreeGroup`, textbook `IsSupersolvable`, and the seven headline classification and
lower-bound claims studied in Alejandro Rey Sanchez,
*Accumulation points and small values of the group-theoretical Gauss function*
(`arXiv:2611.36760v1`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.GaussGroupFunction

open scoped BigOperators

/-- Total subgroup-automorphism sum `S(G) = ∑ H ≤ G, |Aut(H)|` of a finite group `G`. -/
noncomputable def gaussSum (G : Type*) [Group G] [Fintype G] : ℕ :=
  ∑ H : Subgroup G, Nat.card (MulAut H)

/-- The group-theoretical Gauss function `f(G) = S(G) / |G| ∈ ℚ`. -/
noncomputable def gaussFun (G : Type*) [Group G] [Fintype G] : ℚ :=
  (gaussSum G : ℚ) / (Fintype.card G : ℚ)

/-- The four candidate isomorphism families of Rey Sanchez's Problem 7.2 (`arXiv:2611.36760v1`)
characterizing `gaussFun G < 3`. -/
abbrev IsBelowThreeGroup (G : Type*) [Group G] : Prop :=
  IsCyclic G ∨
  (∃ k ≥ 1, ∃ m ≥ 1, Odd m ∧
    Nonempty (G ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)) ×
      Multiplicative (ZMod m))) ∨
  (∃ n ≥ 4, ∃ m ≥ 1, Odd m ∧
    Nonempty (G ≃* ModularPGroup 2 n × Multiplicative (ZMod m))) ∨
  (∃ k ≥ 1, ∃ m ≥ 1, Nat.Coprime m 6 ∧
    Nonempty (G ≃* CoprimeMetacyclic 3 (2 ^ k) (-1) × Multiplicative (ZMod m)))

/-- A group `G` is supersolvable if it possesses a finite normal series
`⊥ = s 0 ≤ s 1 ≤ ⋯ ≤ s r = ⊤` of normal subgroups of `G` with cyclic factors
`s (i + 1) / s i`. -/
def IsSupersolvable (G : Type*) [Group G] : Prop :=
  ∃ (r : ℕ) (s : ℕ → Subgroup G),
    s 0 = ⊥ ∧ s r = ⊤ ∧
    ∀ i ≤ r, ∃ (_ : (s i).Normal),
      i < r → s i ≤ s (i + 1) ∧
        IsCyclic (↥(s (i + 1)) ⧸ (s i).subgroupOf (s (i + 1)))

/-- Complete classification of finite `p`-groups with `gaussFun P < 3`: a finite `p`-group `P`
satisfies `gaussFun P < 3` iff `P` is cyclic, `Z_{2^k} × Z_2` (`k ≥ 1`), or `ModularPGroup 2 n`
(`n ≥ 4`), and no finite `p`-group achieves `gaussFun P = 3`. -/
def Claim.pGroupGaussFunLtThreeClassification.{u} : Prop :=
  ∀ (p : ℕ) (_ : p.Prime) (P : Type u) [Group P] [Fintype P],
    IsPGroup p P →
      (gaussFun P < 3 ↔
        IsCyclic P ∨
        (p = 2 ∧ ∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2))) ∨
        (p = 2 ∧ ∃ n ≥ 4, Nonempty (P ≃* ModularPGroup 2 n))) ∧
      gaussFun P ≠ 3

/-- Complete classification and value set below `3` for finite nilpotent groups: a finite
nilpotent group `G` satisfies `gaussFun G < 3` iff `G` is cyclic, `(Z_{2^k} × Z_2) × Z_m`
(`k ≥ 1`, `m` odd), or `ModularPGroup 2 n × Z_m` (`n ≥ 4`, `m` odd), and every such value lies
in `{1} ∪ {3 - 2 ^ (-k) | k ≥ 1}`. -/
def Claim.nilpotentGaussFunLtThreeClassification.{u} : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] [Group.IsNilpotent G],
    (gaussFun G < 3 ↔
      IsCyclic G ∨
      (∃ k ≥ 1, ∃ m ≥ 1, Odd m ∧
        Nonempty (G ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)) ×
          Multiplicative (ZMod m))) ∨
      (∃ n ≥ 4, ∃ m ≥ 1, Odd m ∧
        Nonempty (G ≃* ModularPGroup 2 n × Multiplicative (ZMod m)))) ∧
    (gaussFun G < 3 → gaussFun G = 1 ∨ ∃ k ≥ 1, gaussFun G = 3 - 1 / (2 : ℚ) ^ k)

/-- Complete classification of all-Sylow-cyclic (`Z`-) finite groups below `4`: no `Z`-group
has Gauss function value in `(2, 3) ∪ (3, 4)`, together with exact structural classifications
of `gaussFun G < 3` and `gaussFun G = 3`. -/
def Claim.allSylowCyclicGaussFunBelowFourClassification.{u} : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G],
    (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) →
      (gaussFun G = 1 ∨ gaussFun G = 2 ∨ gaussFun G = 3 ∨ (4 : ℚ) ≤ gaussFun G) ∧
      (gaussFun G < 3 ↔
        IsCyclic G ∨
          ∃ k ≥ 1, ∃ m ≥ 1, Nat.Coprime m 6 ∧
            Nonempty (G ≃* CoprimeMetacyclic 3 (2 ^ k) (-1) × Multiplicative (ZMod m))) ∧
      (gaussFun G = 3 ↔
        (∃ p q k m : ℕ, p.Prime ∧ q.Prime ∧ p = 2 * q + 1 ∧ 1 ≤ k ∧ 1 ≤ m ∧
          Nat.Coprime m (p * q) ∧
          ∃ r : (ZMod p)ˣ, orderOf r = q ∧
            Nonempty (G ≃* CoprimeMetacyclic p (q ^ k) r × Multiplicative (ZMod m))) ∨
        (∃ k m : ℕ, 2 ≤ k ∧ 1 ≤ m ∧ Nat.Coprime m 10 ∧
          Nonempty (G ≃* CoprimeMetacyclic 5 (2 ^ k) zmodFiveUnitTwo × Multiplicative (ZMod m))))

/-- Strict lower bound `3 < gaussFun G` for every finite coprime semidirect product `G = K ⋊ P`
with noncyclic `p`-group `P` acting nontrivially on `K`. -/
def Claim.coprimeSemidirectNontrivialActionGtThree.{u} : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (p : ℕ), p.Prime →
    ∀ (K P : Subgroup G) [K.Normal] [Fintype K] [Fintype P],
      IsPGroup p P → ¬ IsCyclic P → K ⊓ P = ⊥ → K ⊔ P = ⊤ →
      Nat.Coprime (Fintype.card K) (Fintype.card P) →
      (¬ ∀ k ∈ K, ∀ x ∈ P, x * k = k * x) →
      (3 : ℚ) < gaussFun G

/-- Resolution of the cyclic-maximal Sylow `2`-subgroup regime: automatic normal `2`-complement
for `Z_{2^k} × Z_2` (`k ≥ 2`) and `M_{2^n}` (`n ≥ 4`), `3 ≤ gaussFun G` whenever `G` has no
normal `2`-complement and its Sylow `2`-subgroup is cyclic-maximal noncyclic, and unconditional
`3 ≤ gaussFun G` for dihedral, generalized quaternion, and semidihedral Sylow `2`-subgroups. -/
def Claim.cyclicMaximalSylowTwoGaussFunGeThree.{u} : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (P : Sylow 2 G),
    (((∃ k : ℕ, 2 ≤ k ∧
          Nonempty (P ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)))) ∨
        (∃ n : ℕ, 4 ≤ n ∧ Nonempty (P ≃* ModularPGroup 2 n))) →
      ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' (P : Subgroup G) ∧ Odd (Nat.card K)) ∧
    ((¬ ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' (P : Subgroup G) ∧ Odd (Nat.card K)) →
      (Nonempty (P ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∨
        (∃ k : ℕ, 2 ≤ k ∧
          Nonempty (P ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)))) ∨
        (∃ n : ℕ, 4 ≤ n ∧ Nonempty (P ≃* ModularPGroup 2 n)) ∨
        (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* DihedralGroup (2 ^ (n - 1)))) ∨
        (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
        (∃ n : ℕ, 4 ≤ n ∧ Nonempty (P ≃* SemidihedralGroup n))) →
      (3 : ℚ) ≤ gaussFun G) ∧
    (((∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* DihedralGroup (2 ^ (n - 1)))) ∨
        (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
        (∃ n : ℕ, 4 ≤ n ∧ Nonempty (P ≃* SemidihedralGroup n))) →
      (3 : ℚ) ≤ gaussFun G)

/-- Every finite group containing an even-order non-abelian simple subgroup (in particular every
even-order finite non-abelian simple group) satisfies `3 ≤ gaussFun G`. -/
def Claim.evenNonabelianSimpleGaussFunGeThree.{u} : Prop :=
  (∀ (G : Type u) [Group G] [Fintype G] (T : Subgroup G) [Fintype T] [IsSimpleGroup T],
    ¬ IsMulCommutative T → Even (Fintype.card T) → (3 : ℚ) ≤ gaussFun G) ∧
  (∀ (G : Type u) [Group G] [Fintype G] [IsSimpleGroup G],
    ¬ IsMulCommutative G → Even (Fintype.card G) → (3 : ℚ) ≤ gaussFun G)

/-- Complete Problem 7.2 and Conjecture 7.1 (`< 3`) classification for finite supersolvable
groups with abelian odd Sylow subgroups (and in particular all finite supersolvable groups whose
odd part of `|G|` is cube-free), together with converse verification that all four Problem 7.2
families are supersolvable with abelian odd Sylow subgroups. -/
def Claim.supersolvableAbelianOddSylowGaussFunLtThreeClassification.{u} : Prop :=
  (∀ (G : Type u) [Group G] [Fintype G], IsSupersolvable G →
    (∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsMulCommutative Q) →
      (gaussFun G < 3 ↔ IsBelowThreeGroup G) ∧
      (gaussFun G < 3 →
        gaussFun G = 1 ∨ gaussFun G = 2 ∨ ∃ k ≥ 1, gaussFun G = 3 - 1 / (2 : ℚ) ^ k)) ∧
  (∀ (G : Type u) [Group G] [Fintype G], IsSupersolvable G →
    (∀ p : ℕ, p.Prime → Odd p → ¬ p ^ 3 ∣ Fintype.card G) →
      (gaussFun G < 3 ↔ IsBelowThreeGroup G)) ∧
  (∀ (G : Type u) [Group G] [Fintype G],
    (IsSupersolvable G ∧
      (∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsMulCommutative Q) ∧
      gaussFun G < 3) ↔ IsBelowThreeGroup G)

end TruthMines.Results.GaussGroupFunction

end
