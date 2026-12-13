import TruthMines.Frontier
import TruthMines.GaussGroupFunction.MainTheorems

/-!
# Named Questions and Frontier for the Group-Theoretical Gauss Function

This module registers the settled classification and lower-bound theorems together with the
remaining open frontier questions surrounding the group-theoretical Gauss function
`f(G) = (1 / |G|) ∑_{H ≤ G} |Aut(H)|` studied in Alejandro Rey Sanchez,
*Accumulation points and small values of the group-theoretical Gauss function*
(`arXiv:2611.36760v1`).

## Settled
* `PGroupGaussFunLtThreeClassification` (**proved**): complete classification of finite
  `p`-groups with `gaussFun P < 3` and proof that no finite `p`-group attains `3`.
* `NilpotentGaussFunLtThreeClassification` (**proved**): complete classification and exact
  value set below `3` for all finite nilpotent groups.
* `AllSylowCyclicGaussFunBelowFourClassification` (**proved**): complete classification of
  all-Sylow-cyclic (`Z`-) groups below `4`, including the absence of values in `(2, 3) ∪ (3, 4)`.
* `CoprimeSemidirectNontrivialActionGtThree` (**proved**): every coprime semidirect product
  `G = K ⋊ P` with noncyclic `p`-group `P` acting nontrivially on `K` satisfies `3 < gaussFun G`.
* `CyclicMaximalSylowTwoGaussFunGeThree` (**proved**): automatic normal `2`-complement for
  `Z_{2^k} × Z_2` (`k ≥ 2`) and `M_{2^n}` (`n ≥ 4`), `3 ≤ gaussFun G` without a normal
  `2`-complement across all six cyclic-maximal Sylow `2`-subgroup families, and unconditional
  `3 ≤ gaussFun G` for dihedral, generalized quaternion, and semidihedral Sylow `2`-subgroups.
* `EvenNonabelianSimpleGaussFunGeThree` (**proved**): every finite group containing an
  even-order non-abelian simple subgroup (in particular every even-order finite non-abelian
  simple group) satisfies `3 ≤ gaussFun G`.
* `SupersolvableAbelianOddSylowGaussFunLtThreeClassification` (**proved**): complete `↔`
  Problem 7.2 classification (`gaussFun G < 3 ↔ IsBelowThreeGroup G`) and value-set inclusion
  into `{1, 2} ∪ {3 - 2 ^ (-k) | k ≥ 1}` below `3` for all finite supersolvable groups with
  abelian odd Sylow subgroups (and in particular all finite supersolvable groups whose odd part
  of `|G|` is cube-free), together with converse verification that all four Problem 7.2 families
  are supersolvable with abelian odd Sylow subgroups.

## Open next questions
* `AllFiniteGroupsGaussFunLtThreeClassification`: complete classification of all finite groups
  with `gaussFun G < 3` (`arXiv:2611.36760v1`, Problem 7.2).
* `GaussFunImBelowSevenHalvesConjecture`: image of `gaussFun` in `[1, 7 / 2)` equals
  `{1, 2, 3} ∪ {3 - 2 ^ (-k) | k ≥ 1}` (`arXiv:2611.36760v1`, Conjecture 7.1).
-/

set_option autoImplicit false

namespace TruthMines.GaussGroupFunction

open _root_.GaussGroupFunction

/-! ## Settled questions -/

/-- Complete classification of finite `p`-groups with `gaussFun P < 3`: a finite `p`-group `P`
satisfies `gaussFun P < 3` iff `P` is cyclic, `Z_{2^k} × Z_2` (`k ≥ 1`), or `ModularPGroup 2 n`
(`n ≥ 4`), and no finite `p`-group achieves `gaussFun P = 3`. -/
@[open_question, search_keys "2611.36760" "group-theoretical Gauss function"
  "gauss-group-function-lean"]
def PGroupGaussFunLtThreeClassification : Prop :=
  ∀ (p : ℕ) (_ : p.Prime) (P : Type) [Group P] [Fintype P],
    IsPGroup p P →
      (gaussFun P < 3 ↔
        IsCyclic P ∨
        (p = 2 ∧ ∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2))) ∨
        (p = 2 ∧ ∃ n ≥ 4, Nonempty (P ≃* ModularPGroup 2 n))) ∧
      gaussFun P ≠ 3

/-- Proof of `PGroupGaussFunLtThreeClassification`. -/
theorem pGroupGaussFunLtThreeClassification_proved : PGroupGaussFunLtThreeClassification :=
  fun _ hp _ _ _ hP =>
    ⟨pgroup_gaussFun_lt_three_classification hp hP, pgroup_gaussFun_not_three hp hP⟩

/-- Complete classification and value set below `3` for finite nilpotent groups: a finite
nilpotent group `G` satisfies `gaussFun G < 3` iff `G` is cyclic, `(Z_{2^k} × Z_2) × Z_m`
(`k ≥ 1`, `m` odd), or `ModularPGroup 2 n × Z_m` (`n ≥ 4`, `m` odd), and every such value lies
in `{1} ∪ {3 - 2 ^ (-k) | k ≥ 1}`. -/
@[open_question, search_keys "2611.36760" "group-theoretical Gauss function"
  "gauss-group-function-lean"]
def NilpotentGaussFunLtThreeClassification : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsNilpotent G],
    (gaussFun G < 3 ↔
      IsCyclic G ∨
      (∃ k ≥ 1, ∃ m ≥ 1, Odd m ∧
        Nonempty (G ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)) ×
          Multiplicative (ZMod m))) ∨
      (∃ n ≥ 4, ∃ m ≥ 1, Odd m ∧
        Nonempty (G ≃* ModularPGroup 2 n × Multiplicative (ZMod m)))) ∧
    (gaussFun G < 3 → gaussFun G = 1 ∨ ∃ k ≥ 1, gaussFun G = 3 - 1 / (2 : ℚ) ^ k)

/-- Proof of `NilpotentGaussFunLtThreeClassification`. -/
theorem nilpotentGaussFunLtThreeClassification_proved : NilpotentGaussFunLtThreeClassification :=
  fun _ _ _ _ =>
    ⟨nilpotent_gaussFun_lt_three_classification, nilpotent_gaussFun_values_below_three⟩

/-- Complete classification of all-Sylow-cyclic (`Z`-) finite groups below `4`: no `Z`-group
has Gauss function value in `(2, 3) ∪ (3, 4)`, together with exact structural classifications
of `gaussFun G < 3` and `gaussFun G = 3`. -/
@[open_question, search_keys "2611.36760" "group-theoretical Gauss function"
  "gauss-group-function-lean"]
def AllSylowCyclicGaussFunBelowFourClassification : Prop :=
  ∀ (G : Type) [Group G] [Fintype G],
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

/-- Proof of `AllSylowCyclicGaussFunBelowFourClassification`. -/
theorem allSylowCyclicGaussFunBelowFourClassification_proved :
    AllSylowCyclicGaussFunBelowFourClassification :=
  fun _ _ _ hG =>
    ⟨allSylowCyclic_gaussFun_no_gap_lt_four hG,
     allSylowCyclic_gaussFun_lt_three_classification hG,
     allSylowCyclic_gaussFun_eq_three_classification hG⟩

/-- Strict lower bound `3 < gaussFun G` for every finite coprime semidirect product `G = K ⋊ P`
with noncyclic `p`-group `P` acting nontrivially on `K`. -/
@[open_question, search_keys "2611.36760" "group-theoretical Gauss function"
  "gauss-group-function-lean"]
def CoprimeSemidirectNontrivialActionGtThree : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p : ℕ), p.Prime →
    ∀ (K P : Subgroup G) [K.Normal] [Fintype K] [Fintype P],
      IsPGroup p P → ¬ IsCyclic P → K ⊓ P = ⊥ → K ⊔ P = ⊤ →
      Nat.Coprime (Fintype.card K) (Fintype.card P) →
      (¬ ∀ k ∈ K, ∀ x ∈ P, x * k = k * x) →
      (3 : ℚ) < gaussFun G

/-- Proof of `CoprimeSemidirectNontrivialActionGtThree`. -/
theorem coprimeSemidirectNontrivialActionGtThree_proved :
    CoprimeSemidirectNontrivialActionGtThree :=
  fun _ _ _ _ hp K P _ _ _ hP hPnc hinf hsup hcop hact =>
    coprime_semidirect_nontrivial_action_gt_three hp K P hP hPnc hinf hsup hcop hact

/-- Resolution of the cyclic-maximal Sylow `2`-subgroup regime: automatic normal `2`-complement
for `Z_{2^k} × Z_2` (`k ≥ 2`) and `M_{2^n}` (`n ≥ 4`), `3 ≤ gaussFun G` whenever `G` has no
normal `2`-complement and its Sylow `2`-subgroup is cyclic-maximal noncyclic, and unconditional
`3 ≤ gaussFun G` for dihedral, generalized quaternion, and semidihedral Sylow `2`-subgroups. -/
@[open_question, search_keys "2611.36760" "group-theoretical Gauss function"
  "gauss-group-function-lean"]
def CyclicMaximalSylowTwoGaussFunGeThree : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (P : Sylow 2 G),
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

/-- Proof of `CyclicMaximalSylowTwoGaussFunGeThree`. -/
theorem cyclicMaximalSylowTwoGaussFunGeThree_proved : CyclicMaximalSylowTwoGaussFunGeThree :=
  fun _ _ _ P =>
    ⟨automatic_normal_two_complement_twoPowMulTwo_or_modular P,
     no_normal_two_complement_cyclicMaximal_sylowTwo_ge_three P,
     dihedral_quaternion_semidihedral_sylowTwo_ge_three P⟩

/-- Every finite group containing an even-order non-abelian simple subgroup (in particular every
even-order finite non-abelian simple group) satisfies `3 ≤ gaussFun G`. -/
@[open_question, search_keys "2611.36760" "group-theoretical Gauss function"
  "gauss-group-function-lean"]
def EvenNonabelianSimpleGaussFunGeThree : Prop :=
  (∀ (G : Type) [Group G] [Fintype G] (T : Subgroup G) [Fintype T] [IsSimpleGroup T],
    ¬ IsMulCommutative T → Even (Fintype.card T) → (3 : ℚ) ≤ gaussFun G) ∧
  (∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    ¬ IsMulCommutative G → Even (Fintype.card G) → (3 : ℚ) ≤ gaussFun G)

/-- Proof of `EvenNonabelianSimpleGaussFunGeThree`. -/
theorem evenNonabelianSimpleGaussFunGeThree_proved : EvenNonabelianSimpleGaussFunGeThree :=
  ⟨fun _ _ _ T _ _ hnonab heven => even_simple_subgroup_ge_three T hnonab heven,
   fun _ _ _ _ hnonab heven => even_nonabelian_simple_ge_three hnonab heven⟩

/-- Complete Problem 7.2 and Conjecture 7.1 (`< 3`) classification for finite supersolvable
groups with abelian odd Sylow subgroups (and in particular all finite supersolvable groups whose
odd part of `|G|` is cube-free), together with converse verification that all four Problem 7.2
families are supersolvable with abelian odd Sylow subgroups (so combining the value-inclusion
conjunct with `Z_1`, `witness_gaussFun_eq_two`, and `witness_abelian_gaussFun_eq_three_sub_inv_two_pow`
gives exact image `{1, 2} ∪ {3 - 2 ^ (-k) | k ≥ 1}` below `3` on this class). -/
@[open_question, search_keys "2611.36760" "group-theoretical Gauss function"
  "gauss-group-function-lean"]
def SupersolvableAbelianOddSylowGaussFunLtThreeClassification : Prop :=
  (∀ (G : Type) [Group G] [Fintype G], IsSupersolvable G →
    (∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsMulCommutative Q) →
      (gaussFun G < 3 ↔ IsBelowThreeGroup G) ∧
      (gaussFun G < 3 →
        gaussFun G = 1 ∨ gaussFun G = 2 ∨ ∃ k ≥ 1, gaussFun G = 3 - 1 / (2 : ℚ) ^ k)) ∧
  (∀ (G : Type) [Group G] [Fintype G], IsSupersolvable G →
    (∀ p : ℕ, p.Prime → Odd p → ¬ p ^ 3 ∣ Fintype.card G) →
      (gaussFun G < 3 ↔ IsBelowThreeGroup G)) ∧
  (∀ (G : Type) [Group G] [Fintype G],
    (IsSupersolvable G ∧
      (∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ Q : Sylow p G, IsMulCommutative Q) ∧
      gaussFun G < 3) ↔ IsBelowThreeGroup G)

/-- Proof of `SupersolvableAbelianOddSylowGaussFunLtThreeClassification`. -/
theorem supersolvableAbelianOddSylowGaussFunLtThreeClassification_proved :
    SupersolvableAbelianOddSylowGaussFunLtThreeClassification :=
  ⟨fun _ _ _ hG hAb =>
     ⟨supersolvable_abelianOddSylow_gaussFun_lt_three_classification hG hAb,
      supersolvable_abelianOddSylow_gaussFun_values_below_three hG hAb⟩,
   fun _ _ _ hG hCF => supersolvable_cubeFreeOdd_gaussFun_lt_three_classification hG hCF,
   fun _ _ _ => supersolvable_and_abelianOddSylow_and_gaussFun_lt_three_characterization⟩

/-! ## Open next questions -/

/-- Full classification of finite groups with `gaussFun G < 3` (`arXiv:2611.36760v1`, Problem 7.2):
a finite group `G` satisfies `gaussFun G < 3` iff `G` is cyclic, `(Z_{2^k} × Z_2) × Z_m`
(`k ≥ 1`, `m` odd), `ModularPGroup 2 n × Z_m` (`n ≥ 4`, `m` odd), or
`CoprimeMetacyclic 3 (2 ^ k) (-1) × Z_m` (`k ≥ 1`, `Nat.Coprime m 6`). -/
@[open_question, search_keys "2611.36760" "group-theoretical Gauss function"
  "gauss-group-function-lean"]
def AllFiniteGroupsGaussFunLtThreeClassification : Prop :=
  ∀ (G : Type) [Group G] [Fintype G],
    gaussFun G < 3 ↔
      IsCyclic G ∨
      (∃ k ≥ 1, ∃ m ≥ 1, Odd m ∧
        Nonempty (G ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)) ×
          Multiplicative (ZMod m))) ∨
      (∃ n ≥ 4, ∃ m ≥ 1, Odd m ∧
        Nonempty (G ≃* ModularPGroup 2 n × Multiplicative (ZMod m))) ∨
      (∃ k ≥ 1, ∃ m ≥ 1, Nat.Coprime m 6 ∧
        Nonempty (G ≃* CoprimeMetacyclic 3 (2 ^ k) (-1) × Multiplicative (ZMod m)))

/-- Image of the group-theoretical Gauss function below `7 / 2` (`arXiv:2611.36760v1`,
Conjecture 7.1 `conj:below-72`): every finite group `G` with `gaussFun G < 7 / 2` has
`gaussFun G ∈ {1, 2, 3} ∪ {3 - 2 ^ (-k) | k ≥ 1}`. -/
@[open_question, search_keys "2611.36760" "group-theoretical Gauss function"
  "gauss-group-function-lean"]
def GaussFunImBelowSevenHalvesConjecture : Prop :=
  ∀ (G : Type) [Group G] [Fintype G],
    gaussFun G < 7 / 2 →
      gaussFun G = 1 ∨ gaussFun G = 2 ∨ gaussFun G = 3 ∨
        ∃ k ≥ 1, gaussFun G = 3 - 1 / (2 : ℚ) ^ k

end TruthMines.GaussGroupFunction
