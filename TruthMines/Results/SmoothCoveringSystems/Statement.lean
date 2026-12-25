module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Defs

/-!
# Statements for `{2, 3, 5}`-Smooth and Coprime-Bonferroni Covering Systems

Self-contained definitions and headline claims for
`TruthMines.Results.SmoothCoveringSystems`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.SmoothCoveringSystems

/-- A single congruence `x ≡ residue (mod modulus)` on `ℤ`. -/
structure Congruence where
  residue : ℤ
  modulus : ℕ
  deriving DecidableEq, Repr

/-- An integer `x` satisfies congruence `c` when `(c.modulus : ℤ) ∣ (x - c.residue)`. -/
def Congruence.Covers (c : Congruence) (x : ℤ) : Prop :=
  (c.modulus : ℤ) ∣ (x - c.residue)

instance (c : Congruence) (x : ℤ) : Decidable (c.Covers x) :=
  inferInstanceAs (Decidable ((c.modulus : ℤ) ∣ (x - c.residue)))

/-- A finite congruence system `S` covers `x : ℤ` if at least one `c ∈ S` covers `x`. -/
def SystemCovers (S : Finset Congruence) (x : ℤ) : Prop :=
  ∃ c ∈ S, c.Covers x

instance (S : Finset Congruence) (x : ℤ) : Decidable (SystemCovers S x) :=
  inferInstanceAs (Decidable (∃ c ∈ S, c.Covers x))

/-- `S` is a covering system of `ℤ` if every integer is covered by at least one congruence in `S`. -/
def CoversAllInt (S : Finset Congruence) : Prop :=
  ∀ x : ℤ, SystemCovers S x

/-- Every modulus in `S` is an integer `≥ 2`. -/
def ValidModuli (S : Finset Congruence) : Prop :=
  ∀ c ∈ S, 2 ≤ c.modulus

/-- `S` has distinct moduli if no two distinct congruences in `S` share the same modulus. -/
def IsDistinctModuli (S : Finset Congruence) : Prop :=
  ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁.modulus = c₂.modulus → c₁ = c₂

/-- Every modulus in `S` is at least `m₀`. -/
def MinModulusGe (S : Finset Congruence) (m₀ : ℕ) : Prop :=
  ∀ c ∈ S, m₀ ≤ c.modulus

instance (S : Finset Congruence) : Decidable (ValidModuli S) :=
  inferInstanceAs (Decidable (∀ c ∈ S, 2 ≤ c.modulus))

instance (S : Finset Congruence) : Decidable (IsDistinctModuli S) :=
  inferInstanceAs (Decidable (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁.modulus = c₂.modulus → c₁ = c₂))

instance (S : Finset Congruence) (m₀ : ℕ) : Decidable (MinModulusGe S m₀) :=
  inferInstanceAs (Decidable (∀ c ∈ S, m₀ ≤ c.modulus))

/-- Every modulus in `S` divides `L`. -/
def ModuliDivide (S : Finset Congruence) (L : ℕ) : Prop :=
  ∀ c ∈ S, c.modulus ∣ L

instance (S : Finset Congruence) (L : ℕ) : Decidable (ModuliDivide S L) :=
  inferInstanceAs (Decidable (∀ c ∈ S, c.modulus ∣ L))

/-- The least common multiple of all moduli in `S` (equals `1` when `S = ∅`). -/
def systemLcm (S : Finset Congruence) : ℕ :=
  S.lcm Congruence.modulus

/-- Residue classes in `{0, ..., L - 1}` covered by `S`. -/
def coveredSet (L : ℕ) (S : Finset Congruence) : Finset ℕ :=
  (Finset.range L).filter (fun x : ℕ => SystemCovers S (x : ℤ))

/-- Residue classes in `{0, ..., L - 1}` left uncovered by `S`. -/
def uncoveredSet (L : ℕ) (S : Finset Congruence) : Finset ℕ :=
  (Finset.range L).filter (fun x : ℕ => ¬ SystemCovers S (x : ℤ))

/-- Number of integers in `{0, ..., L - 1}` covered by `S`. -/
def coveredCount (L : ℕ) (S : Finset Congruence) : ℕ :=
  (coveredSet L S).card

/-- Number of integers in `{0, ..., L - 1}` left uncovered by `S`. -/
def uncoveredCount (L : ℕ) (S : Finset Congruence) : ℕ :=
  (uncoveredSet L S).card

/-- Asymptotic covered density of `S` on `ℤ`, evaluated over one fundamental LCM period. -/
def coveredDensity (S : Finset Congruence) : ℚ :=
  (coveredCount (systemLcm S) S : ℚ) / (systemLcm S : ℚ)

/-- The sum of reciprocals of all moduli in `S`. -/
def reciprocalSum (S : Finset Congruence) : ℚ :=
  ∑ c ∈ S, (1 : ℚ) / (c.modulus : ℚ)

/-- A subset `T` of congruences has pairwise coprime moduli. -/
def IsPairwiseCoprimeModuli (T : Finset Congruence) : Prop :=
  ∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → Nat.Coprime c₁.modulus c₂.modulus

instance (T : Finset Congruence) : Decidable (IsPairwiseCoprimeModuli T) :=
  inferInstanceAs (Decidable (∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → Nat.Coprime c₁.modulus c₂.modulus))

/-- Sum of `∏_{c ∈ T} (1 / c.modulus)` over all `k`-cliques `T ⊆ S` of pairwise coprime moduli. -/
def coprimeCliqueSum (k : ℕ) (S : Finset Congruence) : ℚ :=
  ∑ T ∈ (S.powersetCard k).filter IsPairwiseCoprimeModuli,
    ∏ c ∈ T, ((1 : ℚ) / (c.modulus : ℚ))

/-- Sum of `1 / (m_i * m_j)` over unordered coprime pairs `{c_i, c_j} ⊆ S`. -/
def coprimePairSum (S : Finset Congruence) : ℚ :=
  coprimeCliqueSum 2 S

/-- Sum of `1 / (m_i * m_j * m_k)` over unordered pairwise-coprime triples `{c_i, c_j, c_k} ⊆ S`. -/
def coprimeTripleSum (S : Finset Congruence) : ℚ :=
  coprimeCliqueSum 3 S

/-- The three-term coprime inclusion-exclusion upper-bound candidate `B(S)`. -/
def coprimeBonferroniBound (S : Finset Congruence) : ℚ :=
  reciprocalSum S - coprimePairSum S + coprimeTripleSum S

/-- A congruence system `C` is an internally non-coprime cluster. -/
def IsNonCoprimeCluster (C : Finset Congruence) : Prop :=
  ValidModuli C ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ¬ Nat.Coprime a.modulus b.modulus

/-- Union of a list of congruence clusters. -/
def clusterUnion : List (Finset Congruence) → Finset Congruence
  | [] => ∅
  | C :: Cs => C ∪ clusterUnion Cs

/-- Two congruence sets are disjoint and cross-coprime in modulus. -/
def DisjointCrossCoprime (A B : Finset Congruence) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, Nat.Coprime a.modulus b.modulus

/-- A list of clusters is pairwise disjoint and cross-coprime. -/
def PairwiseCrossCoprime (Cs : List (Finset Congruence)) : Prop :=
  Cs.Pairwise DisjointCrossCoprime

/-- Existence of an induced `4`-cycle in the coprime graph of `S`. -/
def HasInducedCoprimeFourCycle (S : Finset Congruence) : Prop :=
  ∃ a₁ ∈ S, ∃ a₂ ∈ S, ∃ b₁ ∈ S, ∃ b₂ ∈ S,
    a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₂ ≠ b₁ ∧ a₂ ≠ b₂ ∧
      ¬ Nat.Coprime a₁.modulus a₂.modulus ∧
      ¬ Nat.Coprime b₁.modulus b₂.modulus ∧
      Nat.Coprime a₁.modulus b₁.modulus ∧
      Nat.Coprime a₁.modulus b₂.modulus ∧
      Nat.Coprime a₂.modulus b₁.modulus ∧
      Nat.Coprime a₂.modulus b₂.modulus

/-- A finite distinct congruence system with minimum modulus `≥ 6` dividing `45 * 2^a`. -/
def IsSmooth235Min6System (a : ℕ) (S : Finset Congruence) : Prop :=
  IsDistinctModuli S ∧ MinModulusGe S 6 ∧ ModuliDivide S (45 * 2 ^ a)

/-- **All-`a` Constant-`52` Upper Bound and Sharp `a ∈ {0, 1}` Optima**. -/
def SmoothMin6Constant52Stabilization : Prop :=
  (∀ S : Finset Congruence, IsSmooth235Min6System 0 S → 36 ≤ uncoveredCount 45 S) ∧
    (∀ S : Finset Congruence, IsSmooth235Min6System 1 S → 40 ≤ uncoveredCount 90 S) ∧
    (∀ a : ℕ, 3 ≤ a → ∃ S : Finset Congruence,
      IsSmooth235Min6System a S ∧ systemLcm S = 45 * 2 ^ a ∧
        uncoveredCount (45 * 2 ^ a) S = 52)

def Claim.smoothMin6Constant52Stabilization_proved : Prop :=
  SmoothMin6Constant52Stabilization

/-- **Non-Chordal Pointwise Single-Heavy-Cluster Coprime Bonferroni Bound**. -/
def NonChordalSingleHeavyClusterBonferroniBound : Prop :=
  (∀ (C₀ C₁ : Finset Congruence) (rest : List (Finset Congruence)),
    IsNonCoprimeCluster C₀ → 2 ≤ C₀.card →
      (∀ C ∈ (C₁ :: rest), IsNonCoprimeCluster C) → 2 ≤ C₁.card →
      PairwiseCrossCoprime (C₀ :: C₁ :: rest) →
      (∀ C ∈ (C₁ :: rest), reciprocalSum C ≤ 1) →
      HasInducedCoprimeFourCycle (C₀ ∪ clusterUnion (C₁ :: rest)) ∧
        coveredDensity (C₀ ∪ clusterUnion (C₁ :: rest)) ≤
          coprimeBonferroniBound (C₀ ∪ clusterUnion (C₁ :: rest))) ∧
    (∀ Cs : List (Finset Congruence),
      (∀ C ∈ Cs, IsNonCoprimeCluster C) → PairwiseCrossCoprime Cs →
      coprimeBonferroniBound (clusterUnion Cs) < coveredDensity (clusterUnion Cs) →
      ∃ pre A mid B post, Cs = pre ++ A :: mid ++ B :: post ∧
        1 < reciprocalSum A ∧ 1 < reciprocalSum B)

def Claim.nonChordalSingleHeavyClusterBonferroniBound_proved : Prop :=
  NonChordalSingleHeavyClusterBonferroniBound

/-- **Unrestricted Coprime Bonferroni Question** (refuted). -/
def UnrestrictedCoprimeBonferroniQuestion : Prop :=
  ∀ S : Finset Congruence, ValidModuli S → IsDistinctModuli S →
    coveredDensity S ≤ coprimeBonferroniBound S

def Claim.unrestrictedCoprimeBonferroniQuestion_refuted : Prop :=
  ¬ UnrestrictedCoprimeBonferroniQuestion

/-- **Arbitrarily Negative Triangle-Free Covering Failure of Theorem 1.9**. -/
def TriangleFreeCoveringArbitrarilyNegativeBonferroni : Prop :=
  ∀ K : ℚ, ∃ S : Finset Congruence,
    ValidModuli S ∧ IsDistinctModuli S ∧ CoversAllInt S ∧
      coveredDensity S = 1 ∧ coprimeTripleSum S = 0 ∧ coprimeBonferroniBound S < K

def Claim.triangleFreeCoveringArbitrarilyNegativeBonferroni_proved : Prop :=
  TriangleFreeCoveringArbitrarilyNegativeBonferroni

/-- **Unrestricted Three-Modulus Coprime Bonferroni Bound**. -/
def ThreeModulusCoprimeBonferroniBound : Prop :=
  ∀ S : Finset Congruence, ValidModuli S → S.card ≤ 3 →
    coveredDensity S ≤ coprimeBonferroniBound S

def Claim.threeModulusCoprimeBonferroniBound_proved : Prop :=
  ThreeModulusCoprimeBonferroniBound

/-- **Hub-Plus-Coprime-Tail Bonferroni Bound**. -/
def HubPlusCoprimeTailBonferroniBound : Prop :=
  ∀ H T : Finset Congruence,
    IsNonCoprimeCluster H → ValidModuli T → IsDistinctModuli T → IsPairwiseCoprimeModuli T →
      Disjoint H T → (∀ a ∈ H, ∀ t ∈ T, Nat.Coprime a.modulus t.modulus) →
      coveredDensity (H ∪ T) ≤ coprimeBonferroniBound (H ∪ T)

def Claim.hubPlusCoprimeTailBonferroniBound_proved : Prop :=
  HubPlusCoprimeTailBonferroniBound

end TruthMines.Results.SmoothCoveringSystems

end
