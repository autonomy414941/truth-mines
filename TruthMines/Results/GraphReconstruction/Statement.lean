module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic

/-!
# Statements for Multiplicity, Edit Distance, and Resilience in Vertex Reconstruction

Defines the ordinary vertex deck (`SameDeck`, `Reconstructible`), partial report agreement
(`MatchesReport`), edit distance and adversarial exposure (`editDistance`, `charged`,
`vulnerable`, `exposed`), bounded-odds weights (`toggle`, `BoundedOdds`, `independentMass`),
sampling helpers (`bits`, `slots`, `radius`, `drawn`, `largeSampleOdds`), and all headline
claims of this package.
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction

/-- Equality of the multisets of isomorphism classes of vertex-deleted cards. -/
def SameDeck {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ e : V ≃ W, ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {e v}ᶜ)

/-- The conclusion of the Kelly–Ulam conjecture at a given graph. -/
def Reconstructible {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (U : Type) [Fintype U] (K : SimpleGraph U), SameDeck G K → Nonempty (G ≃g K)

/-- The number of binary digits, with one digit reserved for zero. -/
def bits (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- At least `t` cards in common, counting multiplicities. Select exactly
`t` deletion occurrences and match them injectively to report slots. -/
def MatchesReport {V : Type*} (G : SimpleGraph V) (D : V → SimpleGraph V) (t : ℕ) : Prop :=
  ∃ S : Finset V, S.card = t ∧ ∃ e : V → V, Set.InjOn e S ∧
    ∀ x ∈ S, Nonempty (G.induce {x}ᶜ ≃g (D (e x)).induce {e x}ᶜ)

/-- The minimum number of unordered edge additions and removals. -/
def editDistance {V : Type*} [Fintype V] (G H : SimpleGraph V) : ℕ :=
  (symmDiff G.edgeFinset H.edgeFinset).card

/-- The adversary pays only for edits outside the offered set `S`. -/
def charged {V : Type*} [Fintype V] (S : Finset (Sym2 V)) (G H : SimpleGraph V) : ℕ :=
  (symmDiff G.edgeFinset H.edgeFinset \ S).card

/-- The adverse event, with an unrestricted choice of edits after observing `G`. -/
def vulnerable {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ H : SimpleGraph V, editDistance G H ≤ r ∧ ¬Reconstructible H

/-- A nonreconstructible graph is reachable allowing arbitrary changes on `W`
and at most `r` additional unordered edge changes anywhere. -/
def exposed {V : Type*} [Fintype V] (G : SimpleGraph V) (W : Finset (Sym2 V)) (r : ℕ) : Prop :=
  ∃ H : SimpleGraph V, charged W G H ≤ r ∧ ¬Reconstructible H

/-- Change the status of the unordered pair `a, b`. -/
def toggle {V : Type*} (a b : V) (G : SimpleGraph V) : SimpleGraph V :=
  fromEdgeSet {e | e ∈ G.edgeSet ↔ e ≠ s(a, b)}

/-- A nonnegative weight with bounded ratios across one-edge changes. -/
def BoundedOdds {V : Type*} (w : SimpleGraph V → ℝ) (q : ℕ) : Prop :=
  (∀ G, 0 ≤ w G) ∧ ∀ a b, a ≠ b → ∀ G, w G ≤ q * w (toggle a b G)

/-- The probability of a labelled graph under independent edge sampling. -/
def independentMass {V : Type*} [Fintype V] (p : Sym2 V → ℝ) (G : SimpleGraph V) : ℝ :=
  ∏ e ∈ (⊤ : SimpleGraph V).edgeFinset, if e ∈ G.edgeSet then p e else 1 - p e

/-- All eligible unordered edge locations. -/
def slots (V : Type*) [Fintype V] := (⊤ : SimpleGraph V).edgeFinset

/-- The edit radius and the exponent of the exceptional probability bound. -/
def radius (n q : ℕ) : ℕ := n ^ 2 / (262144 * q)

/-- The set of locations seen in a list of independent draws. -/
def drawn {α : Type*} {E : Finset α} {k : ℕ} (s : Fin k → E) : Finset α :=
  univ.image fun i => (s i).val

/-- Effective odds for the two explicit sample sizes. -/
def largeSampleOdds (n q : ℕ) := 4 * q * 2 ^ (bits n / 2)

/-! ## Claims -/

def Claim.reconstruction_list_bound.{u_1, u_2} : Prop :=
  ∀ {V : Type u_1} {ι : Type u_2} [Fintype V] [Fintype ι] {t : ℕ},
    3 ≤ t → ∀ (D : V → SimpleGraph V) (G : ι → SimpleGraph V),
    (∀ i j, Nonempty (G i ≃g G j) → i = j) →
    (∀ i, MatchesReport (G i) D t) →
    (Fintype.card ι) ^ (t - 2) * t ^ t ≤
      (Fintype.card V).factorial ^ 2 * (Fintype.card V) ^ t

def Claim.reconstruction_multiplicity.{u_1, u_2} : Prop :=
  ∀ {V : Type u_1} {ι : Type u_2} [Fintype V] [Fintype ι],
    3 ≤ Fintype.card V → ∀ (H : SimpleGraph V) (G : ι → SimpleGraph V),
    (∀ i j, Nonempty (G i ≃g G j) → i = j) →
    (∀ i, SameDeck (G i) H) →
    (Fintype.card ι) ^ (Fintype.card V - 2) ≤ (Fintype.card V).factorial ^ 2

def Claim.reconstruction_quadratic.{u_1, u_2} : Prop :=
  ∀ {V : Type u_1} {ι : Type u_2} [Fintype V] [Fintype ι],
    5 ≤ Fintype.card V → ∀ (H : SimpleGraph V) (G : ι → SimpleGraph V),
    (∀ i j, Nonempty (G i ≃g G j) → i = j) →
    (∀ i, SameDeck (G i) H) →
    Fintype.card ι ≤ (Fintype.card V) ^ 2

def Claim.linear_noise_resilience.{u_1} : Prop :=
  ∀ {V : Type u_1} [Fintype V] {w : SimpleGraph V → ℝ},
    2 ^ 32 ≤ Fintype.card V →
    BoundedOdds w (Fintype.card V / 16384) →
    (2 : ℝ) ^ Fintype.card V *
      (∑ G with vulnerable G (Fintype.card V), w G) ≤ ∑ G, w G

def Claim.independent_linear_noise.{u_1} : Prop :=
  ∀ {V : Type u_1} [Fintype V] {p : Sym2 V → ℝ},
    2 ^ 32 ≤ Fintype.card V →
    (∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      16384 / (Fintype.card V : ℝ) ≤ p e ∧ p e ≤ 1 - 16384 / (Fintype.card V : ℝ)) →
    (2 : ℝ) ^ Fintype.card V *
      (∑ G with vulnerable G (Fintype.card V), independentMass p G) ≤ 1

def Claim.linear_random_perturbation.{u_1} : Prop :=
  ∀ {V : Type u_1} [Fintype V] (H : SimpleGraph V),
    2 ^ 32 ≤ Fintype.card V →
    (2 : ℝ) ^ Fintype.card V *
      (∑ G with vulnerable G (Fintype.card V), independentMass
        (fun e => if e ∈ H.edgeSet then 1 - 16384 / (Fintype.card V : ℝ)
          else 16384 / (Fintype.card V : ℝ)) G) ≤ 1

def Claim.reconstruction_logarithmic_draws.{u_1} : Prop :=
  ∀ {q : ℕ} {V : Type u_1} [Fintype V] {k : ℕ} {p : Sym2 V → ℝ},
    2 ^ 84 ≤ Fintype.card V → 1 ≤ q → q ≤ bits (Fintype.card V) →
    (∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      1 / ((q : ℝ) + 1) ≤ p e ∧ p e ≤ 1 - 1 / ((q : ℝ) + 1)) →
    k ≤ (slots V).card / 4 * (bits (Fintype.card V) / 2) →
    let r := radius (Fintype.card V) (largeSampleOdds (Fintype.card V) q)
    (2 : ℝ) ^ r * (∑ a : (Fin k → slots V) × SimpleGraph V with
        exposed a.2 (drawn a.1) r, independentMass p a.2) ≤ ((slots V).card : ℝ) ^ k

def Claim.reconstruction_almost_all_locations.{u_1} : Prop :=
  ∀ {q : ℕ} {V : Type u_1} [Fintype V] {k : ℕ} {p : Sym2 V → ℝ},
    2 ^ 84 ≤ Fintype.card V → 1 ≤ q → q ≤ bits (Fintype.card V) →
    (∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      1 / ((q : ℝ) + 1) ≤ p e ∧ p e ≤ 1 - 1 / ((q : ℝ) + 1)) →
    k + 2 ≤ (slots V).card →
    (slots V).card ≤ 2 ^ (bits (Fintype.card V) / 4) * ((slots V).card - k) →
    let r := radius (Fintype.card V) (largeSampleOdds (Fintype.card V) q)
    (2 : ℝ) ^ r * (∑ a : ↥((slots V).powersetCard k) × SimpleGraph V with
        exposed a.2 a.1.val r, independentMass p a.2) ≤ ((slots V).card.choose k : ℝ)

def Claim.worst_case_reconstruction_distance.{u_1} : Prop :=
  ∀ {V : Type u_1} [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    ∃ J : SimpleGraph V, Reconstructible J ∧
      editDistance G J ≤ 16384 * bits (Fintype.card V) ^ 2

def Claim.reconstruction_resilience.{u_1} : Prop :=
  ∀ {V : Type u_1} [Fintype V] {q : ℕ} {w : SimpleGraph V → ℝ},
    BoundedOdds w q → 1 ≤ q →
    262144 * q * bits (Fintype.card V) ^ 2 ≤ Fintype.card V →
    (2 : ℝ) ^ radius (Fintype.card V) q *
      (∑ G with vulnerable G (radius (Fintype.card V) q), w G) ≤ ∑ G, w G

def Claim.uniform_reconstruction_resilience.{u_1} : Prop :=
  ∀ {V : Type u_1} [Fintype V],
    2 ^ 32 ≤ Fintype.card V →
    2 ^ (Fintype.card V ^ 2 / 262144) *
      (univ.filter fun G : SimpleGraph V => ∃ H : SimpleGraph V,
        editDistance G H ≤ Fintype.card V ^ 2 / 262144 ∧ ¬Reconstructible H).card ≤
        Fintype.card (SimpleGraph V)

def Claim.independent_reconstruction_resilience.{u_1} : Prop :=
  ∀ {V : Type u_1} [Fintype V] {q : ℕ} {p : Sym2 V → ℝ},
    (∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      1 / ((q : ℝ) + 1) ≤ p e ∧ p e ≤ 1 - 1 / ((q : ℝ) + 1)) →
    1 ≤ q → 262144 * q * bits (Fintype.card V) ^ 2 ≤ Fintype.card V →
    (2 : ℝ) ^ radius (Fintype.card V) q *
      (∑ G with vulnerable G (radius (Fintype.card V) q), independentMass p G) ≤ 1

end TruthMines.Results.GraphReconstruction
