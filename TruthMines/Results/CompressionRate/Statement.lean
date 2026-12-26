module

public import TruthMines.Results.CubeJoin.Statement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Statement: The rate of unlabeled compression under repeated joins

Specification for `rate_le_iff`, `repeated_join_rate`, and `linear_excess_iff`,
determining the asymptotic unlabeled compression rate under repeated disjoint joins
(Pálvölgyi and Tardos, arXiv:1811.12471, pp. 5 and 8).
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real CubeJoin Filter Topology

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-- An observation is a domain and a witnessing row. Only the restriction
of that row is to be recovered. -/
abbrev Obs (F : Finset (Finset X)) := Finset X × ↥F

/-- A word of n local sets, used for messages as well as predictions. -/
abbrev Word (X : Type*) (n : ℕ) := Fin n → Finset X

variable {F : Finset (Finset X)}

/-- Local success requires an eligible message and a correct extension. -/
def Hit (s : Obs F) (T g : Finset X) : Prop :=
  T ⊆ s.1 ∧ s.1 ∩ g = s.1 ∩ s.2.val

instance (s : Obs F) (T g : Finset X) : Decidable (Hit s T g) := by
  unfold Hit
  infer_instance

/-- Read a subset of the disjoint union one block at a time. -/
def splitSet (A : Finset (Fin n × X)) : Word X n :=
  fun i => univ.filter (fun x => (i,x) ∈ A)

/-- The n-fold join of F on disjoint copies of the original domain. -/
def power (F : Finset (Finset X)) (n : ℕ) : Finset (Finset (Fin n × X)) :=
  univ.filter (fun f => ∀ i, splitSet f i ∈ F)

/-- Optimal worst-case size for the n-fold join. -/
def size (F : Finset (Finset X)) (n : ℕ) := ucs (power F n)

/-- Weight of samples that can use T for the prediction g. -/
def load (w : Obs F → ℝ) (T g : Finset X) : ℝ :=
  ∑ s, if Hit s T g then w s else 0

/-- Single-copy criterion for rate r. For each nonnegative price t
and each weighting of partial samples, a decoder can achieve at least
the indicated discounted total, counting all successful messages.
There are no quantifiers over repeated joins in this condition. -/
def Test (F : Finset (Finset X)) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ w : Obs F → ℝ, (∀ s, 0 ≤ w s) →
    ∃ D : Finset X → Finset X,
      exp (-t * r) * (∑ s, w s) ≤ ∑ T, exp (-t * T.card) * load w T (D T)

/-- A quantity computed from the single input class. -/
def rate (F : Finset (Finset X)) : ℝ :=
  sInf {r : ℝ | (F.vcDim : ℝ) ≤ r ∧ Test F r}

/-- A certificate that the weighted bound fails at the rational rate a/b.
For each local message T, the number p(T) bounds from above the weight of
samples it could serve, whatever the decoder's output. -/
def Witness (F : Finset (Finset X)) (a b : ℕ) : Prop :=
  ∃ (z : ℝ) (w : Obs F → ℝ) (p : Finset X → ℝ),
    0 < z ∧ z ≤ 1 ∧ (∀ s, 0 ≤ w s) ∧ (∀ T g, load w T g ≤ p T) ∧
      (∑ T, z ^ (b * T.card) * p T) < z ^ a * ∑ s, w s

end

/-- Test for any proposed real upper bound, with no reference to joins
in the right-hand side. -/
def Claim.rate_le_iff.{u} : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X] {F : Finset (Finset X)},
    F.Nonempty → ∀ r : ℝ, rate F ≤ r ↔ (F.vcDim : ℝ) ≤ r ∧ Test F r

/-- Single-copy formula for the limiting rate, in a form allowing
comparisons to rational thresholds by polynomial inequalities alone. -/
def Claim.repeated_join_rate.{u} : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X] {F : Finset (Finset X)},
    F.Nonempty →
      Tendsto (fun n : ℕ => size F n / (n : ℝ)) atTop (𝓝 (rate F)) ∧
      ∀ a b : ℕ, 0 < b → (rate F ≤ a / (b : ℝ) ↔ b * F.vcDim ≤ a ∧ ¬Witness F a b)

/-- Exact criterion for a linear excess in the amplification question
on page 5. A witness lower-bounds the cost at every positive power. -/
def Claim.linear_excess_iff.{u} : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X] {F : Finset (Finset X)},
    F.Nonempty →
      ((∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 0 < n → (n : ℝ) * (F.vcDim + ε) ≤ size F n) ↔
        Witness F F.vcDim 1)

end TruthMines.Results.CompressionRate
