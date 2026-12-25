module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset

/-!
# Statements for Sub-Half Domination Upper Bound `505 / 1024 < 1 / 2` for `5`-Token Graphs of Stars

Declares `IsDominatingSet`, `dominatingCardFinset`, `dominationNumber`, `tokenGraph`, `starGraph`,
and the seven headline domination upper-bound claims for `F_5(S_n)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.StarTokenGraphDomination

/-- A finite subset `D` of vertices dominates `G` if every vertex of `G` either
lies in `D` or is adjacent to a vertex in `D`. -/
def IsDominatingSet {W : Type*} (G : SimpleGraph W) (D : Finset W) : Prop :=
  ∀ v : W, v ∈ D ∨ ∃ u ∈ D, G.Adj v u

instance instDecidablePredIsDominatingSet {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    DecidablePred (IsDominatingSet G) := by
  intro D
  unfold IsDominatingSet
  infer_instance

lemma isDominatingSet_univ {W : Type*} [Fintype W] (G : SimpleGraph W) :
    IsDominatingSet G Finset.univ :=
  fun _ => Or.inl (Finset.mem_univ _)

/-- The set of cardinalities of dominating sets of a finite simple graph `G`. -/
def dominatingCardFinset {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] : Finset ℕ :=
  ((Finset.univ : Finset W).powerset.filter (IsDominatingSet G)).image Finset.card

lemma dominatingCardFinset_nonempty {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    (dominatingCardFinset G).Nonempty := by
  refine ⟨(Finset.univ : Finset W).card, Finset.mem_image.mpr ?_⟩
  refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨?_, isDominatingSet_univ G⟩, rfl⟩
  exact Finset.mem_powerset.mpr (Finset.Subset.refl _)

/-- The domination number `γ(G)` of a finite simple graph `G`: the minimum
cardinality of a dominating set of `G`. -/
def dominationNumber {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] : ℕ :=
  (dominatingCardFinset G).min' (dominatingCardFinset_nonempty G)

/-- The `k`-token graph `F_k(G)` of a simple graph `G`: vertices are `k`-element
subsets of `V`, and `A`, `B` are adjacent iff `symmDiff A.1 B.1 = {u, v}` for
some `u ∈ A.1 \ B.1` and `v ∈ B.1 \ A.1` with `G.Adj u v`. -/
def tokenGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph {A : Finset V // A.card = k} where
  Adj A B :=
    ∃ u ∈ A.1 \ B.1, ∃ v ∈ B.1 \ A.1,
      symmDiff A.1 B.1 = ({u, v} : Finset V) ∧ G.Adj u v
  symm := ⟨by
    rintro A B ⟨u, hu, v, hv, hsd, hadj⟩
    refine ⟨v, hv, u, hu, ?_, hadj.symm⟩
    rw [symmDiff_comm, hsd, Finset.pair_comm]⟩
  loopless := ⟨by
    rintro A ⟨u, hu, -⟩
    simp at hu⟩

instance instDecidableRelTokenGraphAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    DecidableRel (tokenGraph G k).Adj := by
  intro A B
  change Decidable (∃ u ∈ A.1 \ B.1, ∃ v ∈ B.1 \ A.1,
    symmDiff A.1 B.1 = ({u, v} : Finset V) ∧ G.Adj u v)
  infer_instance

/-- The star graph `S_n = K_{1, n}` on `n + 1` vertices `Option (Fin n)`, with
center vertex `none` and `n` leaf vertices `some i` (`i : Fin n`). -/
def starGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj x y := x.isNone ≠ y.isNone
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance instDecidableRelStarGraphAdj (n : ℕ) :
    DecidableRel (starGraph n).Adj := by
  intro x y
  change Decidable (x.isNone ≠ y.isNone)
  infer_instance

/-! ## Claims -/

/-- Exact all-`n` polynomial upper bound (additive form) on `γ(F_5(S_n))`. -/
def Claim.dominationNumber_tokenGraph_star_5_add_le : Prop :=
  ∀ n : ℕ,
    dominationNumber (tokenGraph (starGraph n) 5) +
      (816 * Nat.choose (n / 32) 4 +
       720 * ((n / 32) * Nat.choose (n / 32) 3) +
       360 * (Nat.choose (n / 32) 2) ^ 2 +
       10800 * ((n / 32) ^ 2 * Nat.choose (n / 32) 2) +
       16500 * (n / 32) ^ 4) ≤
      Nat.choose n 4

/-- Exact all-`n` polynomial upper bound (subtracted form) on `γ(F_5(S_n))`. -/
def Claim.dominationNumber_tokenGraph_star_5_le : Prop :=
  ∀ n : ℕ,
    dominationNumber (tokenGraph (starGraph n) 5) ≤
      Nat.choose n 4 -
      (816 * Nat.choose (n / 32) 4 +
       720 * ((n / 32) * Nat.choose (n / 32) 3) +
       360 * (Nat.choose (n / 32) 2) ^ 2 +
       10800 * ((n / 32) ^ 2 * Nat.choose (n / 32) 2) +
       16500 * (n / 32) ^ 4)

/-- Standalone pure-Mathlib `Finset` existence theorem for `5`-token domination on `S_n`. -/
def Claim.exists_star_5_token_dominating_finset_le : Prop :=
  ∀ n : ℕ,
    ∃ 𝒟 : Finset (Finset (Option (Fin n))),
      (∀ S ∈ 𝒟, S.card = 5) ∧
      (∀ T : Finset (Option (Fin n)), T.card = 5 →
        T ∈ 𝒟 ∨ ∃ S ∈ 𝒟, (symmDiff T S).card = 2 ∧ (none : Option (Fin n)) ∈ symmDiff T S) ∧
      𝒟.card ≤
        Nat.choose n 4 -
        (816 * Nat.choose (n / 32) 4 +
         720 * ((n / 32) * Nat.choose (n / 32) 3) +
         360 * (Nat.choose (n / 32) 2) ^ 2 +
         10800 * ((n / 32) ^ 2 * Nat.choose (n / 32) 2) +
         16500 * (n / 32) ^ 4)

/-- Asymptotic domination density bound `505 / 1024` for `F_5(S_n)`. -/
def Claim.eventually_dominationNumber_tokenGraph_star_5_le : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (dominationNumber (tokenGraph (starGraph n) 5) : ℝ) ≤
        ((505 : ℝ) / 1024 + ε) * (Nat.choose n 4 : ℝ)

/-- Effective strict sub-half domination bound: `2 * γ(F_5(S_n)) < C(n, 4)` for all `n ≥ 9859`. -/
def Claim.two_mul_dominationNumber_tokenGraph_star_5_lt_of_ge : Prop :=
  ∀ {n : ℕ}, 9859 ≤ n →
    2 * dominationNumber (tokenGraph (starGraph n) 5) < Nat.choose n 4

/-- Asymptotic strict sub-half domination bound: `2 * γ(F_5(S_n)) < C(n, 4)` eventually. -/
def Claim.eventually_two_mul_dominationNumber_tokenGraph_star_5_lt : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    2 * dominationNumber (tokenGraph (starGraph n) 5) < Nat.choose n 4

/-- Standalone pure-Mathlib `Finset` sub-half existence theorem for `5`-token domination on `S_n`. -/
def Claim.eventually_exists_star_5_token_dominating_finset_lt_half : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ 𝒟 : Finset (Finset (Option (Fin n))),
      (∀ S ∈ 𝒟, S.card = 5) ∧
      (∀ T : Finset (Option (Fin n)), T.card = 5 →
        T ∈ 𝒟 ∨ ∃ S ∈ 𝒟, (symmDiff T S).card = 2 ∧ (none : Option (Fin n)) ∈ symmDiff T S) ∧
      2 * 𝒟.card < Nat.choose n 4

end TruthMines.Results.StarTokenGraphDomination
