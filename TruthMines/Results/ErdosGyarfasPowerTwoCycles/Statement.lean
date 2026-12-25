module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Definitions and Claims for the Erdős–Gyárfás Power-of-Two Cycle Conjecture

Declares the Erdős–Gyárfás Power-of-Two Cycle Conjecture (Erdős Problem #64, 1995), its
minimal-counterexample vocabulary, and the proved headline claims:
- `Claim.erdosGyarfas_holds_for_order_lt_10`: unconditional verification for `1 ≤ n < 10`.
- `Claim.erdosGyarfasConjecture_iff_no_sub_double_counterexample`: exact logical equivalence
  reducing the conjecture to ruling out counterexamples in the sub-double edge-density regime
  `109 * |E(G)| + 290 ≤ 209 * n` with sharpened `C₄`-free degeneracy ceilings.
- `Claim.minimalCounterexampleEdgeDensitySubDouble`: sub-double edge density
  `109 * |E(G)| + 290 ≤ 209 * n` (and `+ 483` for `h ≥ 6`) for every minimal counterexample.
- `Claim.minimalCounterexampleBipartiteEdgeDensity`: bipartite sub-double edge density
  `10 * |E(G)| + 29 ≤ 19 * n` (and `+ 48` for `h ≥ 6`) for every bipartite minimal counterexample.
-/

@[expose] public section

namespace TruthMines.Results.ErdosGyarfasPowerTwoCycles

/-- A simple graph `G` contains a cycle whose length is a power of two (`2 ^ k` with `k ≥ 2`). -/
def HasPowerOfTwoCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (w : G.Walk v v) (k : ℕ), w.IsCycle ∧ 2 ≤ k ∧ w.length = 2 ^ k

/-- Induced degree of `v` inside a finite vertex set `S`. -/
def degIn {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

/-- A graph `G` on `Fin n` is a counterexample to the Erdős–Gyárfás Conjecture if `n > 0`,
every vertex has degree at least `3`, and `G` contains no power-of-two cycle. -/
def IsErdosGyarfasCounterexample {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Prop :=
  0 < n ∧ (∀ v : Fin n, 3 ≤ G.degree v) ∧ ¬ HasPowerOfTwoCycle G

/-- A counterexample `G` on `Fin n` is minimal if it lexicographically minimizes
`(n, G.edgeFinset.card)` over all counterexamples. -/
def IsMinimalErdosGyarfasCounterexample {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Prop :=
  IsErdosGyarfasCounterexample G ∧
  (∀ (m : ℕ), m < n →
    ∀ (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj], ¬ IsErdosGyarfasCounterexample G') ∧
  (∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj],
    G'.edgeFinset.card < G.edgeFinset.card → ¬ IsErdosGyarfasCounterexample G')

/-- Degree-`3` vertex set `L` of `G`. -/
def lowDegVerts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter (fun v => G.degree v = 3)

/-- High-degree (`≥ 4`) vertex set `H` of `G`. -/
def highDegVerts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter (fun v => 4 ≤ G.degree v)

/-- Degree-`3` vertices with `2` neighbors in `H`. -/
def lowDeg2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  (lowDegVerts G).filter (fun v => degIn G (highDegVerts G) v = 2)

/-- **The Erdős–Gyárfás Conjecture (1995, Erdős Problem #64)**:
every nonempty finite simple graph `G` of minimum degree at least `3` contains a cycle whose
length is a power of two (`2 ^ k` for some `k ≥ 2`). -/
def ErdosGyarfasConjecture : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, 3 ≤ G.degree v) → HasPowerOfTwoCycle G

/-! ## Claims -/

/-- Unconditional verification of the Erdős–Gyárfás Conjecture for all graphs of order `1 ≤ n < 10`
(in fact producing a `4`-cycle). -/
def Claim.erdosGyarfas_holds_for_order_lt_10 : Prop :=
  ∀ {n : ℕ}, 0 < n → n < 10 →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, 3 ≤ G.degree v) → HasPowerOfTwoCycle G

/-- Exact logical equivalence between `ErdosGyarfasConjecture` and the non-existence of any
counterexample satisfying the sub-double edge-density bound `109 * |E(G)| + 290 ≤ 209 * n`
and the sharpened `C₄`-free degeneracy ceilings `|L₂| ≤ 2h - 5` (`h ≥ 6`) and `3h + 5 ≤ n`
(`h ≥ 6 ∨ n ≥ 20`). -/
def Claim.erdosGyarfasConjecture_iff_no_sub_double_counterexample : Prop :=
  ErdosGyarfasConjecture ↔
  ¬ ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
      let _ : DecidableRel G.Adj := inst
      IsErdosGyarfasCounterexample G ∧
      10 ≤ n ∧
      109 * G.edgeFinset.card + 290 ≤ 209 * n ∧
      (6 ≤ (highDegVerts G).card →
        (lowDeg2 G).card ≤ 2 * (highDegVerts G).card - 5 ∧
        109 * G.edgeFinset.card + 483 ≤ 209 * n) ∧
      (6 ≤ (highDegVerts G).card ∨ 20 ≤ n →
        3 * (highDegVerts G).card + 5 ≤ n ∧
        2 * n + 5 ≤ 3 * (lowDegVerts G).card)

/-- Sub-double edge density for every minimal Erdős–Gyárfás counterexample. -/
def Claim.minimalCounterexampleEdgeDensitySubDouble : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj],
    IsMinimalErdosGyarfasCounterexample G →
    109 * G.edgeFinset.card + 290 ≤ 209 * n ∧
    (6 ≤ (highDegVerts G).card → 109 * G.edgeFinset.card + 483 ≤ 209 * n)

/-- Bipartite sub-double edge density for every bipartite minimal Erdős–Gyárfás counterexample. -/
def Claim.minimalCounterexampleBipartiteEdgeDensity : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj],
    IsMinimalErdosGyarfasCounterexample G →
    G.IsBipartite →
    10 * G.edgeFinset.card + 29 ≤ 19 * n ∧
    (6 ≤ (highDegVerts G).card → 10 * G.edgeFinset.card + 48 ≤ 19 * n)

end TruthMines.Results.ErdosGyarfasPowerTwoCycles
