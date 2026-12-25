module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Statements for Multipartite Quadrilateral Ramsey Numbers and `C_4`-Free Edge Bounds

Defines quadrilateral containment, edge-colorings of complete balanced multipartite graphs,
multipartite and classical quadrilateral Ramsey predicates, `TuranQuadrilateralBound`, and
all headline claims of this package.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MultipartiteQuadrilateralRamsey

open scoped BigOperators
open Finset

/-- A simple graph `G` contains a quadrilateral (`C_4`) if there exist four pairwise distinct
vertices forming a four-cycle in `G`. -/
def HasQuadrilateral {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, [a, b, c, d].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

/-- The monochromatic subgraph in color `i` determined by an edge coloring `c : Sym2 V → Fin k`
of a base graph `G`. -/
def colorGraph {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (c : Sym2 V → Fin k) (i : Fin k) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c s(u, v) = i
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- The complete balanced `p`-partite graph `K_n^p` on `Fin p × Fin n`, with `p` independent
parts each of cardinality `n`. -/
def completeMultipartiteGraph (p n : ℕ) : SimpleGraph (Fin p × Fin n) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- `MultipartiteQuadrilateralRamseyUpper p k n` expresses `r_p(C_4, k) ≤ n` (with `n ≥ 1`):
every `k`-coloring of the edges of `K_n^p` contains a monochromatic quadrilateral. -/
def MultipartiteQuadrilateralRamseyUpper (p k n : ℕ) : Prop :=
  0 < n ∧ ∀ c : Sym2 (Fin p × Fin n) → Fin k,
    ∃ i : Fin k, HasQuadrilateral (colorGraph (completeMultipartiteGraph p n) c i)

/-- `MultipartiteQuadrilateralRamseyExact p k n` expresses `r_p(C_4, k) = n`:
`n ≥ 1` forces a monochromatic quadrilateral in every `k`-coloring of `K_n^p`, and no smaller
positive part size `m < n` has this property. -/
def MultipartiteQuadrilateralRamseyExact (p k n : ℕ) : Prop :=
  MultipartiteQuadrilateralRamseyUpper p k n ∧
    ∀ m : ℕ, 0 < m → m < n → ¬ MultipartiteQuadrilateralRamseyUpper p k m

/-- Classical multicolor quadrilateral Ramsey upper-bound predicate `R_k(C_4) ≤ m` (with `m ≥ 1`):
every `k`-coloring of the complete graph `K_m` contains a monochromatic quadrilateral. -/
def ClassicalQuadrilateralRamseyUpper (k m : ℕ) : Prop :=
  0 < m ∧ ∀ c : Sym2 (Fin m) → Fin k,
    ∃ i : Fin k, HasQuadrilateral (colorGraph (⊤ : SimpleGraph (Fin m)) c i)

/-- `R_k(C_4) = m` for classical multicolor quadrilateral Ramsey numbers. -/
def ClassicalQuadrilateralRamseyExact (k m : ℕ) : Prop :=
  ClassicalQuadrilateralRamseyUpper k m ∧
    ∀ s : ℕ, 0 < s → s < m → ¬ ClassicalQuadrilateralRamseyUpper k s

/-- Explicit Finset of neighbors of `u` in `G`. -/
def neighborFinsetOf {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ.filter (G.Adj u)

/-- Degree of `u` in `G`. -/
def degreeOf {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : ℕ :=
  (neighborFinsetOf G u).card

/-- `TuranQuadrilateralBound N B` asserts `ex(N, C_4) ≤ B` in degree-sum form: every `C_4`-free
simple graph on an `N`-element vertex type `V` has degree sum at most `2 * B`. -/
def TuranQuadrilateralBound (N B : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = N →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj], ¬ HasQuadrilateral G →
      ∑ u : V, degreeOf G u ≤ 2 * B

/-! ## Claims -/

/-- Universal closed-form upper bound `r_p(C_4, k) ≤ ⌊k^2 / (p - 1)⌋ + k + 1` for all `p ≥ 2, k ≥ 1`. -/
def Claim.universalMultipartiteQuadrilateralClosedFormBound_proved : Prop :=
  ∀ {p k : ℕ}, 2 ≤ p → 1 ≤ k →
    MultipartiteQuadrilateralRamseyUpper p k (k * k / (p - 1) + k + 1)

/-- Infinite two-parameter prime-power exact family `r_p(C_4, ell^r) = 2` for `(q^2 + q)/2 + 2 ≤ p ≤ q^2 + 1`. -/
def Claim.primePowerRamseyC4Exact2_proved : Prop :=
  ∀ (ell r p : ℕ) [Fact (Nat.Prime ell)], r ≠ 0 → 3 ≤ ell ^ r →
    ((ell ^ r) * (ell ^ r) + ell ^ r) / 2 + 2 ≤ p →
    p ≤ (ell ^ r) * (ell ^ r) + 1 →
    MultipartiteQuadrilateralRamseyExact p (ell ^ r) 2

def Claim.ramseyC4Exact_5_3_4_proved : Prop :=
  MultipartiteQuadrilateralRamseyExact 5 3 4

def Claim.ramseyC4Exact_6_3_3_proved : Prop :=
  MultipartiteQuadrilateralRamseyExact 6 3 3

def Claim.ramseyC4Exact_7_to_10_3_2_proved : Prop :=
  ∀ {p : ℕ}, 7 ≤ p → p ≤ 10 → MultipartiteQuadrilateralRamseyExact p 3 2

def Claim.ramseyC4Exact_8_4_3_proved : Prop :=
  MultipartiteQuadrilateralRamseyExact 8 4 3

def Claim.ramseyC4Exact_9_4_3_proved : Prop :=
  MultipartiteQuadrilateralRamseyExact 9 4 3

def Claim.ramseyC4Exact_12_5_3_proved : Prop :=
  MultipartiteQuadrilateralRamseyExact 12 5 3

def Claim.ramseyC4Upper_5_4_6_proved : Prop :=
  MultipartiteQuadrilateralRamseyUpper 5 4 6

def Claim.ramseyC4Upper_6_4_5_proved : Prop :=
  MultipartiteQuadrilateralRamseyUpper 6 4 5

def Claim.ramseyC4Upper_5_5_9_proved : Prop :=
  MultipartiteQuadrilateralRamseyUpper 5 5 9

def Claim.ramseyC4Upper_6_5_7_proved : Prop :=
  MultipartiteQuadrilateralRamseyUpper 6 5 7

def Claim.ramseyC4PartThresholds_3Colors_proved : Prop :=
  ∀ p : ℕ, (MultipartiteQuadrilateralRamseyUpper p 3 2 ↔ 7 ≤ p) ∧
    (MultipartiteQuadrilateralRamseyUpper p 3 3 ↔ 6 ≤ p)

def Claim.ramseyC4Upper_4_5_12_proved : Prop :=
  MultipartiteQuadrilateralRamseyUpper 4 5 12

def Claim.turan_quadrilateral_45 : Prop := TuranQuadrilateralBound 45 157
def Claim.turan_quadrilateral_46 : Prop := TuranQuadrilateralBound 46 161
def Claim.turan_quadrilateral_47 : Prop := TuranQuadrilateralBound 47 166
def Claim.turan_quadrilateral_48 : Prop := TuranQuadrilateralBound 48 171
def Claim.turan_quadrilateral_49 : Prop := TuranQuadrilateralBound 49 176
def Claim.turan_quadrilateral_50 : Prop := TuranQuadrilateralBound 50 182
def Claim.turan_quadrilateral_126 : Prop := TuranQuadrilateralBound 126 734
def Claim.turan_quadrilateral_165 : Prop := TuranQuadrilateralBound 165 1088
def Claim.upper_6_9_21 : Prop := MultipartiteQuadrilateralRamseyUpper 6 9 21
def Claim.upper_5_10_33 : Prop := MultipartiteQuadrilateralRamseyUpper 5 10 33

def Claim.secondOrder_near_square : Prop :=
  ∀ {k n : ℕ}, 200000 ≤ k → 8 * k ^ 2 ≤ 8 * n + k → n ≤ k ^ 2 →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj], ¬ HasQuadrilateral G →
      (G.edgeFinset.card : ℝ) < (n : ℝ) * Real.sqrt n / 2 + 3 / 32 * n

def Claim.secondOrder_below_square : Prop :=
  ∀ {k n : ℕ}, 200000 ≤ k → 10 * k ^ 2 ≤ 10 * n + k → 20 * n + k ≤ 20 * k ^ 2 →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj], ¬ HasQuadrilateral G →
      (G.edgeFinset.card : ℝ) < (n : ℝ) * Real.sqrt n / 2 + 93 / 1000 * n

def Claim.secondOrder_positive_density : Prop :=
  ∀ (N : ℕ), 400000 ^ 2 ≤ N →
    ∃ T : Finset ℕ, T ⊆ Icc 1 N ∧ N ≤ 100 * T.card ∧
      ∀ n ∈ T, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj], ¬ HasQuadrilateral G →
          (G.edgeFinset.card : ℝ) < (n : ℝ) * Real.sqrt n / 2 + 93 / 1000 * n

end TruthMines.Results.MultipartiteQuadrilateralRamsey
