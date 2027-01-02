module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic

/-!
# Weighted Matching Polynomials and the Multivariate Half-Plane Property

Definitions and theorem statements for weighted multivariate matching sums (monomer–dimer partition
functions), vertex deletion recurrences, and the multivariate half-plane and imaginary-root theorems
of Heilmann–Lieb (*Commun. Math. Phys.* **25** (1972), Theorem 4.6 and Lemma 4.7) and
Choe–Oxley–Sokal–Wagner (*Adv. Appl. Math.* **32** (2004), Section 10.1, Theorem 10.1).
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open SimpleGraph Classical

universe u v

noncomputable section

namespace TruthMines.Combinatorics.MatchingPolynomials

section Definitions

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {R : Type v} [CommSemiring R]

/-- The finite family of Mathlib matching subgraphs of `G` whose matched vertices lie in `S`. -/
def matchingsOn (G : SimpleGraph V) (S : Finset V) : Finset G.Subgraph := by
  classical
  exact Finset.univ.filter fun M ↦ M.IsMatching ∧ M.verts ⊆ (S : Set V)

/-- Weight of a single matching `M` on `S`: product of edge weights over `M.edgeSet` times product
of vertex activities over the unmatched vertices `S \ M.verts`. -/
def complementaryWeight {G : SimpleGraph V} (S : Finset V)
    (edgeWeight : Sym2 V → R) (x : V → R) (M : G.Subgraph) : R := by
  classical
  exact (∏ e ∈ M.edgeSet.toFinset, edgeWeight e) * ∏ v ∈ S \ M.verts.toFinset, x v

/-- The complementary matching sum (monomer–dimer partition function) on `S`:
`∑_{M ∈ matchingsOn G S} (∏_{e ∈ E(M)} edgeWeight e) (∏_{v ∈ S \ V(M)} x v)`. -/
def complementaryMatchingSum (G : SimpleGraph V) (S : Finset V)
    (edgeWeight : Sym2 V → R) (x : V → R) : R :=
  ∑ M ∈ matchingsOn G S, complementaryWeight S edgeWeight x M

/-- The matched-vertex normalization of the weighted matching sum on `S`:
`∑_{M ∈ matchingsOn G S} (∏_{e ∈ E(M)} edgeWeight e) (∏_{v ∈ V(M)} x v)`. -/
def matchingSum (G : SimpleGraph V) (S : Finset V)
    (edgeWeight : Sym2 V → R) (x : V → R) : R := by
  classical
  exact ∑ M ∈ matchingsOn G S,
    (∏ e ∈ M.edgeSet.toFinset, edgeWeight e) * ∏ v ∈ M.verts.toFinset, x v

/-- The univariate monomer–dimer matching polynomial `P(z)` obtained by specializing
`complementaryMatchingSum` to a common complex monomer variable `X`. -/
def monomerMatchingPolynomial (G : SimpleGraph V) (S : Finset V)
    (edgeWeight : Sym2 V → ℝ) : Polynomial ℂ :=
  complementaryMatchingSum G S (fun e ↦ Polynomial.C (edgeWeight e : ℂ))
    (fun _ ↦ Polynomial.X)

end Definitions

/-- **Edge-product identity and vertex deletion recurrence for weighted matching sums.**
Over any commutative semiring `R`:
1. `matchingSum` equals the sum over matchings of `∏_{e ∈ E(M)} (edgeWeight e * ∏_{v ∈ e} x v)`;
2. for `v ∈ S`, `complementaryMatchingSum G S` satisfies the exact vertex deletion recurrence
   separating matchings leaving `v` unmatched from matchings pairing `v` with an adjacent `w ∈ S \ {v}`;
3. over `ℂ` with nonvanishing activities on `S`, `matchingSum` and `complementaryMatchingSum` are
   related by `(∏_{v ∈ S} x v) * complementaryMatchingSum G S edgeWeight (x⁻¹)`. -/
def Claim.matchingSum_identities_and_deletion : Prop :=
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {R : Type v} [CommSemiring R]
    (G : SimpleGraph V) (S : Finset V) (edgeWeight : Sym2 V → R) (x : V → R),
      matchingSum G S edgeWeight x =
        ∑ M ∈ matchingsOn G S, ∏ e ∈ M.edgeSet.toFinset,
          edgeWeight e * ∏ v ∈ e.toFinset, x v) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {R : Type v} [CommSemiring R]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v : V},
      v ∈ S → ∀ (edgeWeight : Sym2 V → R) (x : V → R),
        complementaryMatchingSum G S edgeWeight x =
          x v * complementaryMatchingSum G (S.erase v) edgeWeight x +
          ∑ w ∈ S.erase v, if G.Adj v w then
            edgeWeight s(v, w) * complementaryMatchingSum G ((S.erase v).erase w) edgeWeight x
          else 0) ∧
  (∀ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (edgeWeight : Sym2 V → ℂ) (x : V → ℂ),
      (∀ v ∈ S, x v ≠ 0) →
        matchingSum G S edgeWeight x =
          (∏ v ∈ S, x v) * complementaryMatchingSum G S edgeWeight (fun v ↦ (x v)⁻¹))

/-- **Multivariate Heilmann–Lieb half-plane theorem**
(Heilmann–Lieb 1972, Theorem 4.6 & Lemma 4.7; Choe–Oxley–Sokal–Wagner 2004, Theorem 10.1).
For any finite simple graph `G` with nonnegative real edge weights and any vertex subset `S` whose
activities `x v` lie in the open right half-plane (`0 < (x v).re` for all `v ∈ S`), the
complementary matching sum on `S`, every one-vertex deletion sum on `S.erase v`, and the
matched-vertex sum `matchingSum` are nonzero, and every one-vertex deletion ratio has strictly
positive real part. -/
def Claim.multivariate_halfPlane : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (edgeWeight : Sym2 V → ℝ), (∀ e ∈ G.edgeSet, 0 ≤ edgeWeight e) →
    ∀ (S : Finset V) (x : V → ℂ), (∀ v ∈ S, 0 < (x v).re) →
      complementaryMatchingSum G S (fun e ↦ (edgeWeight e : ℂ)) x ≠ 0 ∧
      (∀ v ∈ S, complementaryMatchingSum G (S.erase v) (fun e ↦ (edgeWeight e : ℂ)) x ≠ 0) ∧
      (∀ v ∈ S, 0 < (complementaryMatchingSum G S (fun e ↦ (edgeWeight e : ℂ)) x /
        complementaryMatchingSum G (S.erase v) (fun e ↦ (edgeWeight e : ℂ)) x).re) ∧
      matchingSum G S (fun e ↦ (edgeWeight e : ℂ)) x ≠ 0

/-- **Purely imaginary roots of the univariate monomer–dimer matching polynomial**
(Heilmann–Lieb 1972, Theorem 4.6).
Evaluating `monomerMatchingPolynomial G S edgeWeight` at `z : ℂ` recovers
`complementaryMatchingSum` at constant activity `z`, and for nonnegative real edge weights every
complex root `z` of `monomerMatchingPolynomial G S edgeWeight` satisfies `z.re = 0`. -/
def Claim.monomer_polynomial_eval_and_imaginary_roots : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (edgeWeight : Sym2 V → ℝ),
      (∀ z : ℂ, (monomerMatchingPolynomial G S edgeWeight).eval z =
        complementaryMatchingSum G S (fun e ↦ (edgeWeight e : ℂ)) (fun _ ↦ z)) ∧
      ((∀ e ∈ G.edgeSet, 0 ≤ edgeWeight e) →
        ∀ {z : ℂ}, (monomerMatchingPolynomial G S edgeWeight).IsRoot z → z.re = 0)

end TruthMines.Combinatorics.MatchingPolynomials
