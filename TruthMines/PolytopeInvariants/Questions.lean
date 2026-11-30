import TruthMines.Frontier
import TruthMines.PolytopeInvariants.FreeSumRank

/-!
# Named Questions for Centered Polytope Invariants (`arXiv:2611.36446v1`, Question 3.13)

Registers the positive resolution of Question 3.13 from Zhuang He, *Toric Fano pairs with
relatively large sum of Picard ranks*, `arXiv:2611.36446v1` (26 Nov 2026):

The free-sum rank `freeSumRank : CenteredPolytope d → ℕ` is a nontrivial linear-isomorphism
invariant on full-dimensional centered convex polytopes satisfying:
1. `freeSumRank (freeSum P Q) = freeSumRank P + freeSumRank Q`;
2. `freeSumRank (cartProd P Q) = 1` unless `dim P = dim Q = 1` (and `= 2` on `I₁ × I₁`);
3. `freeSumRank (freeJoin P Q) = 1`;
4. Surjectivity onto `ℕ_{≥ 1}` (`freeSumRank (crossPolytope d) = d`) and distinctness from both
   Picard rank `ρ` and facet complexity `ρ'` (on the reflexive 2D pentagon `pentagonPoly`,
   `verts.card = 5`, so `|V| - 2 = 3`, while `freeSumRank = 1`).
-/

set_option autoImplicit false

namespace TruthMines.PolytopeInvariants

/-- **Zhuang He Question 3.13 (`arXiv:2611.36446v1`)**:
There exists a linear-isomorphism-invariant numerical invariant `f : ∀ {d}, CenteredPolytope d → ℕ`
on positive-dimensional centered convex polytopes (represented by their strictly exposed extreme
vertex sets) that is additive under free sums, equals `1` on Cartesian products `P × Q` whenever
`¬ (dim P = 1 ∧ dim Q = 1)` (and `2` on `I₁ × I₁`), equals `1` on all free joins `P * Q`, attains
every positive integer value `d ≥ 1`, and evaluates to `1` on the 5-vertex centered pentagon
`pentagonPoly` (whose vertex count is `5`, mathematically separating `f` from `|V| - 2 = 3`). -/
@[open_question, search_keys "2611.36446" "Question 3.13" "free sum" "free join" "facet complexity"]
def HeQuestion3_13 : Prop :=
  ∃ f : ∀ {d : ℕ}, CenteredPolytope d → ℕ,
    (∀ {d d' : ℕ} (P : CenteredPolytope d) (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d' → ℝ)),
      f (P.mapLinearEquiv e) = f P) ∧
    (∀ {d e : ℕ}, 1 ≤ d → 1 ≤ e → ∀ (P : CenteredPolytope d) (Q : CenteredPolytope e),
      f (freeSum P Q) = f P + f Q) ∧
    (∀ {d e : ℕ}, 1 ≤ d → 1 ≤ e → ¬ (d = 1 ∧ e = 1) →
      ∀ (P : CenteredPolytope d) (Q : CenteredPolytope e),
        f (cartProd P Q) = 1) ∧
    (f (cartProd unitIntervalPoly unitIntervalPoly) = 2) ∧
    (∀ {d e : ℕ} (P : CenteredPolytope d) (Q : CenteredPolytope e),
      f (freeJoin P Q) = 1) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ P : CenteredPolytope d, f P = d) ∧
    (pentagonPoly.verts.card = 5 ∧ f pentagonPoly = 1)

theorem heQuestion3_13_proved : HeQuestion3_13 :=
  ⟨fun P => freeSumRank P,
   fun P e => freeSumRank_mapLinearEquiv P e,
   fun hd he P Q => freeSumRank_freeSum hd he P Q,
   fun hd he hne P Q => freeSumRank_cartProd hd he hne P Q,
   freeSumRank_cartProd_unitInterval,
   fun P Q => freeSumRank_freeJoin P Q,
   fun d hd => ⟨crossPolytope d hd, freeSumRank_crossPolytope d hd⟩,
   ⟨pentagonPoly_card, freeSumRank_pentagon⟩⟩

end TruthMines.PolytopeInvariants
