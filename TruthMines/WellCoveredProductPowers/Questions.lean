import TruthMines.Frontier
import TruthMines.WellCoveredProductPowers.QuestionOneOne

/-!
# Named Questions and Frontier for Heterogeneous Well-Covered Product Powers

This module registers for `#frontier` our settled advances and strict un-weakened reduction on
**Question 1.1** of Haobo Ma, Thanh Vu, and Wenlin Zhang, *Well-Covered Powers: Cartesian Products
and Cayley Graphs* (`arXiv:2611.03956v1`, November 2026), together with formalizations of
Hartnell–Rall factor inheritance (2013) and Ma–Vu–Zhang's arbitrary-diameter construction
(Theorem 2.11 and Corollary 2.13, answering Pham–Vu `arXiv:2610.09300`):

* `HartnellRallWellCoveredBoxProdFactor` (**settled**): if `G □ H` is well-covered, then `G` is
  well-covered or `H` is well-covered (Hartnell and Rall 2013, Theorem 2).
* `PenultimatePowerBoxProdSpectrumAndFactor` (**settled**): for connected nontrivial finite graphs
  `G` and `H` of diameters `DG, DH ≥ 1`, maximal independent set sizes in `(G □ H)^(DG + DH - 1)`
  are precisely `{min(|IA|, |JB|) : IA ∈ MIS(G^(DG - 1)), JB ∈ MIS(H^(DH - 1))}`, so
  well-coveredness of `(G □ H)^(DG + DH - 1)` forces `G^(DG - 1)` or `H^(DH - 1)` to be
  well-covered.
* `MaVuZhangQuestionOneOneTriangleFreeAndDiameterFive` (**settled**): Ma–Vu–Zhang Question 1.1
  holds unconditionally whenever both factors are triangle-free (of arbitrary diameter) or whenever
  `graphDiam (G □ H) ≤ 5`.
* `UnboundedDiameterWcpAndQuestionOneOneReduction` (**settled**): formalizes Ma–Vu–Zhang
  Corollary 2.13 constructing connected finite graphs of every diameter `D ≥ 1` with the
  well-covered powers property (answering Pham and Vu's `arXiv:2610.09300` diameter-three
  question), and proves `MaVuZhangQuestionOneOne ↔ ReducedHeterogeneousWcpQuestion`.
* `MaVuZhangQuestionOneOneGeneral` (**open**): the remaining general heterogeneous case
  (`graphDiam (G □ H) ≥ 6`, self-centered non-complete factors, not both triangle-free).
-/

set_option autoImplicit false

namespace TruthMines.WellCoveredProductPowers

open TruthMines.WellCoveredCartesianSquares

/-! ## Settled questions -/

/-- **Hartnell–Rall Factor Theorem for Well-Covered Cartesian Products**:
For any two finite simple graphs `G` and `H`, if `G □ H` is well-covered, then at least one of `G`
or `H` is well-covered (Hartnell and Rall, *Electron. J. Combin.* 20(2), Paper P21, 2013,
Theorem 2, answering Topp and Volkmann's 1992 question). -/
@[open_question, search_keys "well-covered Cartesian product" "Hartnell Rall Theorem 2" "Topp Volkmann well-covered" "Cartesian product non well-covered graphs"]
def HartnellRallWellCoveredBoxProdFactor : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    IsWellCovered (G □ H) → IsWellCovered G ∨ IsWellCovered H

/-- Proof of `HartnellRallWellCoveredBoxProdFactor`. -/
theorem hartnellRallWellCoveredBoxProdFactor_proved :
    HartnellRallWellCoveredBoxProdFactor :=
  fun _ _ _ _ _ _ hwc => isWellCovered_or_of_isWellCovered_boxProd hwc

/-- **Penultimate-Power Exact Spectrum and Factor Theorem for Cartesian Products**:
For any two connected nontrivial finite simple graphs `G` and `H` of diameters
`DG = graphDiam G` and `DH = graphDiam H`, the maximal independent set cardinalities of
`(G □ H)^(DG + DH - 1)` are exactly `min IA.card JB.card` as `IA` and `JB` range over maximal
independent sets of `G^(DG - 1)` and `H^(DH - 1)`; in particular, if `(G □ H)^(DG + DH - 1)` is
well-covered, then at least one of `G^(DG - 1)` or `H^(DH - 1)` is well-covered. -/
@[open_question, search_keys "penultimate power well-covered" "Cartesian product distance power spectrum" "well-covered powers property" "arXiv:2611.03956"]
def PenultimatePowerBoxProdSpectrumAndFactor : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected →
    (∀ k : ℕ,
      (∃ S : Finset (V × W),
        MaxIndepIn (distancePower (G □ H) (graphDiam G + graphDiam H - 1)) Finset.univ S ∧
          S.card = k) ↔
      (∃ (IA : Finset V) (JB : Finset W),
        MaxIndepIn (distancePower G (graphDiam G - 1)) Finset.univ IA ∧
          MaxIndepIn (distancePower H (graphDiam H - 1)) Finset.univ JB ∧
          k = min IA.card JB.card)) ∧
    (IsWellCovered (distancePower (G □ H) (graphDiam G + graphDiam H - 1)) →
      IsWellCovered (distancePower G (graphDiam G - 1)) ∨
        IsWellCovered (distancePower H (graphDiam H - 1)))

/-- Proof of `PenultimatePowerBoxProdSpectrumAndFactor`. -/
theorem penultimatePowerBoxProdSpectrumAndFactor_proved :
    PenultimatePowerBoxProdSpectrumAndFactor :=
  fun _ _ _ _ _ _ _ _ hG hH =>
    ⟨penultimatePower_maxIndep_card_iff hG hH, isWellCovered_penultimatePower_or hG hH⟩

/-- **Resolution of Ma–Vu–Zhang Question 1.1 for Triangle-Free Graphs and Diameter at Most Five**:
For any connected nontrivial finite simple graphs `G` and `H` such that `G □ H` has the
well-covered powers property, if either both `G` and `H` are triangle-free (of arbitrary diameter)
or `graphDiam (G □ H) ≤ 5`, then at least one of `G` and `H` has the well-covered powers
property. -/
@[open_question, search_keys "Ma Vu Zhang Question 1.1" "arXiv:2611.03956 Question 1.1" "well-covered powers Cartesian product" "triangle-free well-covered powers"]
def MaVuZhangQuestionOneOneTriangleFreeAndDiameterFive : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected → HasWellCoveredPowers (G □ H) →
    ((G.CliqueFree 3 ∧ H.CliqueFree 3) ∨ graphDiam (G □ H) ≤ 5) →
      HasWellCoveredPowers G ∨ HasWellCoveredPowers H

/-- Proof of `MaVuZhangQuestionOneOneTriangleFreeAndDiameterFive`. -/
theorem maVuZhangQuestionOneOneTriangleFreeAndDiameterFive_proved :
    MaVuZhangQuestionOneOneTriangleFreeAndDiameterFive := by
  intro V W _ _ _ _ G H hG hH hwcp hcond
  rcases hcond with ⟨htfG, htfH⟩ | hd5
  · exact hasWellCoveredPowers_or_of_triangleFree hG hH htfG htfH hwcp
  · exact hasWellCoveredPowers_or_of_diam_boxProd_le_five hG hH hd5 hwcp

/-- **Ma–Vu–Zhang Corollary 2.13 (Arbitrarily Large Diameter `wcp` Graphs) and Un-Weakened
Reduction of Question 1.1**:
Formalizes Ma, Vu, and Zhang (`arXiv:2611.03956v1`, Theorem 2.11 and Corollary 2.13) constructing
for every `D ≥ 1` a connected finite graph of exact diameter `D` having the well-covered powers
property (answering Pham and Vu's `arXiv:2610.09300` diameter-three question), and proves that
`MaVuZhangQuestionOneOne` is logically equivalent (`↔`) to `ReducedHeterogeneousWcpQuestion`. -/
@[open_question, search_keys "Pham Vu diameter three well-covered powers" "arXiv:2610.09300" "arXiv:2611.03956" "well-covered powers arbitrary diameter"]
def UnboundedDiameterWcpAndQuestionOneOneReduction : Prop :=
  (∀ D : ℕ, 1 ≤ D →
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V),
      G.Connected ∧ HasWellCoveredPowers G ∧ graphDiam G = D) ∧
  (MaVuZhangQuestionOneOne ↔ ReducedHeterogeneousWcpQuestion)

/-- Proof of `UnboundedDiameterWcpAndQuestionOneOneReduction`. -/
theorem unboundedDiameterWcpAndQuestionOneOneReduction_proved :
    UnboundedDiameterWcpAndQuestionOneOneReduction :=
  ⟨exists_connected_hasWellCoveredPowers_of_diam, maVuZhangQuestionOneOne_iff_reduced⟩

/-! ## Open next question in the vein -/

/-- **General Heterogeneous Well-Covered Powers Problem (Ma–Vu–Zhang `arXiv:2611.03956`,
Question 1.1)**:
If `G` and `H` are connected nontrivial finite simple graphs and `G □ H` has the well-covered
powers property, must at least one of `G` and `H` also have the well-covered powers property?
By `maVuZhangQuestionOneOne_iff_reduced`, any counterexample must have self-centered factors of
diameters `DG, DH ≥ 2` with `DG + DH ≥ 6`, not both triangle-free, satisfying both first-power and
penultimate-power well-coveredness inheritance and mutual non-isolatability against non-well-covered
partners. -/
@[open_question, search_keys "Ma Vu Zhang Question 1.1" "arXiv:2611.03956" "well-covered powers heterogeneous Cartesian product"]
def MaVuZhangQuestionOneOneGeneral : Prop :=
  MaVuZhangQuestionOneOne

end TruthMines.WellCoveredProductPowers
