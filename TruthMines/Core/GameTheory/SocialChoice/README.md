# Social Choice Theory (`TruthMines/Core/GameTheory/SocialChoice`)

Machine-checked formalization of the classical foundational theorems of social choice theory in Lean 4: **May's Theorem (1952)**, the **Kirman–Sondermann Ultrafilter Characterization (1972)**, **Arrow's Impossibility Theorem (1951/1963)**, **Sen's Impossibility of a Paretian Liberal (1970)**, the **Muller–Satterthwaite Theorem (1977)**, and the **Gibbard–Satterthwaite Theorem (1973/1975)**.

## Preference convention

Consistent with `LinearOrder` and `TruthMines.Core.GameTheory.StableMatching`, higher alternatives are more preferred: `r.lt a b` means "`b` is strictly preferred to `a`", and `r.le a b` means "`b` is weakly preferred to `a`".

## Module overview

| Module | Contents |
| --- | --- |
| `BasicAndMay.lean` | Extensional `StrictRanking` and `WeakRanking` orders (with bridges to Mathlib `LinearOrder` / `IsStrictTotalOrder` and existence via `WellOrderingRel`), preference profiles, SWF/SCF types, standard social choice axioms, and **May's Theorem (1952)** (weak ballots, strict ballots, odd-electorate strict corollary, and two-alternative SWF form). |
| `ArrowAndSen.lean` | **Kirman–Sondermann Ultrafilter Theorem (1972)** constructing a Mathlib `Ultrafilter V` of decisive coalitions over arbitrary electorates `V`, **Arrow's Impossibility Theorem (1951/1963)** via `Ultrafilter.eq_pure_of_finite` (strict SWFs, weak social orders, and full weak-preference domains), and **Sen's Impossibility of a Paretian Liberal (1970)** (acyclic social preference relations, maximal-element lemma, and SWF corollaries). |
| `GibbardSatterthwaite.lean` | Equivalence between strategy-proofness and strong (Maskin) monotonicity on full strict-preference domains (Muller–Satterthwaite 1977, Prop. 1), **Muller–Satterthwaite Theorem (1977)** by reduction to `arrow_impossibility` on `Set.range f`, and **Gibbard–Satterthwaite Theorem (1973/1975)** with full range-dictatorial and dictatorial characterizations. |

## Key public declarations

| Declaration | Module | Statement / Role |
| --- | --- | --- |
| `StrictRanking`, `WeakRanking` | `BasicAndMay` | Extensional strict total rankings and complete transitive weak rankings (total preorders), with `ofLinearOrder`, `toLinearOrder`, `pushTop`, `liftSubset`, `pushBottom`, and `toWeakRanking`. |
| `Profile`, `WeakProfile`, `SWF`, `WeakSWF`, `FullWeakSWF`, `SCF` | `BasicAndMay` | Preference profiles, social welfare functions, and social choice functions. |
| `mays_theorem` | `BasicAndMay` | May (1952): anonymity, neutrality, and positive responsiveness characterize `simpleMajority` on `(V → Ordering) → Ordering`. |
| `mays_theorem_strict`, `mays_theorem_odd`, `mays_theorem_two_alternatives` | `BasicAndMay` | Strict-ballot May theorem, odd-electorate strict corollary (`(V → Bool) → Bool`), and two-alternative SWF characterization (`Fintype.card A = 2`). |
| `WeakSWF.decisiveUltrafilter`, `kirman_sondermann_ultrafilter` | `ArrowAndSen` | Kirman–Sondermann (1972): decisive coalitions of any Weak Pareto, strictly IIA `WeakSWF V A` (`|A| ≥ 3`) form a unique Mathlib `Ultrafilter V`. |
| `arrow_impossibility_weakSWF`, `arrow_impossibility`, `arrow_impossibility_of_card` | `ArrowAndSen` | Arrow (1951/1963): for finite `V` and `|A| ≥ 3`, every Weak Pareto, IIA SWF has a unique dictator. |
| `arrow_impossibility_fullWeak`, `arrow_impossibility_fullWeak_of_card` | `ArrowAndSen` | Arrow (1951/1963) on the original full weak-preference domain `FullWeakSWF V A` allowing individual and social indifference. |
| `exists_maximal_of_acyclic` | `ArrowAndSen` | Sen (1970, Lemma 1): every acyclic strict relation on a finite nonempty set admits a maximal (undominated) element. |
| `sen_impossibility_paretian_liberal`, `sen_impossibility_weakSWF`, `sen_impossibility_swf` | `ArrowAndSen` | Sen (1970, Theorem I): no acyclic social preference relation (hence no SWF) satisfies both Weak Pareto and Minimal Liberalism. |
| `strategyProof_iff_strongMonotone` | `GibbardSatterthwaite` | Muller–Satterthwaite (1977, Prop. 1): equivalence of strategy-proofness and strong (Maskin) monotonicity on finite electorates. |
| `muller_satterthwaite_range`, `muller_satterthwaite`, `muller_satterthwaite_of_card` | `GibbardSatterthwaite` | Muller–Satterthwaite (1977): strong monotonicity with range size `≥ 3` (or surjective onto `|A| ≥ 3`) implies a unique (range-)dictator. |
| `gibbard_satterthwaite_range`, `gibbard_satterthwaite`, `gibbard_satterthwaite_of_card` | `GibbardSatterthwaite` | Gibbard (1973) / Satterthwaite (1975): strategy-proofness with range size `≥ 3` (or surjective onto `|A| ≥ 3`) implies a unique (range-)dictator. |
| `strategyProof_iff_rangeDictatorial`, `strategyProof_iff_dictatorial` | `GibbardSatterthwaite` | Full characterization of strategy-proof SCFs with range size `≥ 3`. |

## Mathlib and `TruthMines/Core` reuse and gap

- **Mathlib reuse:** Directly reuses `Ultrafilter`, `Ultrafilter.ofComplNotMemIff`, `Ultrafilter.eq_pure_of_finite`, `Ultrafilter.pure_injective`, `Relation.TransGen`, `IsStrictTotalOrder`, `linearOrderOfSTO`, `exists_wellFoundedLT`, `Equiv.Perm`, `Fintype.two_lt_card_iff`, `Fintype.ofFinite`, and `Finset` cardinality APIs without duplicating ultrafilter or order-theoretic infrastructure.
- **Gap filled:** Neither Mathlib nor existing `TruthMines/Core/` modules formalize social choice theory (May's theorem, Arrow's impossibility theorem, Kirman–Sondermann ultrafilter characterization, Sen's Paretian liberal theorem, Muller–Satterthwaite, or Gibbard–Satterthwaite). Existing `TruthMines/Core/GameTheory/` packages (`AdditiveEFX/`, `NashEquilibrium/`, `StableMatching/`, and `ShapleyNetworkDesign.lean`) and `TruthMines/GameTheory/CooperativeGames/` cover unrelated topics.

## License

All files in this package are released under the MIT license (`SPDX-License-Identifier: MIT`), with zero Apache-2.0 `TruthMines/Core/` imports (all external imports are standard Mathlib modules).

## References

- K. J. Arrow, *Social Choice and Individual Values*, Cowles Commission Monograph 12, Wiley (1951); 2nd ed., Yale University Press (1963).
- K. O. May, *A set of independent necessary and sufficient conditions for simple majority decision*, Econometrica 20(4) (1952), 680–684.
- A. K. Sen, *The impossibility of a Paretian liberal*, J. Political Economy 78(1) (1970), 152–157.
- A. P. Kirman and D. Sondermann, *Arrow's theorem, many agents, and invisible dictators*, J. Econom. Theory 5(2) (1972), 267–277.
- A. Gibbard, *Manipulation of voting schemes: a general result*, Econometrica 41(4) (1973), 587–601.
- M. A. Satterthwaite, *Strategy-proofness and Arrow's conditions: existence and correspondence theorems for voting procedures and social welfare functions*, J. Econom. Theory 10(2) (1975), 187–217.
- E. Muller and M. A. Satterthwaite, *The equivalence of strong positive association and strategy-proofness*, J. Econom. Theory 14(2) (1977), 412–418.
- A. Mas-Colell, M. D. Whinston, and J. R. Green, *Microeconomic Theory*, Oxford University Press (1995), Chapter 21.
- N. Nisan, T. Roughgarden, É. Tardos, and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press (2007), Chapter 9.
