# Kripke Completeness, Filtrations, Finite Model Property, and Gödel–Löb Provability Logic (`GL`)

A self-contained, pure-MIT Lean 4 formalization of the Kripke semantics, canonical model completeness theory, general filtration method, Finite Model Property (FMP) with exponential size bounds, Löb frame correspondence, and **Segerberg's Completeness Theorem for Gödel–Löb provability logic `GL`**.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `SyntaxAndKripke.lean` | Propositional modal syntax (`ModalFormula`), Kripke frames/models and satisfaction (`KripkeFrame`, `KripkeModel`, `Satisfies`), validity and local semantic consequence (`ValidInModel`, `ValidInFrame`, `ValidOnClass`, `SemConseq`), frame isomorphism invariance, normal modal Hilbert systems (`Provable`, `ProvableFrom`), Deduction Theorem (`deduction_theorem`), finitary compactness (`provableFrom_exists_list`), standard logics (`K`, `T`, `K4`, `S4`, `S5`, `GL`), derivation of axiom `4` in `GL` (`provable_GL_four`), and strong/weak soundness theorems. |
| `CanonicalModel.lean` | Consistency (`Consistent`), maximal consistent sets (`MCS`) and syntactic closure properties, Lindenbaum's Extension Lemma via Zorn's Lemma (`exists_mcs_superset`) for arbitrary atom types `α : Type u`, canonical frame and model (`canonicalFrame`, `canonicalModel`), Existence Lemma (`exists_canonical_succ`), Truth Lemma (`mem_iff_satisfies_canonical`), canonical correspondence for `T`, `4`, `B`, `5`, and `S5`, and strong/weak Kripke completeness for `K`, `T`, `K4`, `S4`, and `S5`. |
| `FiltrationAndGL.lean` | Finite subformula closure (`subformulas`, `IsSubformulaClosed`), general filtration construction (`FiltrationWorld`, `filtrationModel`, `IsFiltrationRelation`), quotient cardinality bound `Nat.card (FiltrationWorld M Φ) ≤ 2 ^ Φ.card` (`card_filtrationWorld_le`), general Filtration Lemma (`filtration_lemma`), smallest/transitive/equivalence filtrations yielding the Finite Model Property and `≤ 2 ^ (subformulas φ).card` countermodel bounds for `K`, `T`, `K4`, `S4`, `S5`, the Löb Frame Correspondence Theorem (`lob_frame_correspondence`), and Segerberg's Completeness Theorem and FMP for `GL` (`completeness_GL_finite`, `completeness_GL_converseWellFounded`, `exists_finite_countermodel_GL`). |

## Main Theorems

- **Deduction Theorem & Compactness** (`SyntaxAndKripke.lean`):
  - `deduction_theorem`: `ProvableFrom Λ (insert φ Γ) ψ ↔ ProvableFrom Λ Γ (φ.imp ψ)`.
  - `provableFrom_exists_list`: every local derivation uses finitely many premises.
  - `provable_GL_four`: `Provable LogicGL (φ.box.imp φ.box.box)`.
- **Soundness** (`SyntaxAndKripke.lean`):
  - `strong_soundness_K`, `strong_soundness_T`, `strong_soundness_K4`, `strong_soundness_S4`, `strong_soundness_S5`, `strong_soundness_GL` (on transitive conversely well-founded frames `TransConvWFFrames`), and `strong_soundness_GL_finite` (on finite irreflexive transitive frames `FiniteIrreflTransFrames`), together with their weak validity corollaries `soundness_*`.
- **Lindenbaum, Canonical Model, and Strong Completeness** (`CanonicalModel.lean`):
  - `exists_mcs_superset`: every `Λ`-consistent set extends to a `Λ`-maximal consistent set (via Zorn's Lemma, for arbitrary `α : Type u`).
  - `exists_canonical_succ` and `mem_iff_satisfies_canonical`: Canonical Existence and Truth Lemmas.
  - `canonicalFrame_refl_of_T`, `canonicalFrame_trans_of_4`, `canonicalFrame_symm_of_B`, `canonicalFrame_eucl_of_5`, `canonicalFrame_equiv_of_S5`.
  - `strong_completeness_K`, `strong_completeness_T`, `strong_completeness_K4`, `strong_completeness_S4`, `strong_completeness_S5` (and iff equivalences `provableFrom_*_iff_semConseq`, `completeness_*`).
- **Filtration Lemma and Finite Model Property** (`FiltrationAndGL.lean`):
  - `card_filtrationWorld_le`: `Nat.card (FiltrationWorld M Φ) ≤ 2 ^ Φ.card`.
  - `filtration_lemma`: truth preservation across any filtration relation for all formulas in a subformula-closed finite set `Φ`.
  - `fmp_K`, `fmp_T`, `fmp_K4`, `fmp_S4`, `fmp_S5`: equivalence between provability and validity on finite frames of the corresponding class (in any universe `v`).
  - `exists_finite_countermodel_K`, `exists_finite_countermodel_T`, `exists_finite_countermodel_K4`, `exists_finite_countermodel_S4`, `exists_finite_countermodel_S5`, `exists_finite_countermodel_GL`: every unprovable formula `φ` fails in a finite frame of the corresponding class with `Nat.card F.W ≤ 2 ^ (subformulas φ).card`.
- **Löb Frame Correspondence** (`FiltrationAndGL.lean`):
  - `lob_frame_correspondence_atom`, `lob_frame_correspondence`: a Kripke frame validates `□(□p → p) → □p` if and only if its accessibility relation is transitive and conversely well-founded (`IsTransConvWFFrame F`).
- **Segerberg's Completeness Theorem for `GL`** (`FiltrationAndGL.lean`):
  - `exists_gl_succ`, `gl_truth_lemma`: irreflexive transitive `GL`-filtration on `GL`-maximal consistent sets.
  - `completeness_GL_finite`: `Provable LogicGL φ ↔ ValidOnClass FiniteIrreflTransFrames φ`.
  - `completeness_GL_converseWellFounded`: `Provable LogicGL φ ↔ ValidOnClass TransConvWFFrames φ`.
  - *Remark on compactness*: `GL` satisfies **strong** soundness (`strong_soundness_GL` / `strong_soundness_GL_finite`), but only **weak** completeness holds—semantic compactness fails for `GL` on conversely well-founded frames (Boolos Ch. 5, p. 80).

## Mathlib / `TruthMines.Core` Gap

Mathlib (v4.35.0) contains first-order model theory (`Mathlib.ModelTheory`) but does not formalize propositional modal logic, Kripke frames and models, canonical modal models, filtrations, or Gödel–Löb provability logic. Prior to this package, `TruthMines/Core/Logic/` contained only `GentzenCutElimination/` (first-order cut-elimination and Herbrand's theorem). This package fills that gap with a universe-polymorphic, pure-MIT foundation for modal logic and provability logic.

## References

- K. Segerberg, *An Essay in Classical Modal Logic*, Filosofiska Studier 13, Uppsala University, 1971, Vol. 2, Ch. II–III (completeness and FMP for `GL`).
- G. Boolos, *The Logic of Provability*, Cambridge University Press, 1993: Ch. 1 (Hilbert system `GL`, derivation of axiom `4`), Ch. 4 (pp. 57–70, Löb frame correspondence Thm 10), and Ch. 5 (pp. 71–82, Segerberg's finite-model completeness theorem and failure of compactness for `GL`).
- P. Blackburn, M. de Rijke, and Y. Venema, *Modal Logic*, Cambridge University Press, 2001: Ch. 2 (§2.3 Thm 2.39, Filtration Lemma & FMP), Ch. 4 (§4.2 Lemma 4.17 Lindenbaum, Lemma 4.20 Existence, Lemma 4.21 Truth Lemma, Thm 4.22 canonical completeness; §4.3 Thm 4.27–4.32 canonical correspondence for `T`, `4`, `B`, `5`, `S5`; §4.5 Thm 4.53 FMP bounds).
- A. Chagrov and M. Zakharyaschev, *Modal Logic*, Oxford University Press, 1997, Ch. 3 and Ch. 5 (Thm 5.14–5.23, canonical models and filtrations).
