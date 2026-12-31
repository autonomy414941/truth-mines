# Gentzen's Cut-Elimination Theorem (`Hauptsatz`), Subformula Property, Herbrand's Theorem, and Gödel–Gentzen Cut-Free Completeness

A reusable Lean 4 formalization of **Gentzen's Cut-Elimination Theorem (`Hauptsatz`)** for full first-order classical logic with equality (`G3c=`), **Purely Syntactic Consistency**, the **Subformula Property**, **Herbrand's Theorem** (prenex universal and existential forms, with equality), and the **Gödel–Gentzen Cut-Free Completeness Theorem** for arbitrary-cardinality first-order languages directly over Mathlib v4.35.0's `FirstOrder.Language`.

## Main Theorems

- **Sequent calculus `G3c=` with height-preserving structural & inversion rules** (`SequentCalculus.lean`):
  - Height-indexed, Kleene-style cut-free sequent calculus `Derivable h Γ Δ` over Mathlib's `L.Formula α` (`falsum`, `equal`, `rel`, `imp`, `all`) with left-only atomic equality rules (`eqRefl`, `eqReplEqL`, `eqReplEqR`, `eqReplRel`) formulated via Mathlib's `Term.subst` on `Option`-holed term contexts (`substHole`), plus cut-allowing provability `ProvableWithCut Γ Δ`.
  - Height-preserving monotonicity (`derivable_mono_height`), unified weakening/exchange/contraction (`derivable_weak`), arbitrary cross-type term substitution with alpha-renaming (`derivable_subst`, `derivable_relabel`), height-preserving inversion lemmas (`impL_inv`, `impR_inv`, `allR_inv`), and semantic soundness (`soundness_withCut`, `soundness`).
- **Gentzen's Hauptsatz (Cut-Elimination Theorem)** (`cut_admissible`, `cut_elimination`, `provable_iff_provableWithCut` in `CutElimination.lean`):
  - For any first-order language `L : Language.{u, v}` and any `[Infinite α]`, the cut rule is admissible in `G3c=` (`Derivable h₁ Γ (φ :: Δ) → Derivable h₂ (φ :: Γ) Δ → Provable Γ Δ`) and every derivation in `ProvableWithCut Γ Δ` converts into a cut-free derivation `Provable Γ Δ`, proved by lexicographic strong induction on `(formulaSize φ, h₁ + h₂)`.
  - Derived rules and equality axioms: general identity (`ax_general`, `ax_general_mem`), modus ponens (`modus_ponens`), reflexivity, symmetry, transitivity, function congruence, and relation congruence (`provable_eq_refl`, `provable_eq_symm`, `provable_eq_trans`, `provable_eq_func`, `provable_eq_rel`).
- **Purely Syntactic Consistency** (`not_derivable_empty`, `not_provable_empty`, `not_provableWithCut_empty` in `CutElimination.lean`):
  - The empty sequent `⇒` is unprovable in `G3c=` (both cut-free and with cut), proved purely syntactically from `cut_elimination` and an atomic-equality antecedent invariant without invoking any semantic model.
- **Subformula Property** (`subformula_property_G3cEq`, `provableWithCut_subformula_property`, `subformula_property_noEq` in `CutElimination.lean`):
  - In full `G3c=` with equality, every non-atomic formula occurring anywhere in a cut-free derivation of `Γ ⇒ Δ` is a subformula instance of `Γ ∪ Δ` (every formula in the derivation lies in `SubformulaOfSequent Γ Δ ∨ IsAtomic`).
  - In equality-free cut-free derivations (`DerivableNoEq`), *every* formula (atomic or compound) occurring anywhere in the derivation is a subformula instance of `Γ ∪ Δ` (Gentzen's classical Subformula Property).
- **Herbrand's Theorem (Prenex Universal and Existential Forms, with Equality)** (`herbrand_theorem_universal_list`, `herbrand_theorem_universal`, `herbrand_theorem_existential`, `herbrand_theorem_existential_realize` in `CompletenessAndHerbrand.lean`):
  - *Universal form*: if `ProvableWithCut Γ Δ` holds for universal prenex formulas `Γ` (in particular `[ψ.alls]` for quantifier-free `ψ : L.BoundedFormula α n`) and quantifier-free `Δ`, then finitely many term instantiations of the quantifier-free matrices already derive `Δ` purely quantifier-free (`QFProvable`, zero quantifier rules) and are semantically valid.
  - *Existential form*: if `ProvableWithCut [] [ψ.exs]` holds for quantifier-free `ψ : L.BoundedFormula α n`, then there exist finitely many `n`-tuples of terms `ts : List (Fin n → L.Term α)` whose finite disjunction `(ts.map (instTerms ψ)).foldr (· ⊔ ·) ⊥` is quantifier-free provable (`QFProvable`) and valid in every nonempty `L`-structure.
- **Gödel–Gentzen Cut-Free Completeness Theorem** (`completeness_cutFree`, `provable_iff_valid`, `provableWithCut_iff_valid` in `CompletenessAndHerbrand.lean`):
  - For any first-order language `L : Language.{u, v}` (of arbitrary cardinality and universe level) and any `[Infinite α]`, every semantically valid sequent `Γ ⇒ Δ` is cut-free provable in `G3c=`, proved via an ω-stage Henkin witness variable tower (`HenkinVar L α`), syntactic Henkin conservativity (`henkin_conservative`), Zorn maximalization, and a quotient term model on `L.Term`.

## Mathlib v4.35.0 Reuse and Gap Notes

This package builds directly on Mathlib v4.35.0's `Mathlib.ModelTheory` library with zero duplication of first-order syntax or semantics:

- `Mathlib.ModelTheory.Syntax` (`FirstOrder.Language`, `L.Term`, `L.BoundedFormula`, `L.Formula`, `L.Sentence`, `Term.relabel`, `Term.subst`, `Term.varFinset`, `Term.varFinsetLeft`, `Term.equal`, `Relations.formula`, `BoundedFormula.freeVarFinset`, `BoundedFormula.subst`, `BoundedFormula.relabel`, `BoundedFormula.alls`, `BoundedFormula.exs`, `Formula.relabel`).
- `Mathlib.ModelTheory.Semantics` (`L.Structure`, `Structure.funMap`, `Structure.RelMap`, `Term.realize`, `BoundedFormula.Realize`, `Formula.Realize`, `Formula.realize_imp`, `Formula.realize_sup`, `Formula.realize_relabel`).
- `Mathlib.ModelTheory.Complexity` (`BoundedFormula.IsAtomic`, `BoundedFormula.IsQF`, `BoundedFormula.IsUniversal`, `BoundedFormula.not_all_isQF`).
- `Mathlib.Logic.Relation` (`Relation.ReflTransGen`), `Mathlib.Order.Zorn` (`zorn_subset_nonempty`), and `Mathlib.Data.Set.Finite.{Basic,Lattice}`.

Mathlib v4.35.0 has no syntactic proof system (sequent calculus, natural deduction, or Hilbert system), no cut-elimination theorem, no subformula property, no Herbrand's theorem, and no syntactic completeness theorem (its `Mathlib.ModelTheory.Satisfiability` establishes compactness semantically via ultraproducts). `TruthMines/Core/Logic/` previously contained no modules.

## Modules

| Module | Contents |
|---|---|
| `SequentCalculus.lean` | Syntactic helpers over Mathlib's `FirstOrder.Language` (`termOfFin0`, `substHole`, `freeVarSet`, `formulaSize`, `instTerm`), height-indexed cut-free `G3c=` (`Derivable`), `Provable`, `ProvableWithCut`, height-preserving structural rules (`derivable_mono_height`, `derivable_subst`, `derivable_relabel`, `derivable_weak`), height-preserving inversion lemmas (`impL_inv`, `impR_inv`, `allR_inv`), and soundness (`soundness_withCut`, `soundness`). |
| `CutElimination.lean` | Gentzen's Hauptsatz (`cut_admissible`, `cut_elimination`, `provable_iff_provableWithCut`), derived identity/modus ponens/equality congruence theorems (`ax_general`, `modus_ponens`, `provable_eq_refl`, `provable_eq_symm`, `provable_eq_trans`, `provable_eq_func`, `provable_eq_rel`), purely syntactic consistency (`not_derivable_empty`, `not_provable_empty`, `not_provableWithCut_empty`), and subformula properties for both `G3c=` (`DerivableIn`, `subformula_property_G3cEq`, `provableWithCut_subformula_property`) and equality-free `G3c` (`DerivableNoEq`, `DerivableNoEqIn`, `subformula_property_noEq`). |
| `CompletenessAndHerbrand.lean` | Quantifier-free calculus `DerivableQF`/`QFProvable` with `impL_inv_QF`, `instTerms`, `IsUniversalInstance`, `herbrand_extract`, `herbrand_theorem_universal_list`, `herbrand_theorem_universal`, `herbrand_theorem_existential`, `herbrand_theorem_existential_realize`, ω-stage Henkin tower `HenkinVar`, `henkin_conservative`, Zorn maximalization, quotient term model, and Gödel–Gentzen cut-free completeness (`completeness_cutFree`, `provable_iff_valid`, `provableWithCut_iff_valid`). |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `Derivable`, `Provable`, `ProvableWithCut` | `SequentCalculus` | Gentzen 1935; Kleene 1952; Negri & von Plato Ch. 6 §6.5 | Height-indexed cut-free `G3c=` and cut-allowing sequent calculi for FOL with equality. |
| `derivable_weak`, `derivable_subst`, `impL_inv`, `impR_inv`, `allR_inv` | `SequentCalculus` | Negri & von Plato Ch. 3 & Ch. 6 §6.5 | Height-preserving weakening/exchange/contraction, substitution, and logical inversion rules. |
| `soundness_withCut`, `soundness` | `SequentCalculus` | Takeuti Ch. 1 §2 | Semantic soundness of `G3c=` with and without cut over Mathlib's `Formula.Realize`. |
| `cut_admissible`, `cut_elimination`, `provable_iff_provableWithCut` | `CutElimination` | Gentzen 1935; Negri & von Plato Ch. 6 Thm. 6.5.1; Troelstra & Schwichtenberg Ch. 4 | Gentzen's Hauptsatz (Cut-Elimination Theorem) for first-order classical logic with equality. |
| `not_provable_empty`, `not_provableWithCut_empty` | `CutElimination` | Gentzen 1935; Takeuti Ch. 1 §5 | Purely syntactic consistency of `G3c=` without invoking any model. |
| `subformula_property_G3cEq`, `subformula_property_noEq` | `CutElimination` | Gentzen 1935; Negri & von Plato Ch. 6 §6.5 | Subformula property for `G3c=` (non-atomic formulas) and equality-free `G3c` (all formulas). |
| `herbrand_theorem_universal`, `herbrand_theorem_existential` | `CompletenessAndHerbrand` | Herbrand 1930; Takeuti Ch. 1 §4; Buss Ch. I §2.5 | Herbrand's Theorem (universal and existential prenex forms, with equality) extracting finite QF-provable Herbrand instances/disjunctions. |
| `completeness_cutFree`, `provable_iff_valid` | `CompletenessAndHerbrand` | Gödel 1930; Henkin 1949; Takeuti Ch. 1 §8 | Gödel–Gentzen Cut-Free Completeness Theorem for arbitrary-cardinality first-order languages with equality. |

## References

- G. Gentzen, *Untersuchungen über das logische Schließen I–II*, Mathematische Zeitschrift **39** (1935), 176–210, 405–431.
- J. Herbrand, *Recherches sur la théorie de la démonstration*, Ph.D. thesis, Université de Paris (1930).
- K. Gödel, *Die Vollständigkeit der Axiome des logischen Funktionenkalküls*, Monatshefte für Mathematik und Physik **37** (1930), 349–360.
- L. Henkin, *The completeness of the first-order functional calculus*, Journal of Symbolic Logic **14** (1949), 159–166.
- S. C. Kleene, *Introduction to Metamathematics* (North-Holland, 1952), Ch. XV.
- G. Takeuti, *Proof Theory* (2nd ed., North-Holland, 1987), Ch. 1 §§2, 4, 5, 8.
- S. R. Buss, *An Introduction to Proof Theory*, in *Handbook of Proof Theory* (Elsevier, 1998), Ch. I §2.5.
- A. S. Troelstra & H. Schwichtenberg, *Basic Proof Theory* (2nd ed., Cambridge University Press, 2000), Ch. 3–4.
- S. Negri & J. von Plato, *Structural Proof Theory* (Cambridge University Press, 2001), Ch. 6 §6.5, Theorem 6.5.1.

## License

All files in this directory are licensed under the MIT License (`SPDX-License-Identifier: MIT`), with zero Apache-2.0 `TruthMines/Core/` imports (all external imports are standard Mathlib modules).
