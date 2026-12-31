# Myhill's Isomorphism Theorem, Creative and Simple Sets, and the Rice–Shapiro Theorem

This foundation package formalizes the classical structural theory of recursively enumerable
sets, strong reducibilities (`≤₀` and `≤₁`), creative and simple sets, and r.e. index sets
in Lean 4 on top of Mathlib's `Mathlib.Computability` library.

## Scope and Mathlib Reuse

Mathlib (`Mathlib.Computability.{Reduce,RE,PartrecCode,Halting}`) already provides
`ManyOneReducible` (`≤₀`), `OneOneReducible` (`≤₁`), `ManyOneEquiv`, `OneOneEquiv`,
`Equiv.Computable`, `OneOneEquiv.of_equiv`, `REPred`, `ComputablePred`, `Nat.Partrec.Code`
(including `eval`, `evaln`, `curry`, `smn`, `fixed_point`, `fixed_point₂`), and Rice's
theorem (`ComputablePred.rice`, `ComputablePred.rice₂`) for *computable* index sets.

What is missing from Mathlib—and formalized unconditionally in this package without
redefining any of those notions—is:

1. **Myhill's Isomorphism Theorem (1955)** and the Rogers–Young characterization of cylinders
   and padding functions.
2. **Myhill's Theorem (1955)** characterizing creative sets as `≤₀`-complete r.e. sets,
   `≤₁`-complete r.e. sets, and sets recursively isomorphic to the halting set `K`.
3. **Post's Simple Set Theorem (1944)** constructing a simple r.e. set and strictly separating
   non-computable r.e. sets into distinct many-one degrees.
4. **The Rice–Shapiro Theorem (1956)** characterizing *recursively enumerable* extensional
   index sets of partial computable functions, with monotonicity, compactness, and concrete
   non-r.e. index set applications (`Tot`, `¬ Tot`, `Empty`, `Fin`, `Inf`).

## Modules

| Module | Contents |
|---|---|
| `MyhillIsomorphism.lean` | Recursive isomorphism (`RecursivelyIsomorphic`), bounded effective back-and-forth construction (`followChain`, `extendLeft`, `extendRight`, `myhillStage`), Myhill's Isomorphism Theorem on `ℕ` and arbitrary `Denumerable` types, cylindrification (`cylindrification`), cylinders (`IsCylinder`), and the Rogers–Young padding characterization (`HasPaddingFunction`). |
| `CreativeAndSimple.lean` | Canonical indexing of r.e. sets (`reSet`) and the halting set (`haltingSet`), parameterized Kleene recursion theorem (`fixed_point_param`), productive, completely productive, creative, immune, and simple sets (`IsProductive`, `IsCompletelyProductive`, `IsCreative`, `IsImmune`, `IsSimple`), Myhill's four-way characterization of creative sets (`isCreative_tfae`), and Post's simple set construction (`postSimple`, `isSimple_postSimple`, `exists_simple_set`). |
| `RiceShapiro.lean` | Graph extension order (`PartFunSub`) and finite partial functions (`IsFinitePartFun`, `finitePartFun`), semidecidable finite extension checks, the Rice–Shapiro Theorem (`rice_shapiro`, `rice_shapiro_semantic`, `rice_shapiro_nat`), monotonicity and compactness corollaries (`rice_shapiro_mono`, `rice_shapiro_compact`), and non-r.e. proofs for `Tot`, `¬ Tot`, `Empty`, `Fin`, and `Inf`. |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `RecursivelyIsomorphic`, `oneOneEquiv_iff_exists_computable_equiv`, `oneOneEquiv_iff_recursivelyIsomorphic_denumerable` | `MyhillIsomorphism` | Myhill (1955); Rogers Ch. 7; Soare Ch. 2 | **Myhill's Isomorphism Theorem**: `OneOneEquiv p q ↔ ∃ e : ℕ ≃ ℕ, e.Computable ∧ ∀ x, p x ↔ q (e x)` (and the lift to arbitrary `Denumerable` types). |
| `cylindrification`, `IsCylinder`, `HasPaddingFunction`, `oneOneReducible_of_manyOneReducible_of_isCylinder`, `isCylinder_iff_recursivelyIsomorphic_cylindrification`, `isCylinder_iff_manyOneReducible_imp_oneOneReducible`, `isCylinder_iff_hasPaddingFunction` | `MyhillIsomorphism` | Rogers Ch. 7 (§7.6); Odifreddi Ch. III; Soare Ch. 2 | Equivalence of cylinders, recursive isomorphism to `p × ℕ`, upgrading `≤₀` to `≤₁`, and existence of a computable padding function. |
| `reSet`, `rePred_iff_exists_reSet`, `haltingSet`, `oneOneReducible_haltingSet`, `recursivelyIsomorphic_haltingSet_mathlib`, `fixed_point_param` | `CreativeAndSimple` | Rogers Ch. 7 & 11; Soare Ch. 2 | Canonical enumeration `W_e = dom(φ_e)`, `≤₁`-completeness of `K`, recursive isomorphism to Mathlib's halting predicate, and the parameterized recursion theorem. |
| `IsProductive`, `IsCompletelyProductive`, `IsProductive.of_manyOneReducible`, `isProductive_iff_isCompletelyProductive`, `oneOneReducible_of_isProductive_not` | `CreativeAndSimple` | Myhill (1955); Rogers Ch. 7; Odifreddi Ch. III | Productivity transfer along `≤₀`, equivalence with complete productivity, and `≤₁`-universality of sets with productive complements. |
| `IsCreative`, `IsManyOneCompleteRE`, `IsOneOneCompleteRE`, `isCreative_tfae`, `IsCreative.isCylinder` | `CreativeAndSimple` | Myhill (1955); Rogers Ch. 7; Soare Ch. 2 | **Myhill's Theorem**: four-way equivalence of creativity, `≤₀`-completeness among r.e. sets, `≤₁`-completeness among r.e. sets, and recursive isomorphism to `haltingSet`. |
| `IsImmune`, `IsSimple`, `IsProductive.exists_infinite_re_subset`, `IsProductive.not_isImmune`, `postSimple`, `isSimple_postSimple`, `exists_simple_set`, `IsSimple.not_computablePred`, `IsSimple.not_isCreative`, `exists_re_not_computable_not_manyOneComplete` | `CreativeAndSimple` | Post (1944); Rogers Ch. 8; Odifreddi Ch. III; Soare Ch. 5 | **Post's Simple Set Theorem**: unconditional existence of a simple r.e. set, non-computability, non-creativity, and strict separation of non-computable r.e. `≤₀`-degrees. |
| `PartFunSub`, `IsFinitePartFun`, `finitePartFun`, `exists_finitePartFun_eq`, `rice_shapiro`, `rice_shapiro_semantic`, `rice_shapiro_nat` | `RiceShapiro` | Rice (1956); Rogers Ch. 14; Odifreddi Ch. II; Soare Ch. 2 | **Rice–Shapiro Theorem**: characterization of r.e. extensional index sets `{c | c.eval ∈ 𝒞}` via r.e. families of finite partial functions. |
| `rice_shapiro_mono`, `rice_shapiro_compact`, `not_rePred_tot`, `not_rePred_not_tot`, `not_rePred_empty`, `not_rePred_finDom`, `not_rePred_infDom` | `RiceShapiro` | Rice (1956); Odifreddi Ch. II; Soare Ch. 2 | Monotonicity, compactness, and non-r.e. proofs for totality, non-totality, emptiness, finite domain, and infinite domain index sets. |

## References

- E. L. Post, *Recursively enumerable sets of positive integers and their decision problems*,
  Bull. Amer. Math. Soc. 50 (1944), 284–316.
- J. Myhill, *Creative sets*, Z. Math. Logik Grundlag. Math. 1 (1955), 97–108.
- H. G. Rice, *On completely recursively enumerable classes and their key arrays*,
  J. Symbolic Logic 21 (1956), 304–308.
- H. Rogers, Jr., *Theory of Recursive Functions and Effective Computability*,
  McGraw-Hill, 1967, Chapters 7, 8, 11, and 14.
- P. Odifreddi, *Classical Recursion Theory*, Vol. I, North-Holland, 1989, Chapters II and III.
- R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016, Chapters 2–5.

## License

MIT (`SPDX-License-Identifier: MIT`). All Lean modules in this directory import only
`Mathlib` and sibling modules in `TruthMines.Core.Computability.MyhillAndCreativeSets`.
