# Propositional Intuitionistic Logic: Heyting, Topological, and Kripke Completeness, FMP, Disjunction Property, and Translations

A pure-MIT Lean 4 foundation for propositional intuitionistic logic (`IPC`), directly integrating Mathlib's `HeytingAlgebra`, `BooleanAlgebra`, `TopologicalSpace.Opens`, `Topology.WithUpperSet`, `Preorder`, and `PartialOrder`, together with the `S4` modal completeness infrastructure in `TruthMines.Core.Logic.ModalCompleteness`.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `SyntaxAndHeyting.lean` | Propositional intuitionistic formula syntax (`IPCFormula`), Hilbert proof systems (`IPCProvable`, `IPCDeduces`), Deduction Theorem (`deduction_theorem`), finitary compactness (`ipcDeduces_exists_list`), algebraic evaluation in arbitrary Mathlib `HeytingAlgebra`s (`evalHeyting`), Lindenbaum–Tarski quotient Heyting algebra (`LindenbaumAlg`), strong/weak Heyting algebra completeness (`ipcDeduces_iff_validHeyting`, `ipcProvable_iff_validHeyting`), Birkhoff–Stone prime filter representation of Heyting algebras into the Alexandroff upper-set topology (`primeFilterEmbedding`, `primeFilterEmbedding_injective` over Mathlib's `{F : Order.PFilter H // Order.PFilter.IsPrime F}` via `TruthMines.Core.Order.PriestleyStoneDuality.PrimeIdeal`), and strong/weak topological soundness and completeness in `TopologicalSpace.Opens` (`ipcDeduces_iff_validTop`, `ipcProvable_iff_validTop`). |
| `KripkeAndFMP.lean` | Intuitionistic Kripke semantics over Mathlib `Preorder` and `PartialOrder` frames with persistent valuations (`PersistentVal`, `Forces`, `forces_mono`), exact correspondence with the Alexandroff upper-set topology (`forces_iff_mem_evalOpens`), Prime Theory Extension Lemma via Zorn's Lemma (`exists_primeTheory_separating`), canonical poset Kripke model and Truth Lemma (`PrimeTheory`, `canonicalVal`, `mem_iff_forces_canonical`), strong/weak Kripke completeness over partial orders and preorders (`ipcDeduces_iff_semConseq_posets`, `ipcDeduces_iff_semConseq_preorders`, `ipcProvable_iff_validOnPosets`, `ipcProvable_iff_validOnPreorders`), subformula filtration (`FiltrationWorld`, `filtration_lemma`) yielding finite poset countermodels of size `≤ 2 ^ (subformulas φ).card` (`exists_finite_poset_countermodel`), Finite Model Property (`fmp_posets`, `fmp_preorders`), computable bounded-poset decision procedure (`decideIPC`, `decideIPC_eq_true_iff`, `decidableIPCProvable`), and Kripke grafting (`GraftedWorld`) proving the Disjunction Property (`disjunction_property`, `ipcProvable_or_iff`) and unprovability of LEM (`ipc_not_provable_em`). |
| `TranslationsAndEmbedding.lean` | Classical propositional logic (`CPCProvable`, `CPCDeduces`), strong/weak Glivenko's Theorem (`glivenko_theorem`, `strong_glivenko_theorem`), classical Boolean truth-table and `BooleanAlgebra` completeness (`cpcProvable_iff_validBool`, `cpcProvable_iff_validBooleanAlgebra`), Gödel–Gentzen negative translation (`gTrans`, `ipcProvable_gTrans_dne`, `godel_gentzen_translation`, `godel_gentzen_strong_translation`), and the Gödel–McKinsey–Tarski faithful embedding `IPC ↪ S4` (`gmtTrans`) directly targeting `TruthMines.Core.Logic.ModalCompleteness.LogicS4` (`gmt_faithful_embedding`, `gmt_strong_faithful_embedding`). |

## Main Theorems

- **Heyting Algebra & Topological Completeness** (`SyntaxAndHeyting.lean`):
  - `deduction_theorem`: `IPCDeduces (insert φ Γ) ψ ↔ IPCDeduces Γ (φ.imp ψ)`.
  - `ipcDeduces_iff_validHeyting` & `ipcProvable_iff_validHeyting`: `IPCProvable φ ↔ ∀ (H : Type u) [HeytingAlgebra H] (v : α → H), evalHeyting v φ = ⊤`.
  - `primeFilterEmbedding` & `primeFilterEmbedding_injective`: every Mathlib `HeytingAlgebra H` embeds via an injective `HeytingHom` into `TopologicalSpace.Opens (Topology.WithUpperSet {F : Order.PFilter H // Order.PFilter.IsPrime F})`.
  - `ipcDeduces_iff_validTop` & `ipcProvable_iff_validTop`: `IPCProvable φ ↔ ∀ (X : Type u) [TopologicalSpace X] (v : α → TopologicalSpace.Opens X), evalOpens v φ = ⊤`.
- **Kripke Completeness, Filtration, FMP, Decidability, and Disjunction Property** (`KripkeAndFMP.lean`):
  - `exists_primeTheory_separating` & `mem_iff_forces_canonical`: Prime Theory Extension Lemma and Canonical Truth Lemma on the poset `PrimeTheory α`.
  - `ipcDeduces_iff_semConseq_posets`, `ipcDeduces_iff_semConseq_preorders`, `ipcProvable_iff_validOnPosets`, `ipcProvable_iff_validOnPreorders`: strong and weak Kripke soundness and completeness over both partial orders and preorders.
  - `filtration_lemma` & `exists_finite_poset_countermodel`: every unprovable formula `φ` fails in a finite partial-order Kripke model (in any universe `v`) with `Nat.card W ≤ 2 ^ (subformulas φ).card`.
  - `fmp_posets` & `fmp_preorders`: `IPCProvable φ ↔ ValidOnFinitePosets.{u, v} φ` and `IPCProvable φ ↔ ValidOnFinitePreorders.{u, v} φ`.
  - `decideIPC_eq_true_iff` & `decidableIPCProvable`: computable decision procedure `decideIPC φ = true ↔ IPCProvable φ`.
  - `disjunction_property` & `ipcProvable_or_iff`: `IPCProvable (φ.or ψ) ↔ IPCProvable φ ∨ IPCProvable ψ`.
- **Translations and Modal Embedding** (`TranslationsAndEmbedding.lean`):
  - `glivenko_theorem` & `strong_glivenko_theorem`: `CPCProvable φ ↔ IPCProvable φ.neg.neg` and `CPCDeduces Γ φ ↔ IPCDeduces Γ φ.neg.neg`.
  - `cpcProvable_iff_validBool` & `cpcProvable_iff_validBooleanAlgebra`: classical completeness with respect to `Bool` and arbitrary `BooleanAlgebra`s.
  - `godel_gentzen_translation` & `godel_gentzen_strong_translation`: `CPCProvable φ ↔ IPCProvable (gTrans φ)` and `CPCDeduces Γ φ ↔ IPCDeduces (gTrans '' Γ) (gTrans φ)`.
  - `gmt_faithful_embedding` & `gmt_strong_faithful_embedding`: `IPCProvable φ ↔ ModalCompleteness.Provable ModalCompleteness.LogicS4 (gmtTrans φ)` and `IPCDeduces Γ φ ↔ ModalCompleteness.ProvableFrom ModalCompleteness.LogicS4 (gmtTrans '' Γ) (gmtTrans φ)`.

## Integration with Mathlib and `TruthMines.Core`

- Algebraic semantics (`evalHeyting`) operates directly on Mathlib's `HeytingAlgebra` and `BooleanAlgebra` typeclasses without duplicating lattice or Heyting algebra theory.
- Birkhoff–Stone prime-filter representation (`primeFilterEmbedding`, `primeFilterEmbedding_injective`) directly reuses Mathlib's `Order.PFilter` / `Order.PFilter.IsPrime` / `Order.Ideal.PrimePair` and the prime-pair separation theorems (`exists_primePair_of_disjoint`, `exists_primePair_of_not_le`) from `TruthMines.Core.Order.PriestleyStoneDuality.PrimeIdeal`.
- Topological semantics (`evalOpens`) operates directly on Mathlib's `TopologicalSpace.Opens` (using its `Frame` / `HeytingAlgebra` instance) and `Topology.WithUpperSet` (Alexandroff upper-set topology on preorders).
- Kripke frames reuse Mathlib's `Preorder` and `PartialOrder` directly.
- The Gödel–McKinsey–Tarski embedding (`gmtTrans`, `gmt_faithful_embedding`, `gmt_strong_faithful_embedding`) directly targets `ModalFormula`, `LogicS4`, `Provable`, `ProvableFrom`, and `PreorderFrames` in `TruthMines.Core.Logic.ModalCompleteness`.

## References

- V. Glivenko, "Sur quelques points de la logique de M. Brouwer", *Acad. Roy. Belg. Bull. Cl. Sci.* (5) 15 (1929), pp. 183–188.
- K. Gödel, "Eine Interpretation des intuitionistischen Aussagenkalküls", *Ergebnisse eines mathematischen Kolloquiums* 4 (1933), pp. 39–40.
- A. Tarski, "Der Aussagenkalkül und die Topologie", *Fundamenta Mathematicae* 31 (1938), pp. 103–134.
- J. C. C. McKinsey and A. Tarski, "Some theorems about the sentential calculi of Lewis and Heyting", *J. Symbolic Logic* 13 (1948), pp. 1–15.
- S. Kripke, "Semantical analysis of intuitionistic logic I", in *Formal Systems and Recursive Functions* (North-Holland, 1965), pp. 92–130.
- H. Rasiowa and R. Sikorski, *The Mathematics of Metamathematics* (PWN, 1963), Ch. IV & Ch. IX.
- A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics*, Vol. I (North-Holland, 1988), Ch. 2.
- A. Chagrov and M. Zakharyaschev, *Modal Logic* (Oxford University Press, 1997), Ch. 2 (§2.3–§2.5; §2.8, Thm. 2.64), Ch. 3 (§3.9), Ch. 5 (Thm. 5.23), and Ch. 7.
