# One concept tree for verified mathematics

**Proposed destination. This document changes no submission rules.** Existing
`Core` and `Results` submissions continue under [AGENTS.md](AGENTS.md),
[CONTRIBUTING.md](CONTRIBUTING.md) and [REVIEW.md](REVIEW.md). The first step
is design review only. No package move, Lake change, new mandatory check or
review automation change accompanies it. See the [audit and rollout](docs/concept-migration.md).

## Find the theorem by what it says

Choose a stable domain and a mathematical concept. The same home serves a
classical theorem, an external advance formalized here and a new discovery.
Changing the attribution, priority or status of a result should require no
module rename. Keep the standard vocabulary of mathematics, but do not use
people, contests, paper titles or discovery dates as filing keys.

A reader should be able to go from an example to the principle that explains
it and on to a counterexample showing why a hypothesis matters. For example,
a weighted second-moment inequality, its equal-weight instance and failure for
signed weights can share one concept. For nonnegative weights the
inequality is `(∑ wᵢ xᵢ)² ≤ (∑ wᵢ)(∑ wᵢ xᵢ²)`. With weights `(1, −1)` and
values `(1, 0)` it would require `1 ≤ 0`. These examples illustrate the layout. Split concepts when their public
vocabulary or use is genuinely independent. No quota of examples or
counterexamples is required.

```text
TruthMines/<Domain>/<Concept>/
  Statement.lean       transparent language and named propositions
  Theorem.lean         public proofs of exactly those propositions
  Proof/<Part>.lean    optional implementation, internal to this concept
landmarks/<id>.json    attributed questions, sources and proof pointers
```

Reuse Mathlib and existing definitions. Keep upstreamable theory coherent.
Give an elementary instance its elementary statement. Prove its relation to
a heavier abstraction inside `Proof/`. Keep a separate boundary example as a
sink in the direction from prerequisite to user. A general law must not need
its failure case in order to state or prove the law.

## The public contract

Every module starts with `module`. For concept `D.C`, declare each headline
as a closed transparent `def TruthMines.D.C.Claim.name : Prop` in an
`@[expose] public section` in `Statement.lean`. Quantify parameters in the
proposition. Keep definitions transparent. No theorem bodies, axioms,
opaque definitions, hidden hypotheses or unreachable proof helpers belong
here. A proof required to construct a value, such as a subtype field, must
be confined to a proof-irrelevant `Prop` position and audited like any other
term. Proof irrelevance alone does not establish a claim or license an
unchecked input.

`Theorem.lean` exports exactly one `public theorem TruthMines.D.C.name :
Claim.name` per claim, with the same universe arguments. No extra public
API, global instances, syntax or exported proof machinery. Use a short direct
proof for a two-file concept, otherwise delegate privately to `Proof/`.
A helper used across implementation files may need module visibility inside
that subtree. The public gateway must not re-export it. Enforce ownership
separately from Lean visibility.

### Direct imports

Rows are importers. The local columns locate targets within Truth Mines.
All roles may use narrow Mathlib imports. Every unlisted local edge is forbidden.

| Importer | Own Statement | Own Proof | Own Theorem | Other Statement | Other Theorem | Other Proof |
| --- | --- | --- | --- | --- | --- | --- |
| Statement | no | no | no | public | no | no |
| Proof | yes | yes | no | yes | yes | no |
| Theorem | required, direct and public | private | no | private | private | no |

Use plain `import` for private edges. For this first version, use plain
imports throughout `Proof/` unless a public signature within the implementation
needs an allowed Statement. Reject `import all`, public re-exports of proofs,
unclassified local paths and attempts to route around the table through a
barrel or another root. A public gateway's only public import is its own
Statement. Validate both the file DAG and the DAG after contracting all files
of each concept. Two concepts importing only each other's specifications from
their proofs can otherwise form a conceptual cycle without a file cycle.

Keep the transitive **specification** closure free of proofs. A private import
of an upstream gateway by a proof can legitimately build that gateway's private
dependencies. Only their owner may import them directly. Check exported
declaration origins and dependencies in the compiled environment as well as
checking source headers. Lean's [module system](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/)
and the repository import policy serve different purposes.

Adding an isolated leaf should require a constant number of registration
edits and no changes to existing importers. Build cost still depends on the
graph. Changing a shared definition or proof can invalidate its
entire reverse dependency closure. Measure and verify that closure.

## Historical index

`landmarks/` is data read by tools. It can point into Lean, papers and
certificates. Lean must never read, generate code from, import or otherwise
depend on it. Link a question to the exact declaration in its Statement and
an optional method to its owning proof implementation. Derive the theorem
link from the claim. Name prior work, discoverers, dates, provenance and
literature here. Preserve mandatory source attribution, licenses and inline
mathematical citations where needed. The index cannot certify a theorem,
imply priority or replace the independent review of a source.

## Admission by contribution

Evaluate each independently advertised claim, regardless of directory.

- **Advance or boundary.** A substantive external advance, a sharp hypothesis
  boundary, faithful machine verification of a significant external result,
  or an unconditional graduate- or research-level theorem or major construction
  missing from Mathlib and this tree. Explain exactly what is new and what
  was already known.
- **Unification.** Demonstrate use by at least two distinct concrete concepts
  or domains. Show the common argument and what hypotheses, duplication or
  proof obligations it removes. Two renamings of one example do not qualify.
- **Bridge or consolidation.** Exhibit a rigorous reduction with an actual
  application or a substantial simplification of existing proofs. Preserve
  existing statements, definitions and verification strength.

Reject routine variations, vacuous models, unused abstractions and bundling.
Preserve the standard Lean axiom policy, independent certificate checks,
source and parent-problem searches, and human review of trust-boundary edits.
The classification of a contribution never changes what must be verified.
