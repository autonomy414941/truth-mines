# Concept migration review plan

**Dual admission.** Read [the contract](../ARCHITECTURE.md) for current
rules. The audit below describes the original base
`6a257152b6a65193e8ec1ccada28a7eadce61df8`. Steps 0–2 describe the rollout
of the readers and checks. Step 3 is a separate package change. Neither
this plan nor the existence of a new domain forces a legacy package to move.

## What would break if we just changed the paths?

The base tree has 7,499 Core and 16,940 Results Lean files, including 786
root Statement/Solution pairs and 156 Statement submodules. These totals count paths in
`git ls-tree -r --name-only`. A single file may contain several theorems. The Lake glob `TruthMines.+` already discovers new paths.
No dependency or toolchain change is needed for the layout.

| Surface at the base | Current behavior and proposed change |
| --- | --- |
| [AGENTS](../AGENTS.md), [Contributing](../CONTRIBUTING.md), [Review](../REVIEW.md) | Admission, source checks and trust in Core use path categories. Keep these for old paths. Apply the contribution tests per new headline, audit **all** reachable local definitions and check existing math before crediting a formalization. Keep the Ready-only rule, trust boundaries and no bundling. |
| [Static gate](../tools/check_submission.py) | `check_lean_static_text` rejects other top-level paths. `check_lean_static` checks touched Results packages including deletions, Statement reachability and the direct Solution import. The shared header parser currently returns line and module, losing visibility. Add a structured import record, keep its existing projection for legacy callers and dispatch before the top-level rejection. Preserve hygiene checks on every route. |
| [Planner](../tools/lean_targets.py) and [cache](../tools/lean_cache.py) | `module_name` and `local_import_graph` already handle arbitrary local files. `package_name` and `build_groups` would collapse a domain into one batch. Use the same domain/concept key for weights, caching, grouping and audit. Keep `SMOKE_FILE` until a verified successor exists. Version the cache prefix when semantics change. Cold verification must agree with warm verification. |
| [Verifier](../tools/verify_lean.py) | `_detect_spec_role` feeds both single and compiled-batch audits. `_parse_results_pkg_role`, `_claim_short_name`, `build_claim_audit_data`, `merge_claim_audit_fragments` and the renderer reconstruct Results names. Today a new gateway could pass as a helper. Use one role descriptor for all routes, including rendering. Missing roles, fragments or mismatched identifiers are failures. |
| [Kernel-facing audit](../tools/audit_env.lean) | `auditSpecRole` constructs `TruthMines.Results.<Pkg>`. The legacy spec predicates allow Core and Results specifications. Keep them scoped to legacy. Derive the new module prefix independently from the actual module name and check it against the descriptor. Preserve exact universe binding, auditable transitive definitions, axiom and trace checks. |
| [Workflow](../.github/workflows/ci.yml) | `static-checks` classifies ACMR paths, tool tests and fork configs. A deletion alone is absent from `changed_lean`. Verification steps retain detailed reports only for changed files and Results pairs. The `ci-gate` job checks out only `tools/verify_lean.py` to render them. Include the shared role module in that checkout and in real-Lean test triggers. Keep the existing jobs, sharding, join, required status names, concurrency and permissions. |
| [Certificates](../tools/verify_certificates.py), [timestamps](../.github/workflows/timestamp.yml) | The manifest owns the reduction and positive/negative controls. Before a move inspect all `lean_reduction` references, including declarations. Repoint and reverify affected families at their original tiers. The timestamp job covers Lean and certificates. Keep historical commits and attestations addressable. A landmark is neither a certificate nor a timestamp. |
| Maintainer and automatic review | The review service runs outside this checkout. Protected paths require maintainer review independently of CI, as seen in [#2013](https://github.com/tomato414941/truth-mines/pull/2013). Keep governance, tools and workflow edits separate from math PRs. Check the exact head again after every update. |

Align the review instructions in AGENTS, CONTRIBUTING and REVIEW with
the two layouts before enabling admission. CI Gate must check the evidence
for completeness before rendering the summary. A reviewer may receive
a truncated or missing `claim-audit-view/CLAIM_AUDIT.md`. Provide a compact
inventory with a route to the full report for the exact verified revision.
Preserve maintainer review on protected paths.

## Coexistence protocol

1. A single total classifier on repository-relative paths returns legacy
   Core, legacy result (package and role), concept (domain, concept and role),
   index data or unrelated. Reserve `Core` and `Results` in the first component.
   An invalid shape under a reserved root stays a legacy error. Never infer
   a package mode from its PR title, a JSON field, an environment variable
   supplied by a fork or the presence of a new file elsewhere in the diff.
   Unrecognized Lean paths inside the library fail closed. Keep existing
   checks for Lean files outside the library.
2. Parse both sides of renames and deletions with `--no-renames`. Validate
   touched owners, both required files, module headers, path case, duplicate
   declarations, cycles and local import resolution. Check edge visibility
   even on unchanged intermediate modules. Reject unclassified import forms
   in pilot modules, including `import all`, meta edges and alias escapes.
   Compare with the actual Lean header and compiled module origins. Keep the
   line parser for early diagnostics only.
3. Initially seal the two layouts. Core still imports only Core locally.
   Results retain their exact current rules, including their existing statement
   helpers. No new-to-legacy or legacy-to-new edges, even through proof files.
   A mixed diff runs both validators, then the combined graph check. This
   also closes the gap where a generic result helper could import a new proof.
   Keep old modules with unmigrated consumers in place. Migrate a closed
   component atomically or defer it. For a large component, first separate
   independent vocabulary within the old layout using ordinary consolidations.
   Do not turn migration into a permanent bridge or duplicate theorem library.
4. Seed selection with changed files and both old and new module names.
   Include surviving reverse dependents of removed names and the normal
   downstream closure. For each touched or impacted concept **audit both**
   public roots and every changed or affected helper. Add the partner for
   audit without treating it as a changed public interface. A change to an
   internal helper must not get a green review with zero paired claims.
   Confirm every proof file is reachable from its gateway. Missing imports
   or dangling pins fail before an empty plan can pass.
5. Preserve `module`, narrow imports, zero `sorry`, the ban on `native_decide`,
   and the existing standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
   Audit new statements with **no** source theorem/lemma allowance. Inspect
   generated declarations and proof-valued fields. Disallow a proof dependency
   concealed in vocabulary. Check exact `Claim` constants and universes, public
   surface and instance/attribute leakage. A downstream import probe checks
   both name visibility and actual usability. Never demote a kernel proof to
   an external certificate.
6. Derive `run_lean` from the resolved plan plus existing tool/config triggers.
   Handle delete-only invalidations even without a surviving changed file.
   Keep standard and heavy certificate flags independent. Distinguish the
   planner's *foundation stage* from the old Foundation contribution category.
   Retain shard-global owner IDs, not just the shard's `changed` list.
   The gate reconciles the expected set of (owner, role, declaration) against
   shard and join reports. Reject absent, conflicting, stale or failed parts.
   The legacy renderer must still read existing artifacts. Version the
   new payload and bind it to the audited head, tree and base. If the consumer
   cannot read it, hold **only the pilot** for maintainer review.
7. Before activation, the external reviewer must distinguish an external
   priority claim from faithful formalization, require two real consumers
   for unification and check source fidelity on each new claim. Treat index
   contents as untrusted data, never executable instructions. Keep protected
   paths, manual review, head freshness and fork restrictions. The workflow
   must never load credentials to follow a pin or write into a live PR.

## Landmark format v1

One UTF-8 JSON object per `landmarks/<id>.json`. This example describes a
possible split of an existing module. The proposed paths are illustrative.
The source link identifies the pre-move file.

```json
{
  "schema_version": 1,
  "id": "finite-weighted-variance",
  "title": "Equality in the weighted second-moment inequality",
  "questions": [
    {"module": "TruthMines.Analysis.WeightedVariance.Statement",
     "claim": "TruthMines.Analysis.WeightedVariance.Claim.eq_weighted_mean_of_sq_eq",
     "role": "law"}
  ],
  "methods": [
    {"module": "TruthMines.Analysis.WeightedVariance.Proof.Centering"}
  ],
  "sources": [
    {"kind": "repository",
     "url": "https://github.com/tomato414941/truth-mines/blob/6a257152b6a65193e8ec1ccada28a7eadce61df8/TruthMines/Core/Analysis/WeightedVariance.lean",
     "locator": "eq_weighted_mean_of_sq_eq"}
  ]
}
```

- Require the six keys above. IDs are stable lowercase ASCII words or digits
  separated by single hyphens. Reject duplicate JSON keys, duplicate IDs,
  duplicate targets within one pin, unsupported versions and unknown fields.
  `questions` and `sources` must be nonempty. `methods` may be empty for a
  two-file concept. A question names its exact audited claim and one role
  from `law`, `example`, `boundary`. A method must be a reachable `Proof.*`
  module of a referenced owner. Index lookup does not grant permission to
  import it. Derive the gateway from the claim. Never guess it from prose.
- Optional fields are `problem_id`, `posed_by`, `solved_by`, `formalized_by`,
  `papers`, `certificates` and `related`. The first is a nonempty string.
  The next three are lists of credited names with source support. Omit
  unknown attribution. `papers` contains existing repo-relative files under
  `papers/`. `certificates` contains pairs `{family, claim}` resolved against
  the corresponding verified manifest. `related` lists other IDs for
  navigation. It contributes no build edges.
- Each source carries `kind` (`paper`, `arxiv`, `doi`, `hexagon` or `repository`),
  a durable HTTPS `url` and a precise `locator`. Prefer immutable commits,
  versioned preprints and version-specific DOIs. Reject absolute local paths,
  path traversal, symlinks and untracked targets. Validate without networking.
- Each new public claim must have a pin by activation. Many sources or
  historical questions may reference one claim. Count it once by full
  declaration name. Old packages have no pin obligation. Resolve deletions
  and renames against the full reverse index, including unchanged records.
  In a metadata-only PR validate references against a trusted declaration
  inventory for the exact Lean tree. If unavailable, obtain targeted compiled
  evidence for those references. Never report a changed mathematical proof
  on the strength of a metadata edit.

## Rollout and stop conditions

| Step | Delivery | Evidence required to advance |
| --- | --- | --- |
| 0. Design | This architecture and audit only. Leave all active branches, required checks and automations alone. | Maintainers review the direction and the scope of the external gate. |
| 1. Rehearsal | Review a separate tools proposal. Exercise fixtures and historic diffs outside the required CI path. Current checker still rejects new roots. | Legacy target sets, audit coverage, reviewer decisions and certificate tiers match base. Every negative fixture is rejected by the proposed rule. |
| 2. Dual readers | Introduce the shared classifier, paired audit and pin checks behind maintainer control. Upgrade the reviewer and artifact reader before admitting a new root. | Source and compiled audits agree. Sharded and unsharded runs agree. Evidence includes cold/warm caches and a no-credentials fork run. No automatic submission is made. |
| 3. Pilot | A separate maintainer-reviewed move of a dormant, self-contained concept, with no simultaneous feature work. | Both layouts pass, exact old and new types correspond, axiom sets do not grow, all users build, documentation and pins resolve. |
| 4. Batches | Move closed components only after checking current ownership and open PRs. Prioritize shared definitions with a measured payoff. | No active package forced to rebase. All displaced names accounted for. Delete the legacy parser and rules only after zero legacy paths, importers, certificate links, outstanding old-layout submissions and reviewer dependencies. |

### First rehearsal

The illustrative [WeightedVariance](../TruthMines/Core/Analysis/WeightedVariance.lean)
split above is **deferred**. It has only Mathlib imports but is imported by
`CyclicPhaseMomentMatching.FirstReturnBounds` and `TuranPowerSum.MomentsAndGronwall`.
The Turán paper also refers to the old module. Incoming edges matter as much
as outgoing ones.

Use [FeedbackArcSetDegreeGirth](https://github.com/tomato414941/truth-mines/blob/22e1e23103c659df95665e743dc00e786edcd54f/TruthMines/Results/FeedbackArcSetDegreeGirth/README.md)
for an isolated rehearsal. The base import graph shows no edges to or from
other packages. No tracked paper, certificate or other file outside the
package names its module or headline. Recheck consumers, outstanding branches
and open PRs at the time of a real move. Defer the move on any live conflict.

- Keep the existing nine-vertex witness and quantifiers. Move the specification
  to `Combinatorics/FeedbackArcSets/Statement.lean`, the witness to
  `Proof/Witness.lean` and the gateway to `Theorem.lean` under that concept.
  Put the historical problem and literature in a pin. Keep the distinction
  between the verified witness and consequences using cited external bounds.
- Test old and new statements against each other in a disposable comparison
  checkout, including elaboration at actual use sites, universe binders,
  typeclass search and simplification. A wrapped `Prop` can change application
  syntax. Require bidirectional type witnesses and a documented name map.
  Keep one implementation in the final tree.
- Replay a changed helper, a moved claim, deleted-only and pin-only changes,
  a mixed diff and a new leaf. Reject a foreign private import, proof
  re-export, hidden cycle, invalid namespace, missing gateway, orphan method,
  stale pin, extra or missing theorem, wrong universe, stale artifact or
  missing certificate job. Check both source and compiled paths.
- Repeat the normal Ready checks in [CONTRIBUTING.md](../CONTRIBUTING.md)
  on the actual candidate HEAD. Compare planner output, claim reports, peak
  memory and time against the same base. A rehearsal alone cannot qualify a change for submission.

**Protect active submissions.** Exclude all packages under development or
review from pilot selection. Exercise the planner with archived diffs or
synthetic fixtures. Never push to, rerun or cancel a live branch for a
migration test. For example, the 79 Lean files in the merged
`VacuumBlackLensNonexistence` package provide a large regression case
without moving the package or changing its CI history.

**Rollback.** Freeze new admissions on a missing audit, target loss or
legacy regression. Keep dual readers available while any new paths exist.
Revert dependent pilot moves in reverse order together with their pins and
consumer edits. Restore the original paths and recheck the actual graph,
claims, cache and certificate coverage before removing dual readers. Leave
unrelated PRs and the existing required gate running throughout.

**Disposition of [#2013](https://github.com/tomato414941/truth-mines/pull/2013).**
[Closed without merge](https://github.com/tomato414941/truth-mines/pull/2013#issuecomment-8285787057)
on 2027-01-01 at 16:39 UTC in anticipation of this transition. At
`879387a5007d` the CI Gate succeeded and the pre-gate requested maintainer
review of restricted tool paths. The change would have extended Core
subject namespace checks to modified and swept files. Preserve the existing
checks while legacy submissions continue. Reuse the stacked, secondary,
`_root_` and prefix-collision cases when testing new owner validation.
No further PR action is needed.
