# Execution cells and finite mod-two chains

Shared proof machinery for finite product cells and relative chain arguments
in distributed task lower bounds. This is a consolidation, not a new
distributed impossibility theorem or a new operational protocol model.

* [Parity](Parity.lean), [Diagonal](Diagonal.lean), [Boxes](Boxes.lean) and
  [BoxFaces](BoxFaces.lean): the augmented finite simplex boundary, the
  ordered diagonal cut identity in characteristic two, the product-box
  labeling obstruction `BoxLabeling.bound`, elementary faces and paired
  cut cancellation.
* [Chains](Chains.lean), [Filtration](Filtration.lean) and
  [Homotopy](Homotopy.lean): finite mod-two chains represented by tests
  `Space.Ch` with finite-support evidence `Space.On`, substitution,
  evaluation, relative filling `Space.Move`, filtration splitting and
  the relative homotopy identity.
* [PriorityCells](PriorityCells.lean), [Edges](Edges.lean),
  [Product](Product.lean): a common memory bank, local-state factors,
  and optional active posts carrying preassigned rational priorities.
  Two cuts commute under the specified distinctness/pair hypotheses;
  `Space.Disk.bd_bd` proves their ordinary boundary squares to zero.
  The prism identity `Space.Disk.edge_bd` and restriction/grafting are
  independent of which protocol supplies feasible cells.
* [Augmentation](Augmentation.lean): the cone identity
  `Space.cone_boundary`, augmented cell ring, and square-zero cancellation
  of its boundary. The latter is a consequence of the actual cell-complex
  boundary identity, not an assumed execution feasibility theorem.

Current consumers:
[SetAgreement](../../../Results/SetAgreement/README.md),
[ReadableSwap](../../../Results/ReadableSwap/README.md),
[Interference](../../../Results/Interference/README.md), and its downstream
[ReadNext](../../../Results/ReadNext/README.md). All use the same
product-box parity and chain calculus. The first two use the same
priority-ordered write-cell machinery and cone/ring evaluation.
Interference uses a different event-batch cell complex, sharing the
abstract chains, filtration, elementary product boxes and simplex cone.

The model-dependent register feasibility, solo paths, special-worker
richness and relative-fill induction stay in SetAgreement. ReadableSwap's
retired states and Interference's read-modify-write histories stay in their
own packages. All three models now share support-test evaluation, nonzero-witness
extraction and augmented boundary transport for labels; the register
and readable-swap models additionally share ring-boundary cancellation.
Scalar parity and finite-sum evaluation use Mathlib's characteristic-two
and `Finset.sum_apply` API directly.

These are concrete finite combinatorial representations from the three
existing proofs. They are not a general simplicial-set chain functor,
and do not replace Mathlib's categorical chain constructions or
`Finsupp` algebra. The neighboring
[SharedMemory](../SharedMemory.lean) and [WaitFreeSystems](../WaitFreeSystems.lean)
are operational transition and decision-tree models, whereas these
constructions operate on jointly feasible cell descriptions supplied by
the caller. No new mathematical claim or external dependency is introduced.
