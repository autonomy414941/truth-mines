# Wait-free set agreement with swap-only objects

[**`TruthMines.SwapWait.lower`**](Lower.lean) proves $n\le 2k$
for deterministic wait-free $k$-set agreement among $n$ processes
using any number of swap-only objects. A finite proposal alphabet
of size greater than $k$ suffices. Build with
`lake build TruthMines.SwapWait.Lower`.

[Sean Ovens, *The Space Complexity of Consensus from Swap*, p. 3](https://arxiv.org/pdf/2305.06507v2#page=3)
asks whether wait-free agreement is possible for
$1<k<\lceil n/2\rceil$. This answers the **swap-only** question.
The same page gives the matching construction by pairing processes
when $k\ge\lceil n/2\rceil$. The version allowing separate reads
remains outside the proof. [The obstruction-free result](../SwapFrontier/README.md)
permits arbitrarily long runs under interference.

## Model

[Model.lean](Model.lean) allows arbitrary types for private states,
addresses and stored values. A process may perform a private step,
return, or post a value at an address and use the displaced value to
compute its next private state. A return persists. Validity only
requires a proposal of some process, including idle processes.

The Lean hypothesis `Bounded` is the bounded execution form of
deterministic wait-freedom. The counter counts only steps of processes
that have not returned. For finite process and proposal sets this
form is equivalent to ordinary wait-freedom by the following elementary
argument. Delete steps of processes already finished. If arbitrarily
long executions remain, one of the finitely many input vectors admits
arbitrarily long executions. Repeatedly choose a next process permitting
arbitrarily long continuations, possible by finite branching. In this
infinite execution some process takes infinitely many steps without
returning. Conversely a bound on total active steps precludes any such
execution. This equivalence explains the model choice. The checked
theorem takes the bound as a hypothesis.

## Transporting the input boxes

Work over the field of two elements. Start with the product of the
simplices of proposals of all processes. A cell of dimension $d$
has at most $d$ varying input coordinates. Append a binary coordinate
at each scheduling opportunity for a fixed process. Its three possible
faces mean skip, execute, or allow both. A cell represents **all**
histories obtained by choosing a vertex. Each face represents a subset
of those histories. [Frame.lean](Frame.lean) checks the boundary
identities for this interval construction.

Say that the scheduled process is eligible on a cell if its private
state is fixed throughout the cell and it has not returned. This
property passes to faces. Transport an eligible cell to its executing
copy. For an ineligible cell take the skipping copy and add the
interval over every eligible facet. This commutes with the boundary
and preserves augmentation. Indeed if $H$ takes eligible cells to their
intervals and others to zero, the map is
$T=\mathrm{skip}+\partial H+H\partial$. See [Transport.lean](Transport.lean).

## Counting uncertainty

[Initial.lean](Initial.lean) and [Sparse.lean](Sparse.lean) maintain
the following bound for a cell of dimension $d$ and for all its faces.

$$
\#\{\text{varying private states}\}
+\#\{\text{varying shared addresses}\}\le 2d.
$$

On a definite swap, the actor and its post are fixed. If the response
varies, one formerly varying address becomes constant and pays for the
actor's new uncertainty. An interval over an eligible facet adds at
most one varying actor and one varying address, exactly the allowance
for the new dimension. A separate read of a varying address could
introduce private uncertainty while leaving the address uncertain.

## Finishing and decoding

Suppose $n>2k$. On each cell of dimension at most $k$ some process is
fixed. It either has already decided or stays eligible until its next
opportunity. All other processes leave its state alone, including
on the extra interval terms. In one pass over the process names every
resulting cell therefore either has a common decision or has advanced
the minimum number of active steps by at least one. After enough passes
the bound forces a common decision on every term.
[Walk.lean](Walk.lean) and [Iterate.lean](Iterate.lean) prove this for
the whole chain map.

[Labels.lean](Labels.lean) and [Decode.lean](Decode.lean) cone the
chains on the facets from a common decision. Each resulting set of
labels is witnessed in a single execution with inputs allowed by the
original box, hence has size at most $k$. The augmented boundary
relations now give a [box labeling](../SetAgreement/Boxes.lean),
which forces the proposal alphabet to have size at most $k$.
