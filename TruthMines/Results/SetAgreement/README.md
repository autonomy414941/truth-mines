# The sharp register bound for one-shot set agreement

[**`TruthMines.Results.SetAgreement.sharp`**](Solution.lean) (specified as `Claim.sharp` in [Statement.lean](Statement.lean)) proves that a deterministic
obstruction-free one-shot $k$-set agreement protocol for $n>k\ge 1$ processes
requires at least $n-k+1$ read/write registers.

This is [TCS-7337](https://vaclavrozhon.github.io/TCS500/index.html#TCS-7337).
The [external check](external-check.md) gives a Lean proof of the exact
[reference statement](https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Shared.lean#L59)
using the theorem here. Build the self-contained proof with
`lake build TruthMines.Results.SetAgreement.Solution`.

[Bouzid, Raynal and Sutra](https://doi.org/10.1007/s00446-017-0301-7)
gave a matching algorithm. Their work also treats repeated agreement,
where the space bound was already tight. For one shot, the general lower
bound of [Ellen, Gelashvili and Zhu](https://doi.org/10.1137/20M1322923) was
$\lceil n/k\rceil$. See also the discussion in
[OPODIS 2025, article 29, §5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/html/LIPIcs.OPODIS.2025.29/LIPIcs.OPODIS.2025.29.html).
Only the lower bound is formalized here.

## Model and plan

Consider just the schedules in which everyone invokes before anyone
takes an instruction. Invoking sets up a private state depending on the
process and its proposal. The initial register bank is fixed. A decision
must be one of the $n$ proposals, even if its owner takes no instructions.
At most $k$ different decisions can occur in any finite schedule. From
every reachable state each process can finish by running alone, with no
uniform time bound.

[Statement.lean](Statement.lean) allows arbitrary types for private states
and register values. A read-only step may inspect the entire bank. A write
has a fixed address, value and continuation determined by the private
state before the step. In particular, two competing writers can both
advance with only one of their values visible. The proof uses this
property throughout. We can retain a copy of the input and count steps
privately, so different proposals give different initial states and each
write changes its writer's private state. Erasing this bookkeeping
commutes with every schedule.

Work over $\mathbb F_2$. Assume $r\le n-k$ registers. We will associate
to each product of input faces of dimension at most $k$ a chain of
sets of decisions. Three conditions on these chains are incompatible.

* Boundaries commute, with odd augmentation at each input vertex.
* Each term uses only proposals allowed by the corresponding input faces.
* Each term has at most $k$ labels, since its decisions occur **together**
  in some execution.

The main work is a relative filling theorem for cells of executions.
It supplies compatible chains even when no process is guaranteed to
finish under contention.

## Execution cells

A cell has a common bank $m$ and one factor for each worker in a team $T$.

* A **vertical** factor is a nonempty finite set of possible private
  states. A singleton fixes the worker.
* An **active** factor is a directed write edge with distinct source
  and target states. Give competing writes at a slot distinct rational
  priorities. These priorities describe how to realize the faces of the
  cell. Processes have no access to them.

Every selection of one state from each vertical factor, with all active
writers at their sources, must be jointly possible at $m$. In the top
application this means reachable for some input in the given product.
In the induction we allow any domain of configurations closed under
worker steps and admitting terminating solo paths. Different selections
may have different histories.

The degree is the sum of factor cardinalities minus one per factor.
Take the ordinary boundary by deleting one state from a nonsingleton
factor in all possible ways. Deleting the target of an active write
just fixes its source. Deleting its source executes it and turns every
lower-priority active write to that slot into a vertical pair. For any
choice of targets among these pairs, first perform exactly those writes,
then perform the winning write. All the losing writes are hidden and
each writer has advanced as specified. This proves joint feasibility of
the new face. Two deletions commute, since the highest-priority write
committed at a slot determines its final value. Thus $\partial^2=0$.
See [Cells](../../Core/Distributed/ExecutionCells/PriorityCells.lean), [Domain](Space/Domain.lean) and
[Faces](Space/Faces.lean).

## What the induction proves

Write $N=|T|$. Restrict ordinary writes to a set $C$ of $c$ slots.
Reads may still inspect everything. Optionally one distinguished worker
can write a larger set of slots and has lowest priority. A worker stops
at a decision or just before a write it cannot make. Let $D$ be the
subcomplex with some worker fixed at a stop. A cell is **matched** when
every slot in $C$ has an ordinary worker fixed just before writing it.
Both properties persist on faces.

Filling in degree at most $b$ means that for every finite chain $z$
in these degrees with $\partial z$ supported in $D$, there is a chain $w$
of degree at most $b+1$ with $z+\partial w$ supported in $D$. Chains can
mix degrees. The two simultaneous claims in
[Induction](Space/Induction.lean) are as follows.

| Complex in which both $z$ and $w$ lie | Range |
| --- | --- |
| All cells, ordinary workers only, $c>0$ | $b+c\le N$ |
| Matched cells, with or without the distinguished worker | $b+c<N$ |

The induction decreases $c$ first, then $N$. It repeatedly works on a
layer of a filtration. If a face either retains a piece of data or moves
to a lower layer, the part of a relative cycle carrying fixed data is
itself a cycle modulo lower layers and $D$. Fill there, restore the
frozen data, and add the resulting boundary. This removes that part at
the cost of terms lower in the filtration. All chains have finite support.
See [Filtration](../../Core/Distributed/ExecutionCells/Filtration.lean) and [Lifting](Space/Lifting.lean).

**No ordinary slots.** For $c=0$ the two complexes coincide. Choose the
distinguished worker $p$ if present, otherwise any worker. All other
factors are vertical. Filter by the size of the factor of $p$. Freezing
a nonsingleton factor loses one worker and at least one degree, so
induction removes these layers when $b<N$. Once $p$ is fixed, group by
its state and the bank. One solo path to a stop works over all choices
in the remaining factors. Its steps give prisms over those factors,
filling the chain relative to $D$. See [IdleFactor](Space/IdleFactor.lean)
and [IdleSolo](Space/IdleSolo.lean).

**Reduction to a match.** Filter by the number of slots lacking a fixed
ordinary writer. In a layer fix the set $J\subsetneq C$ already covered.
Freeze all ordinary active edges outside $J$, filtering further by their
number $q$. The remaining cell is matched over $J$ and the distinguished
worker keeps its permissions. A write that becomes a stop on shrinking
to $J$ yields a new fixed writer outside $J$ on restoration. Cutting a
frozen edge lowers $q$. The smaller-slot matched theorem applies because

$$
(b-q)+|J| < N-q \qquad \text{if } b+c\le N.
$$

This moves any chain whose boundary is already matched or stopped into
the matched or stopped part. In particular, at **strict** inequality
we can perform the same operation on a filling in degree $b+1$. Thus
an unrestricted filling of a matched cycle gives a matched filling
in that range. See [Reduction](Space/Reduction.lean) and
[Relative](Space/Relative.lean).

**Distinguishing a worker.** To prove the first claim choose $p\in T$.
When $p$ has an active edge, freeze that edge and every higher-priority
competitor at its slot. Filter by the size of this set. With these edges
fixed, the other writers at the slot have priorities below that of $p$.
The remaining problem has fewer workers and loses one degree per frozen
edge, preserving the weak inequality. By induction we can therefore
remove the layers with $p$ active. Now designate $p$ as distinguished
with the same write permissions. Choose a new priority floor just below
the finitely many active priorities and above the old floor. This permits
any subsequent filling to be used in the original complex. Reduce to a
match, which must now be witnessed entirely by the other workers.
See [Distinguish](Space/Distinguish.lean).

**A distinguished worker with wider permissions.** In the second claim,
the distinguished worker may have an active edge outside $C$. Freeze
that edge and use the smaller team's matched theorem, losing one worker
and one degree. The remaining matched cells have all active writes
inside $C$. See [Exterior](Space/Exterior.lean).

## Filling a full cover

The preceding steps leave a matched cycle with a distinguished worker
and no exterior active writes. We need an unrestricted filling. The
difficulty is that different choices of a covering writer for each slot
may disagree on shared faces. Committing an arbitrary cover separately
on each cell would lose cancellations.

Give each factor an optional mark consisting of a slot and a source
state. When a marked edge is cut down to its source, drop the mark.
Keep it on the target face, including when a higher-priority write has
already made the pair vertical. Forgetting marks commutes with the
boundary. Begin with no marks, and process the workers one by one.
Maintain two invariants.

1. Each slot has a fixed marked factor bearing its address or an
   unprocessed ordinary worker fixed just before writing it.
2. If an unmarked active writer is present at a slot, every mark there
   belongs to a higher-priority active writer.

Only terms which would lose the first invariant need to move at a stage.
On these terms the worker being processed is fixed and poised to write.
Group them by its source state. Open that write into a marked edge with
priority above all competing edges in the group. The boundary of this
prism consists of the original term, the marked committed term, and
the prisms on the original faces. After cancellation the latter occur
only over faces which already have another witness or a stop. The
committed face gains a fixed mark and hides all lower-priority writes
to that slot. Both invariants survive taking faces. See
[Shield](Space/Shield.lean), [Advance](Space/Advance.lean) and
[Marking](Space/Marking.lean).

At the end let $R$ be the marked workers of a cell. Every slot has a
fixed mark, so every unmarked factor is vertical. The marked team omits
the distinguished worker, each marked factor has at most two states,
and at least $c$ of them are fixed. Hence its degree $d$ satisfies

$$
d+c\le |R| < N.
$$

Restrict to the marked factors and the bank. Use the local domain of
configurations obtainable from their selections by steps in $R$ alone.
Any such execution remains possible with **every** choice of the
vertical outside factors restored. A marked face can lose a worker
from $R$ only by fixing it. Its local domain embeds in the previous one
when that fixed state is restored.

Choose a primitive for each restricted cell in order of increasing $d$.
Fill its generator plus the already chosen primitives on its marked
faces. This is a relative cycle by two-cut cancellation. The smaller
team's unrestricted theorem applies by the displayed inequality.
Choose zero for a cell already stopped on a marked coordinate. Restore
all outside factors by taking the product. Since the choices depended
only on the restriction, cuts of outside factors give exactly the
corresponding products over exterior faces. They cancel in the chain
homotopy identity. A stop on an outside factor persists on every term
of the product. This proves the required filling after forgetting the
marks and closes the induction. See [Local](Space/Local.lean),
[Transfer](Space/Transfer.lean) and [Erasure](Space/Erasure.lean).

## Reading decisions and counting the diagonal

For a box $B=(B_i)$ of nonempty sets of proposals, let $s_B$ be the
initial cell and use the domain of configurations reachable on
assignments in $B$. Its stopped cells have a fixed decision. Write
$F\prec B$ for deleting one proposal from a nonsingleton factor.
In increasing dimension through $k$, choose corrections $h_B$ so that

$$
t_B=s_B+\sum_{F\prec B} h_F+\partial h_B
$$

is supported on stopped cells. The first two terms form a relative
cycle, since their boundary is the sum of the $t_F$. The filling
theorem applies by $k+r\le n$ and $k<n$. Drop degree-zero terms of
$h_B$, whose ordinary boundaries vanish. Thus $\partial t_B=\sum t_F$
and the augmentation of $t_B$ equals that of $s_B$.
See [Correction](Space/Correction.lean).

On each stopped cell choose one fixed decision. Cone the decision
chains of the faces from this label, using the empty simplex as the
base for a vertex. The augmented boundary of the cone recovers the
base by two-cut cancellation. Inductively each nonzero output term has
a witness retaining **all** the fixed decisions of its cell, since a
fixed factor persists on every face. Hence the cone adds a decision
present in that same witness. Select a joint corner there and use
safety in its execution to obtain both the size bound and validity.
See [Decisions](Space/Decisions.lean) and [Output](Space/Output.lean).

Finally pull the resulting labeling back to the diagonal of the product
by splitting an ordered face at each of its members, including the split
point on both sides, one coordinate at a time. This preserves the face
relations by cancellation at consecutive split points. On any nonempty
set $U$ of at most $k+1$ proposals, the coefficient of $U$ in its own
diagonal chain is one. For a singleton this is augmentation and
validity. Otherwise evaluate the boundary at $U$ with one label
removed. Validity leaves just the coefficient of $U$ on one side,
and the diagonal coefficient for the smaller set on the other.
Taking $|U|=k+1$ contradicts the size bound.
See [Split](../../Core/Distributed/ExecutionCells/Diagonal.lean) and [Boxes](../../Core/Distributed/ExecutionCells/Boxes.lean).
