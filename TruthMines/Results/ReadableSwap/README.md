# Space for obstruction-free set agreement on readable swaps

[**`TruthMines.Results.ReadableSwap.lower`**](Solution.lean) (specified as `Claim.lower` in [Statement.lean](Statement.lean)) proves that a deterministic
one-shot $k$-set agreement algorithm among $n$ processes using $r$ readable
swap objects satisfies

$$
n < (k+1)(k+3)(r+1)^2.
$$

This gives $r=\Omega_k(\sqrt n)$ for every fixed $k$, including $k>1$.
Object contents and private states can have unbounded domains. Any
finite proposal alphabet with more than $k$ values suffices. Build the
proof with `lake build TruthMines.Results.ReadableSwap.Solution`.

[Ovens, *The Space Complexity of Consensus from Swap*, §6](https://arxiv.org/pdf/2305.06507v2#page=23)
reports that no nonconstant lower bound was known for this problem
with $k>1$. Theorem 10 in the same paper gives $\lceil n/k\rceil-1$
for **swap-only** objects. Its erasure argument relies on processes
overwriting what they observe. A read can see an earlier decision
without disturbing the evidence for the next process. The paper's
Theorems 18 and 22 concern consensus with bounded object domains.
See also the [JACM version](https://doi.org/10.1145/3631390).
For $k=1$ the square-root order goes back to
[Fich, Herlihy and Shavit](https://cs.brown.edu/people/mph/FichHS98/p843-fich.pdf).
Improving that exponent for consensus remains open.

## Schedules and cells

[Statement.lean](Statement.lean) considers just the schedules in which
everyone invokes before anyone takes an instruction. Invoking sets up
a private state determined by name and proposal. The initial bank is
fixed. A read-only instruction can inspect the whole bank. A swap
replaces a single entry with a value chosen before the instruction and
gets the old value of that entry. A process can finish by running alone
after every finite prefix. At each prefix at most $k$ different decisions
occur and each is one of the initial proposals.

The proof uses the [register argument's](../SetAgreement/README.md)
product cells, ordinary boundary over $\mathbb F_2$, and final parity
obstruction. A cell has a common bank and a finite nonempty factor of
private states for each process. The sum of the factor sizes minus one
per process is its degree. A factor can be vertical, allowing any of its
states, or active, a directed swap with two endpoints. Active swaps at
each address have distinct priorities used only to describe faces.
A boundary term cuts one state from a nonsingleton factor.

To handle the old values returned by swaps we allow **retirement**.
A retired coordinate places no condition on that process's state in a
witness execution. The proof never schedules that process from the
retired state. For every choice of the vertical coordinates, all live
private states together with the sources of the active swaps must be
possible simultaneously at the specified bank. We also track which
boxes of proposals can supply such executions.

Cutting the source of an active swap commits it and makes all lower
competitors at its address vertical. A swap that keeps its response
must have no lower competitor and records the actual old value.
Consequently, among the lower competitors made vertical at most
one might need to take a step to reach a chosen live target. Execute
that swap first if necessary. Those with retired targets can simply
be omitted. The winning swap then restores the required bank. If
there was a lower competitor, the winner retires, so its changed
response causes no inconsistency. This proves closure under cuts.
See [Cells](Cells.lean), [Returns](Returns.lean) and [Faces](Faces.lean).

## Moving through the addresses

Call a slot covered at stage $s$ if at least $s(k+1)$ processes are
**fixed** at live states poised to swap there. Stage $s$ permits a
cell with a fixed decision or a cell satisfying both of the following.

* At least $r+1-s$ slots are covered.
* Every active swap is at a covered slot.

Begin at $s=r+1$ on the initial cells for boxes of proposals of degree
at most $k$. There are no active swaps. At $s=0$ only cells with a fixed
decision qualify. Each stage condition passes to faces. Consider a
cell $x$ at stage $s>0$ which does not yet satisfy stage $s-1$. Its
covered set $J$ has exactly $r+1-s$ members. Each face that still
needs to move has the **same** covered set, and the same bank outside
$J$. See [Cover.lean](Cover.lean).

At a given stage construct a correction $H(x)$ of degree one higher
in increasing order of degree. Use zero for cells already advanced.
Write

$$
z_x=x+H(\partial x),\qquad F(x)=z_x+\partial H(x).
$$

Then $\partial z_x=F(\partial x)$ is already advanced. A term of
this boundary either has a decision or has enough fixed writers at an
address outside $J$ for the next stage. We call either event an escape.
Below, all the old slots in $J$ keep at least the next quota of fixed
writers and all steps stay inside $J$. Thus an escape suffices for
advancement.

1. For each slot of $J$, open one common fixed writer above all current
   priorities in $z_x$, commit its swap and retire it. Every term now
   has the same bank, with all remaining factors vertical.
2. Run a batch of $r(r+1)(k+1)+1$ common fixed live processes, one at
   a time. Stop each at a decision or just before a swap outside $J$.
   The bank stays common, so every term can follow the same path.
   Without a decision the pigeonhole principle forces an outside
   address with at least the next quota.
3. Each step opens a prism over the chain. Its boundary consists of
   the source chain, the destination chain and the prisms on the
   boundary. The last terms still escape because no step moves a
   process already decided or poised outside $J$. Summing the prisms
   gives $H(x)$. This proves that $F(x)$ advances and
   $\partial F(x)=F(\partial x)$.

See [Prism](Prism.lean), [Motion](Motion.lean), [Sweep](Sweep.lean),
[Solo](Solo.lean), [Batch](Batch.lean), [Rim](Rim.lean) and
[Correction](Correction.lean).

## Why the same workers are available over the whole chain

Order the fixed writers at each address by process name, starting
at rank zero. For $d=\dim x$, choose writer $d$ for each slot of $J$.
The correction of $x$ protects the original fixed writers whose ranks
are in

$$
[d+1,\ s(k+1)+k-d).
$$

Taking a face can increase an old writer's rank by at most one.
Hence the corrections on the faces still protect rank $d$ as well
as all the ranks in this interval. At least $(s-1)(k+1)$ writers per
slot remain protected by $x$.

For the solo batches take all fixed live processes except the first
$s(k+1)+k$ writers at each address. These eligible lists can only
grow on a face. Use batch number $d$ from the ordered list, reserving
all later batches. The earlier face corrections therefore leave this
batch available. See [Ranks](Ranks.lean) and [Roster](Roster.lean).

At most $k$ workers initially lack a fixed live state. Each stage
charges at most $r+1$ more per dimension, counting retiring cover
writers and the one process currently taking a solo step. With
$h=k+1$, even the conservative supply

$$
k+h(r+1)^2+r\big((r+1)h+k\big)+h\big(r(r+1)h+1\big)
$$

suffices. The last two terms exclude the protected writer lists
and provide all batches. [Budget.lean](Budget.lean) bounds this sum
by the polynomial in the theorem.

## The contradiction

Compose the maps through all stages. They preserve the augmentation
and work uniformly over restrictions on proposals. On a cell with a
fixed decision, cone the labels of its faces from that decision.
Every resulting set of labels has a witness in which all those
decisions occur together, since fixed decisions persist under cuts.
The induced labeling of input boxes satisfies validity, commutes with
the augmented boundary and has at most $k$ labels in each term.
The [product-box parity theorem](../../Core/Distributed/ExecutionCells/Boxes.lean) forces
at most $k$ possible proposals, a contradiction. See [Stages](Stages.lean),
[Initial](Initial.lean), [Decisions](Decisions.lean) and [Lower](Lower.lean).
