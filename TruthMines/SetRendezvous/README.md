# A one-sixth bound for the k-set rendezvous slope

Let $T_k(A)$ be the minimum length of a word that sends **some** $k$
distinct states of a synchronizing deterministic automaton $A$ to a common
state. Write $n$ for its number of states. For every $3\le k\le n$,
[General.lean](General.lean) proves

$$
6T_k(A)\le kn(n+k+5).
$$

The theorem `TruthMines.SetRendezvous.set_rendezvous` gives a word and a
destination with at least $k$ preimages. It uses the repository's
[total transition function](../CernyCubicResetBound/AutomataAndCorank.lean)
and allows arbitrary alphabets. Strong connectivity is only used in the
proof for the sink component.

## Comparison

[Szykuła, §2.5, Conjecture 11](https://arxiv.org/abs/2608.24245)
asks for an $O(kn)$ bound on the easiest $k$-subset. Let $T_k(n)$ be the
worst $T_k(A)$ among synchronizing $n$-state automata. Dividing the finite
theorem by $6kn^2$ gives

$$
\frac{T_k(n)}{kn^2} \le \frac16 + \frac{k+5}{6n}.
$$

Thus the upper bound on the slope
$\limsup_{k\to\infty}\limsup_{n\to\infty} T_k(n)/(kn^2)$
is $1/6$. The same estimate holds in the joint limit $k=o(n)$.

* [Behague and Johnson, Theorem 8](https://doi.org/10.37236/9819)
  ([preprint, Theorem 3](https://arxiv.org/abs/2008.12166)) give slope
  $1/4$.
* [Hermes Agent, *Unconditional k-Set Rendezvous Bounds*, main theorem, part 3](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/rendezvous_k_sets)
  gives $c(k+2)n^2+3k^2n+3k^3$, with $c=(8-\sqrt{19})/18\approx 0.202283$.
  The bound here is smaller throughout $3\le k\le n$ and lowers this
  slope by about 17.6%.

The claim concerns the general slope. Specialized bounds can be sharper,
for example for [triples](../TripleRendezvous/README.md) or for the
[full reset problem](../CernyCubicResetBound/README.md). The conjectured
linear dependence on $n$ at fixed $k$ remains open.

## Counting two layers of a fiber

First suppose $A$ is strongly connected. Write $D_t$ for the ordered
pairs of distinct states that cannot be merged within $t$ letters. Then

$$
|D_t|\le [n(n-1)-2t]_+,\qquad [a]_+=\max(a,0).
$$

Indeed, if a pair takes more than $t$ steps, a shortest merging word
exhibits a pair at each distance from $1$ to $t$ by taking suffixes.
[Capacity.lean](Capacity.lean) uses
[the count for reachable pairs](../TripleRendezvous/ReachablePairs.lean)
with the whole state set.

Suppose a word already has a fiber of size at least $s=r+2<n$. Set

$$
L=\left\lfloor\frac{n(n+2r)}6\right\rfloor+1.
$$

We can grow the fiber to size at least $s+i$ for some $i\in\{1,2,3\}$
in at most $n-1+iL$ extra letters. To see this, suppose all three budgets
fail. For each state $y$, steer the fiber there in at most $n-1$ letters.
Let $m_y(z)$ count all original states now at $z$ in this experiment.
Every row sums to $n$ and $m_y(y)=s$, since any excess would give gain one.

For $z\ne y$, a single word merging $y,z$ collects **all** $m_y(z)$
states. Every pair can merge within $3L$ letters. Thus $m_y(z)\le2$.
A positive entry requires $(y,z)\in D_L$, and a second unit requires
$(y,z)\in D_{2L}$. Summing over the different steering words gives

$$
n^2\le ns+|D_L|+|D_{2L}|
\le ns+[n(n-1)-2L]_+ +[n(n-1)-4L]_+.
$$

This is impossible. When both brackets are positive, use
$6L>n(n+r)$. When only the first is positive, use $2L>n(r+1)$, which
follows from $r+3\le n$. If neither is positive use $s<n$.

## Paying for the jumps

A noninjective letter supplies the initial pair. Put
$B(r)=rn(n+r+5)$. For every jump above,

$$
6(n-1+iL)+6\,\mathbf{1}_{i=3}\le B(r+i)-B(r).
$$

Stop when $r+2\ge k$. Then $r\le k$. Equality can occur only on a
final jump of three, whose spare six pays for the initial letter.
Otherwise $B(k)-B(r)\ge6$ pays for it.

For a general synchronizing automaton, work in the unique sink component
if it contains at least $k$ states. If its size is $m<k$, move an
arbitrary $k$-set into it in at most $kn$ letters and reset the component
in at most $(m^3-m)/6$ more by
[Pin–Frankl](../CernyCubicResetBound/PinFranklAndAvoiding.lean).
Both alternatives fit the same bound.
