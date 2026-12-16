# A superlinear saving for Eulerian synchronization

Let $A$ be a synchronizing complete deterministic finite automaton with
$n\ge2$ states. Suppose there are strictly positive letter weights such
that each state has equal total incoming and outgoing weight, counting
edges with multiplicity. With $m=1+\lfloor\log_2(n-2)\rfloor$, using
$m=1$ for $n=2$, we prove

$$
\operatorname{rt}(A)\le (n-2)(n-m)+2^m-1
                     =n^2-n\log_2 n+O(n).
$$

The main theorems are `pseudo_eulerian_reset_bound` and its ordinary
Eulerian specialization `eulerian_reset_bound` in [Bound.lean](Bound.lean).
The latter assumes indegree equal to alphabet size at every state.
Neither needs a separate connectivity hypothesis. Multiplying all
letter weights by a positive constant changes nothing.

## Comparison

[Kari, Theorem 3](https://perso.ens-lyon.fr/eric.thierry/Graphes2010/roadcoloring-kari.pdf)
proved $1+(n-2)(n-1)$ for Eulerian automata.
[Steinberg, Theorem 4 of the preprint](https://arxiv.org/abs/0910.0410)
proved the same for pseudo-Eulerian automata. See also
[Volkov, A6](https://arxiv.org/abs/2508.15655).
Our bound improves on this for every $n\ge5$. It leaves the leading
coefficient open. Binary examples in
[EulerianBinary](../EulerianBinary/README.md) and
[EulerianRotation](../EulerianRotation/README.md) require $n^2/2-O(1)$.

## Proof

Fix a length $1\le L<n$. Call a set flat if every word of length at
most $L$ preserves its size under inverse image. If no such word grows
the set, it is flat. Indeed the weighted average of the cardinalities
after one inverse letter is the current cardinality. Positivity forces
equality for every letter whenever none grows it. Iterate this argument
through all short words.

1. For $0\le i\le L$, let $V_i$ be the space of real functions on the
   states whose sum is unchanged under pullback by every word of length
   at most $i$. If $V_i=V_{i+1}$, the space is invariant under letter
   pullbacks and the sum stays fixed under every word. A reset word
   contradicts this for any nonempty proper set indicator in $V_L$.
   Consequently if there is any nontrivial flat set then
   $\dim V_L\le n-L$.
2. A subspace of dimension $d$ admits an injective projection on
   $d$ coordinates. Hence it contains at most $2^d$ indicators. There
   are at most $2^{n-L}-2$ nontrivial flat sets, including the case
   when there are none.
3. Start with a fiber of one letter containing at least two states and repeatedly
   choose a shortest word growing the current fiber by inverse image.
   For an extension of length $k>L$, each of its first $k-L$ backwards
   steps starts at a flat set. These sets are distinct since the
   remaining shortest extension lengths strictly decrease. Different
   extensions charge different sizes. Thus **the total excess over
   $L$ per extension** is at most $2^{n-L}-2$ across the entire word.

There are at most $n-2$ extensions. This yields
$1+(n-2)L+2^{n-L}-2$ in `delay_bound`. Choose $L=n-m$. The choice
$m=1$ recovers the classical estimate. Increasing $m$ by one changes
the bound by $2^m-(n-2)$, giving the stated minimizer.

The use of the whole family is essential to this estimate.
[Szykuła and Vorel](https://arxiv.org/abs/1604.02879) exhibit subsets
requiring $n-1$ letters for a single extension.
