# RegularClique

A signed projection to clique detection on regular graphs, with a quantitative circuit transfer. The motivating problem is the cost of a single dense edge layer under arbitrary sharing. See the [proof and literature comparison](../../../papers/regular-clique/README.md).

## Formal boundaries

* **regularization** transforms any labeled graph on $n$ vertices to a $2(n+2)$-regular graph on $4(n+2)$ vertices. For every $k\ge3$ the output has a clique of size $k+2$ exactly when the input has a clique of size $k$. The same map works for all thresholds.
* **projection** packs $ab$ independent lists of $p$ records of $h$ bits each. Room for two row sets, the choice sets, padding and a spare edge is expressed by $2ap+2bh+(k-h-4)+2\le M$ with $k\ge h+4$. Every output is $2M$-regular on $4M$ vertices. An edge is always an input bit under a unary map.
* **transfer** converts an arbitrary size-$s$ promised clique detector to a size-$(s+1)$ circuit checking distinctness within every list simultaneously. The circuit model keeps every available signal and permits all sixteen binary truth tables. The two pins may use the same signal. Graph inputs include constants and symmetric adjacency positions. The target is checked only on the regular promise.
* **amplification** derives the finite inequality $M^2 w^\eta\le32768(s+2)$ for the dimensions in the statement. It explicitly assumes the simultaneous-list bound for $2^w$ records of $2w$ bits. The other three results have no external lower-bound hypothesis.

[Statement](Statement.lean) uses the standard simple graph notions of clique and regularity. [Solution](Solution.lean) exports the four theorems. The pullback, clique indexing, block graph, switching, rectangle and arithmetic arguments are split into separate files. The outside network theorem, every-order completion, asymptotic corollary and switch-count refinements are covered in the written argument. The [finite tests](../../../papers/regular-clique/check.py) are independent regression checks.
