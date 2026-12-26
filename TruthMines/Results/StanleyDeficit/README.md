# A linear Stanley depth deficit for tensor powers

In [Remark 2.5(3)](https://armj.math.stonybrook.edu/pdf-Springer-final/016-0039-5.pdf#page=5) of [*Betti Posets and the Stanley Depth*](https://doi.org/10.1007/s40598-016-0039-5), Katthän proposes tensoring a nonpartitionable example to amplify the gap between ordinary depth and Stanley depth. Superadditivity of Stanley depth gives a lower bound. The amplification requires an upper bound valid even for decompositions that couple the copies.

## Result

Let $K$ be a nonpartitionable finite pure simplicial complex with $m$ faces including the empty face and $r$ vertices in each facet. Write $R=\Bbbk[K]$ for its Stanley–Reisner ring over any field. Then

$$\operatorname{sdepth}(R^{\otimes n})\le nr-\left\lceil\frac{n}{m}\right\rceil.$$

The factors use disjoint sets of variables. [Solution.lean](Solution.lean) proves this upper bound in `TruthMines.Results.StanleyDeficit.power_bound`. The theorem `linear_deficit` supplies a **fixed constructible** example, valid for every $n$, using [the nonpartitionable complex here](../NonpartitionableBall/README.md). Only combinatorial properties of that example are needed.

For a constructible complex the face ring is Cohen–Macaulay, so its ordinary depth is $r$. Depth adds under these tensor products. Thus the quotient depth deficit is unbounded, already for tensor powers of one squarefree monomial quotient. In particular $n=m+1$ gives a deficit of at least two.

This contradicts the quotient inequality $\operatorname{sdepth}(S/I)\ge\operatorname{depth}(S/I)-1$ discussed in [Duval, Goeckner, Klivans and Martin, Section 3](https://arxiv.org/pdf/1504.04279#page=10). By [Katthän, Remark 2.5(1) and Theorem 3.1](https://armj.math.stonybrook.edu/pdf-Springer-final/016-0039-5.pdf#page=5), the **quotient assertion** of his Betti-poset Conjecture 2.4 would imply that inequality on its own. This also answers that assertion negatively. The argument concerns $S/I$. It leaves the Stanley inequality for the ideal $I$ itself untouched.

The ordinary depth facts and Katthän's implication are published results used externally. See the [constructible inclusion](https://arxiv.org/pdf/1504.04279#page=2) and the [depth additivity discussion](https://armj.math.stonybrook.edu/pdf-Springer-final/016-0039-5.pdf#page=5). The Lean statement establishes constructibility, purity, existence of decompositions and the upper bound on **every** decomposition in the exponent model.

## Why the model covers all Stanley decompositions

Use the fine multigrading from [Herzog, Vladoiu and Zheng](https://arxiv.org/pdf/0712.2308#page=1). For a monomial quotient every nonzero homogeneous vector is a scalar multiple of a single standard monomial. Standard monomials form a vector space basis. The exponents in a Stanley space $x^a\Bbbk[Z]$ are exactly the vectors above $a$ that equal $a$ outside $Z$. Freeness means they are all standard. The direct sum requirement says that each standard exponent is covered exactly once. Conversely such a partition gives a Stanley decomposition. Its depth is the minimum $|Z|$ of its spaces.

[Spaces.lean](Spaces.lean) expresses these conditions for **all** natural exponent vectors. An exponent is standard in the tensor power precisely when its support in each copy is a face. [Support.lean](Support.lean) verifies existence by partitioning by exact support. The later use of squarefree exponents is a restriction of a given decomposition for the purpose of the proof.

## Counting the loss

Consider the grid $K^n$ of squarefree monomials. Each point $w$ belongs to a unique space. Its intersection with the grid is a product of face intervals. In component $i$ the lower endpoint is the support of the base exponent there. The upper endpoint $T_i(w)$ is that support together with the free variables of the component. Freeness makes this upper endpoint a face.

Call a coordinate $i$ bad at $w$ if $T_i(w)$ is not a facet. Fix every component except $i$. If the line has no bad point in its own direction, the intervals cut out on the line yield a partition of $K$ with facets as tops. [Lines.lean](Lines.lean) proves this directly using uniqueness of the owner of each monomial. Thus every directed line contains a bad point in its direction.

There are $nm^{n-1}$ such lines for $n>0$. Hence some point is bad in at least $\lceil n/m\rceil$ directions. [Counting.lean](Counting.lean) counts by an injection, storing the overwritten symbol together with a chosen bad point and its direction. Each bad coordinate costs at least one free variable relative to $r$, and no coordinate contributes more than $r$. Summing these bounds in [Sizes.lean](Sizes.lean) gives a space with the asserted size bound. The zero-fold power also satisfies the inequality.
