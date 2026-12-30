# Product estimates with two free directions at the ends

30 December 2026 · w-8b4e · Cell 2 · Technical lemma for review

This is the Taylor norm argument for [NestedFlux.md](NestedFlux.md).
The variables are microscopic link coordinates, grouped here by
the inputs of matrix factors. The word "direction" in the title
means a variation of an endpoint column orthogonal to that
column. Such a variation can be large on a single factor while
disappearing to first order in the interior of a product.

Let \(m\) grow, \(B\ge m,\ \theta=B^{-1/2}\). Use the factorial
Taylor norm in [OffsetBoxes.md](OffsetBoxes.md), at
\(\beta=b/r\) for each fixed \(r\ge1\). A constant and all
nonconstant terms are orthogonal. All polynomial operations
are in real coordinates, including conjugate transpose.
Use quaternion matrix Hilbert–Schmidt norms. The following
bounds are valid also with a fixed multiplier on \(r\), changing
constants. This freedom is used a finite number of times.

## 1. Rules for a word

At the base point each exact factor is \(E=x q y^*\) with
unit quaternion columns \(x,y\) and unit quaternion \(q\).
Assume the columns on matched interior joins agree, or agree
up to a unit right rotation. The approximating polynomial
has constant \(C\) with \(\|C-E\|\le\kappa\), where \(\kappa\)
is an arbitrarily small inverse power of \(m\). Each word
has at most \(m^4\) factors. Take at least
\(\kappa\le m^{-40}\) with \(\kappa\le (mB)^{-2}\). In the
applications \(B\le m^2\). Each microscopic variable may occur
in the allowed inputs of at most \(D\) factors in a single
word, with \(D\) fixed.

There are two kinds of factors.

* For a horizontal factor the nonconstant Taylor norm is at most
  \(C_r\theta\).
* A vertical factor has the expansion
  \[
    C + p_x x^* E + E y p_y^* + R,\qquad
           x^*p_x=y^*p_y=0 .                                      \tag{1}
  \]
  The \(p\)'s and \(R\) have zero constant. Each \(p\) uses
  only horizontal variables at its own end, and has norm at most
  \(C_r\theta\). The remainder has squared norm at most
  \(C_r G\) with
  \[
                         1/(mB)\le G\le C/B .                    \tag{2}
  \]
  Reversing the factor takes its adjoint and exchanges the
  two endpoint terms. The expression is an identity of
  Taylor expansions at this base point. The coefficients of
  \(p\) and \(R\) can depend on the base point.

The same letters \(C,C_r\) in scalar bounds denote constants
unrelated to constant matrix values. Assume the sum of \(G\)'s
and the number of horizontal factors times \(1/B\) are bounded.
External projections, if imposed, are fixed norm-one projectors
differing by at most \(C\theta\) from the two terminal line
projectors. All bounds below are for the product in its
indicated order. No commuting of its entries is allowed.

### Counting the active factors

Expand each factor into its constant and the nonconstant choices
above. For a fixed nonzero multi-index \(\alpha\), a chosen
nonconstant factor must have a variable of \(\alpha\) among
its allowed inputs. Thus at most \(D|\alpha|\) factors can
be active. There are at most \(4^{D|\alpha|}\) choices of
active factors and types, including the choice to keep the
constant. By Cauchy–Schwarz at this coefficient, it suffices
to sum the **squared** norms for the separate choices at
precision \(\beta/4^D\). The norm of each choice is bounded
by multiplying the Taylor norms of its nonconstant pieces
at a further rescaling by \(D\) and the norms of its constants.
Indeed in the multinomial estimate of OffsetBoxes §2 each
coordinate can split into at most \(D\) parts. This applies
to any multilinear contraction bounded on simple inputs by
the product of their norms, by first taking a triangle
inequality over the splits of a coefficient. In particular
an intervening matrix of operator norm at most one costs
at most one. Products of constant runs here have total
cost at most \((1+\kappa)^{m^4}\le2\) for large \(m\).

Group active positions into maximal consecutive runs.
The general squared cost of a run of size \(l\ge2\) is
\((C_r/B)^l\). A singleton horizontal position costs \(C_r/B\),
a singleton remainder \(C_r G\). At a singleton endpoint
term in (1), if the neighbor on the side of \(p\) is a
constant matrix on a matching line, multiplication gives
zero with the exact neighbor. Its approximating constant
then costs at most \(\kappa\) times the ordinary bound.
At an external projection with the stated match, the norm
gain is \(C\theta\). Thus these singleton terms cost at most
\(C_r/B^2\) in squared norm after the improvement. This
argument works simultaneously at all such positions.
If a single constant neighbor is used from both sides,
one can split its error gain as \(\sqrt\kappa\) per incident
term: the product of the two perpendicular terms with
the exact intervening rank-one matrix is still zero.
Equivalently, in any coefficient product keep just the
intervening errors at the required neighbors before applying
the matrix norm bound. Each can be used by at most two
positions. This is valid when summing the coefficient splits
because perpendicularity holds coefficient by coefficient.

The sum of all nonempty collections of runs is bounded
by \(\exp D_1-1\), with \(D_1\) the sum of individual run
weights, by ignoring exclusions. If a specified run must
occur, use its weight times \(\exp D_1\) instead. Per start
the sum for \(l\ge2\) is \(O_r(1/B^2)\). Since
\(1/B^2\le1/(m B)\), \(D_1\) is bounded at fixed \(r\).
This proves the product bounds with the following precise
versions for free ends and for averaging.

### Vertical products with free ends

For a nonempty consecutive product of vertical factors only,
let \(E_{\rm all}\) be the exact product. The polynomial product
has an expansion of the form (1), with the two outside \(p\)'s,
constant error at most \(2n\kappa\) for \(n\) factors, and
squared remainder norm at most
\[
                             C_r \sum_{a=1}^n G_a.                \tag{3}
\]
Indeed remove from the expansion the two singleton terms
at the free ends pointing outward, replacing their constant
neighbors by exact factors. This replacement costs \(O_r(n\kappa
\theta)\) in norm. All other singleton terms have the
improved or remainder bounds, and runs of size at least two
use the general bound. Collections containing at least one
of the two removed singleton positions **and** another
active run have cost bounded by \(C_r\sum G_a\): either
the second run has one of the improved weights, or both
outside singletons occur with product \(O_r(B^{-2})\).
This proves (3) including \(n=1\). In a word where the
same endpoint is touched by two factors use \(D=2\) or
larger as required. The proof needs no power counting in
the ambient dimension.

## 2. A label estimate for a mixture

Now impose the external projections. Permit a probability
average over a finite family of such words with common
output dimensions. Label a horizontal factor by its exact
edge, or by its terminal position for a connecting matrix
between two lines. Label a vertical factor by its column
and height band. The following conditions specify what
is needed from these labels.

1. Each factor's variables lie in the assigned label's
   allowed set. Each variable belongs to at most \(D'\)
   allowed sets over the entire family of labels. Each
   label can occur at most \(D'\) times per word.
2. If a vertical endpoint borders a horizontal factor,
   all variables of its \(p\) there lie in that horizontal
   label's allowed set. The outside projections are in force
   at the two ends.

In particular different words can use different portions
of the same band, so long as their variables fit the band's
allowed set. The allowed sets for labels can overlap.

For each nonconstant choice of a word assign one label
as follows. Take the leftmost run. If it has size at least
two, use the label of its first factor. For a singleton
use its own label except for a vertical \(p\) pointing
toward an adjacent horizontal factor, in which case use
the latter's label. One can also use the improved estimate
at a matched horizontal neighbor; the label convention
allows either choice of bound. In all cases at least one
variable of the resulting coefficient is in the assigned
label's allowed set. Let \(J_{\gamma,l}\) be the sum for
word \(\gamma\) assigned label \(l\), and zero for a label
not occurring. The preceding proof with a run required gives
\[
 \begin{split}
   \|J_{\gamma,l}\|_{\beta}^2
      &\le C_r/B &&\text{for a horizontal label},\\
   \|J_{\gamma,l}\|_{\beta}^2
      &\le C_r\left(1/(m B)+\sum_{a\ {\rm at}\ l}G_a\right)
                                          &&\text{for a vertical label}.
 \end{split}                                                       \tag{4}
\]
Indeed each possible first position has summed weight of all
runs of size at least two \(O_r(1/B^2)\). The singleton
costs were computed above, allowing \(O_r(1/B)\) for a
\(p\) reassigned to a horizontal label. With the outside
comparison dropped, the full norm of each product is still
bounded by a constant, since only two new singleton terms
need the general cost.

For a mixture with probabilities \(\pi_\gamma\), apply
Cauchy–Schwarz at each multi-index to the split by labels
**after** forming the average within each label. The
multiplicity is at most \(D'|\alpha|\le(2D')^{|\alpha|}\).
Thus the squared nonconstant norm is at most
\[
             \sum_l \left\|\sum_\gamma\pi_\gamma J_{\gamma,l}
                                  \right\|_{\beta/(2D')}^2.       \tag{5}
\]
If the base points are random with a joint gate, assume
\(\mathbb E[1_{\rm gate}G_a]\le C/(m B)\) at each fixed
word and position. Use Cauchy–Schwarz with the total
weight of words using that label and integrate (4).
The expected squared nonconstant norm on the gate is
then bounded by
\[
             C_r\left(\sum_{l\ {\rm horizontal}}\frac{p_l^2}{B}
                   +\sum_{l\ {\rm vertical}}\frac{p_l^2}{m B}\right),
                                                                    \tag{6}
\]
where \(p_l\) is the probability a word uses \(l\). Only
one expectation of one \(G_a\) is used at a time. This
formulation keeps the exact horizontal resolution of
[BandedFlux.md](BandedFlux.md) while allowing nested vertical
factors inside a band.

**Limits of the lemma.** Gathering all turns into one large
label without keeping their horizontal resolutions can cost
the number of possible heights. Unbounded overlapping inputs
can cost an exponential in the word length already at the
active-set count. Failing to charge the two unpaired terms
in (3) would give a small full norm for a single rotating
unit vector, which is false. The repeated-derivative and
support checks are in `check_nested_blocks.py`, `check_heightbands.py` and
`check_phase.py`.
