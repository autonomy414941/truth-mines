# Arbitrary binary choices at the powers of two

The Results entry points in `TruthMines.Results.DyadicFractions` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Fix an integer $b>1$. For any $S\subseteq\mathbb N$, define the continued
fraction $x_S=[0;d_S(0),d_S(1),\ldots]$ by

$$d_S(k)=\begin{cases} b & k=2^m\text{ for some }m\in S,\\ 1 & \text{otherwise.}\end{cases}$$

For any indexed family $(S_i)_{i\in I}$, the numbers $(x_{S_i})_{i\in I}$
are **algebraically independent if and only if** every $S_i$ is infinite
and every $S_i\mathbin{\triangle} S_j$ with $i\ne j$ is infinite.
This holds over $\mathbb Q$ and separately over the relative algebraic
closures in $\mathbb C$ of the iterated curve periods and the strict
E-values. See `rational_iff`, `curve_iff` and `e_iff` in [Powers.lean](Powers.lean).

In particular, take the full set and the complement of the squares.
Their two continued fractions differ only at positions $2^{m^2}$.
Any pointwise limit of their grid columns along translates tending to
infinity has **at most one** distinction, since the gaps between squares
tend to infinity. Thus no such limit satisfies the separation hypothesis
of [the geometric-grid theorem](../GeometricFractions/README.md).
The common active grid still has ratio two, outside the range of
[the large-gap theorem](../SparseFractions/README.md).

[Main.lean](Main.lean) treats every strictly increasing grid $u_n$ with
$g_{n+1}=2g_n$ for $g_n=u_{n+1}-u_n$. It allows a common background
$a\ge1$ and one other letter $b>a$, provided $2(b-a)^2\ne a^2+4$.
This last condition makes one diagonal entry of a conjugated reflection
nonzero. It holds for every $b$ when $a=1$.

## Proof

Work in the real quadratic field of $\theta>0$ with $\theta(a+\theta)=1$.
Write $z_n=(-\theta^2)^{g_n}$, so $z_{n+1}=z_n^2$.
A tensor $Y_n$ records the prefix matrices through position $u_n$ in
the background eigenbasis, with enough copies for the degree in each
variable. Up to a common scalar the transition on the right is a
tensor of $\mathrm{diag}(1,z_n)$ followed, in slots whose next letter
is $b$, by

$$S(t)=\begin{pmatrix}1+t&t\\-t&1-t\end{pmatrix},\qquad
t=(b-a)/\sqrt{a^2+4}.$$

1. **Finding a recurring equation.** Pass to a pointwise limit of the
   successive digit columns. Shift the limit once to remove all
   transient distinctions. Identify equal rows and set inactive rows
   to zero in the formal tail variables. The remaining rows are
   formally independent by the geometric-grid theorem. Every
   polynomial relation on the original limit consequently has zero
   constant coefficient in the tail variables. A single-coordinate
   form of the Padé elimination argument lifts this vanishing to
   the actual quadratic prefixes along the subsequence. A relation
   at the continued fractions therefore gives a fixed linear form
   vanishing on infinitely many $Y_n$. See [Collapse.lean](Collapse.lean)
   and [Prefixes.lean](Prefixes.lean).

2. **Uniform degree control.** Take a system of maximal rank among
   polynomial equations in $z_n$ linear in the entries of $Y_n$ that
   hold simultaneously infinitely often. For any one equation, Padé
   approximation and the quadratic norm give a replacement of bounded
   degree that preserves all sufficiently late zeros, all identically
   zero coordinates and a chosen nonzero coordinate. Apply this to
   pivot equations. The maximal minors divided by their common factor
   have bounded degree independent of the system. See
   [Shortening.lean](Shortening.lean) and [Bound.lean](Bound.lean).

3. **Rigidity.** Pull the systems back one step at a time through
   recurring columns. The transition on minors is exact after
   removing a common power of the variable. Squaring forces the
   bit counts in each coefficient layer to have the same parity.
   Conjugating this parity reflection by the digit change and a
   triangular matrix reverses the signed weights on the active
   slots. This bounds the spread of a weighted degree by half
   the preceding spread. Iteration and interpolation force invariance
   under both triangular groups on those slots. The remaining
   degree transition forces polynomial degree plus bit count to
   be constant across the support. See [Contraction.lean](Contraction.lean),
   [Rigidity.lean](Rigidity.lean) and [Dynamics.lean](Dynamics.lean).

4. **Recovering rare distinctions.** The two invariances let us pull
   a visit back one step to the very same system. All sufficiently
   late indices are therefore visits. Every infinitely recurring
   column now acts by symmetries of one common solution space.
   Commutators and interpolation separate arbitrary indices using
   their membership in the active subsets. This frees all terminal
   directions independently. The homogenized form vanishes for
   every choice of directions, forcing the original polynomial
   to be zero. See [Reversal.lean](Reversal.lean) and
   [Freedom.lean](Freedom.lean).

Finite changes of a continued fraction act by rational linear fractional
transformations. An eventually constant word has a quadratic value.
These give the converse. Linear factor complexity gives the two
coefficient field extensions by the existing disjointness theorem.
