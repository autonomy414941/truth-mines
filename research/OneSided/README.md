# One-sided small divisors at a critical degenerate horizon

## Geometry

Use the smooth five-dimensional stationary rotating zero-mean
vacuum horizon with non-gradient horizon form, compact connected
orientable cut and affine constant first trace gauge of
[Critical](../Critical/README.md). Use its positive side and notation.
Suppose the stationary projection $S$ on the cut is **dense** in a
two-torus. As in [Dense](../Dense/README.md), assume
$$
       q_*\ge0\quad\text{on }\operatorname{Ann}(S),\qquad
       q_1>0\quad\text{on its nonzero equality covectors}.         \tag{1}
$$
Here $q_*$ is the limiting angular form with the radial shift
subtracted, and $q_1$ its first transverse correction. Thus the
inequality $|\xi(K)|^2\le c\Gamma|\xi|^2$ is allowed to be sharp.
The strict case is already known, so suppose equality occurs.
In particular $K,S$ are independent elements of the torus algebra.

Write $m,n$ for the real frequencies of the Lie derivatives along
$S/c,K/c$ on a torus character $j$ (eigenvalues $im,in$). Put
$$
     v=|n|,\qquad P=-mn,\qquad
     \rho=r/\Gamma=e^{-s},\qquad x=e^{s/2},\qquad y=\rho v.
$$
The angular metric, shift and lapse coefficient are $(\gamma,h,F)$
in
$$
       g=2du\,dr+r^2 Fdu^2+2r h_i\,du\,dx^i+\gamma_{ij}dx^i dx^j,
                 \qquad T=\partial_u+S .
$$
At $u=0$ write $U_j=(b_j,w_j,f_j)$ for the nontrivial characters
of these three fields. Take $L^2$ norms on a full cut at fixed
$s$ in the fixed horizon metric.

## Theorem

There is $D>0$ determined by the limiting data and their first
normalized transverse derivatives such that
$$
             \liminf_{\substack{|m|\to0\\ mn<0}} |mn|>D           \tag{2}
$$
suffices for $\partial_u$ and the entire section torus to act
isometrically on a smaller positive collar. **No condition** is
imposed on the divisors of the other sign. In particular one side
of the rotation slope may have rational approximations of arbitrarily
high order. The same $D$ works for $S=\Lambda S_0$, $\Lambda\ge1$,
at fixed data and fixed line with initial speed $S_0$.

There is a more general sufficient condition. Fix any $0<p<D$.
It suffices to test just the characters with $v$ sufficiently
large and $0<P\le D$, as follows. There are constants $a>0$,
$0<d<M$ depending on the data and $p$ such that it is enough
to have the following estimates at sufficiently large $s$, uniformly
in the indicated characters:
$$
 \begin{array}{ll}
  p\le P\le D:\quad &
     \|b_j(s)\|_2\le C e^{-a\sqrt v}
                       \quad\text{only when }d\le y\le M,\\[2mm]
  0<P<p:\quad &
     \|U_j(s)\|_2\le C \exp[-a\min(x\sqrt P,v)].
 \end{array}                                                       \tag{3}
$$
For example, if the lower limit in (2) is positive, the **first
line alone** suffices for a suitable $p$. In that line a Gevrey
order strictly below two along $K$ on just the indicated moving
band is enough. One can instead use order two with a sufficiently
small derivative constant. Neither radial derivatives nor high
derivatives of $h,F$ are tested in this case.
In the second line the required rate in $x$ tends to zero as
$P\downarrow0$, and the exponent never exceeds $av$ in absolute
value. An analytic bound of sufficient width in the $K$ direction
on this small sector suffices without any arithmetic condition.

## Proof guide and scope

1. [Forms](Forms.md) derives a bound with angular multiplier
   proportional to $\rho$. It has no order-$v$ loss and closes
   at **all** characters with $mn\ge0$. The multiplier in
   [Dense](../Dense/Characters.md) is still useful with $mn<0$.
2. [First decay](First.md) obtains one positive, possibly very
   small exponential rate in $x$. For very small $P$ a change in
   the weight costs at most a constant times $\min(x\sqrt P,v)$.
   Its cost on the source can be paid using the second line of
   (3) and the quadratic vacuum error together.
3. [Improvement](Improvement.md) raises the rate to the threshold
   needed for [dense critical continuation](../Dense/Improvement.md).
   The upper loss in changing rates is made small by restricting
   the character-dependent correction to small $y$. On the
   complementary bounded interval the angular metric in (3)
   suffices. The earlier argument then gives exact invariance.
4. [Examples and checks](Examples.md) constructs the one-sided
   arithmetic on actual vacuum data and describes the algebraic
   checks.

The first assertion is a smooth theorem, with no a priori decay
assumed beyond smoothness. For other slopes (3) contains additional
hypotheses. The result uses the smooth jets of
[Chruściel](https://arxiv.org/abs/2612.43415) and
[the joint intrinsic jets](../IntrinsicJets/README.md), the latter
using [Zhou v2](https://arxiv.org/abs/2611.11495v2). The proof of
the PDE and geometric results is on paper. Negative limiting
angular form as at an actual extremal doubly spinning ring and
the further global timelike continuation problem are outside
this result. No unconditional smooth rigidity claim is made.
