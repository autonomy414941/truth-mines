# An ordinary lower limit of two and all seven electric lines from positive overlap

30 December 2026, w-8b4e. Paper theorem for review. Homogeneous
periodic four-dimensional SU(2) Wilson lattice. Use the conventions
in [RecurrentSlabs](RecurrentSlabs.md) §2. The thermal probability
q and the ordinary defect D are different, as in [Flux](Flux.md).
Write \(n=L/2\) for even \(L\ge4\).

## 1. Results

Unconditionally as \(b\to\infty,\ (\log L)/b\to0\),
\[
 \boxed{\displaystyle
         \liminf R(n)\ge2,\qquad
         \liminf D\ge\tfrac12\log 2=0.34657359\ldots .}                     \tag{1}
\]
In particular for each \(d<\tfrac12\log2\) there is a
\(c_d>0\) such that \(D\le d\) requires \(L\ge e^{c_d b}\)
for sufficiently large b. There is no claim that \(c_d\)
reaches \(3\pi^2/11\). This strengthens the ordinary bound in
[ExponentialExclusion](ExponentialExclusion.md).

More generally fix \(M<\infty,\ a>0,\ w_0>0\). For sufficiently
large L, with constants depending only on those three bounds,
\[
 \begin{split}
 b\ge A\log L,\quad R(n)\le M,\quad Lg_0\ge a,\quad w\ge w_0
 \quad\Longrightarrow\quad
 \boxed{\displaystyle
      g_I\le\frac{C}{bL}e^{-c\sqrt{bLg_0}}\quad(I\ne\varnothing).}           \tag{2}
 \end{split}
\]
Here \(g_I\) is the lowest deficit of \(1-P\) in electric sector I,
while \(g_0\) excludes the vacuum in the neutral sector. The overlap
w uses the minimum of the four slice densities defined there.
In particular the leading lines in all seven nontrivial characters
are simple and have zero momentum. Along (2), as L grows,
\[
       R(n)\ge R(L)\ge8-o(1),\qquad
       D\ge\tfrac12\log8-o(1),\qquad q\ge4/M-o(1).                         \tag{3}
\]
These follow by raising the eight leading eigenvalues to the power
L and using that four are odd on a given bit. All bounds concern
actual physical transfer traces. None presuppose convergence to
a continuum transfer.

## 2. A comparison valid at arbitrarily long time

On the spatial cube, for any integer \(t\ge4\), let \(X_t,Y_t,W_t\)
be the traces of \(P^t\) **per character** of Hamming weight 1,2,3,
respectively. Then
\[
       X_t\ge W_t,\qquad X_t+W_t\ge2Y_t,\qquad
              X_t\ge\max(Y_t,W_t).
\]
Indeed fix bit 1 odd, and insert spectator signs on bits 2 and
3 as in Flux (2). A sign on one spectator gives \(X_t-W_t\),
and signs on both give \(X_t-2Y_t+W_t\). Both are nonnegative
by using axis 1 as time. In that geometry the spatial lengths
are \(t,L,L\), the spectator signs are static plaquette signs
in the split spatial weights, and the odd projection on the
old time axis commutes with the new transfer. This argument
requires no permutation of t with an equal side. Let t tend to
infinity at the fixed cutoff, taking t-th roots. It follows that
\[
                         g_{\{1\}}\le g_I\quad (I\ne\varnothing).           \tag{4}
\]
This is a comparison of leading eigenvalues. Merely knowing
positivity of the eight time-direction twisted traces would
not imply it.

## 3. Making the three site rules agree

First assume \((\log L)/b\to0,\ L\to\infty\) in (2). Use three
grids of RecurrentSlabs §2, with the same J and origin, one
for each choice of irregular axis. The rule in this paragraph
is the reason for allowing lengths three. Put \(l=L/2,\ u=N/2\)
and write \(l-u=2t+s\) with \(s\in\{0,1\}\). Along the irregular
axis use a first half of
\[
                    u-t-s\text{ ones},\quad s\text{ twos},
                              \quad t\text{ threes},
\]
and reflect to the second half. It has the required physical length
and initially at least \(u/2\) ones for large L. Thus in the whole
box of abstract radius \(u/2\) about zero the three grids are the
same physical unit grid. This is stronger than merely placing the
base vertices at the same point.

On the intersection G of the three events \(\Omega_J\), take the
three unit winding products \(U_i\), each on its own irregular axis,
based at zero. Each uses \(C_{\rm top}\) top steps. We have
\(\zeta(G)=1-o(1)\). For two inputs in G at Euclidean distance T,
the mixed site variables at the common base point constructed by
[MixedFibers](MixedFibers.md) (1) are **identical** across these
three grids. Indeed their backward stencils fit in radius
\(16s_J<u/2\), the base coordinates and the physical links agree,
and all site and link operations on those stencils are the same.
At the other end of each winding the same site variable returns
by periodicity along the chosen axis.

For \(T\le c\sqrt{s_J}\) the common variable has length at least
\(1/2\) by MixedFibers (13). Normalizing this variable gives a
single relative frame for comparing the three winding holonomies,
each up to \(C T/\sqrt{s_J}\), by (11) and telescoping. For
larger distances use the diameter bound. In particular the seven
coordinates of [JointWindings](JointWindings.md) §2,
\[
       a_i=\operatorname{Re}U_i,\quad
       b_{ij}=\operatorname{Im}U_i\cdot\operatorname{Im}U_j,\quad
       T_*=\det(\operatorname{Im}U_1,\operatorname{Im}U_2,
                                               \operatorname{Im}U_3)
\]
all have price \(C/\sqrt L\) on G. Each is invariant under a
simultaneous conjugation. The same conclusion would fail for
arbitrary independent changes of frame. Their respective characters
under center sheets are precisely the seven nontrivial ones.

Extend these seven functions separately to the full noisy slice
with their stated symmetries and ranges in \([-1,1]\), as in
MixedFibers §5. For these extensions the unit-triple inequality
\[
                     \sum a_i^2+2\sum b_{ij}^2+T_*^2\ge1
\]
holds on G by expansion of the Gram determinant. In particular
the triple coordinate cannot simply be discarded, as the three
quaternion units show. The vacuum probability of G is at least
\(w_0-o(1)\), so some one of the seven functions f has
\(E_\mu f^2\ge w_0/11\) for large L.

## 4. From one charged signal to the whole band

Since \(|f|\ge f^2\), the absolute value has mean at least
\(w_0/11\). It is neutral and has price \(C/\sqrt L\).
Using the noisy-slice Poincaré inequality at gap \(g_0\) and the
exponential iteration of [SquareExclusion](SquareExclusion.md)
§7 gives
\[
       \Pr_\mu\{|f|\le w_0/22\}\le C e^{-c\sqrt{bL g_0}} .
\]
Clip \(22 f/w_0\) to the unit interval symmetric about zero.
Its gradient is supported on this small-value set and bounded
by \(C/\sqrt L\). The conditional expectation given the physical
slice has squared norm tending to one, by the conditional Gaussian
variance inequality. The one-step Gaussian Gram inequality gives
Dirichlet cost at most \(C e^{-c\sqrt{bL g_0}}/(bL)\) for this
trial of a nonempty character. This proves the desired bound for
at least one character and hence, by (4) and symmetry, all three
singletons.

To cover the other four characters take normalized real leading
singleton eigenfunctions in the vacuum probability representation.
For each, the absolute value is neutral with variance at most
the singleton deficit divided by \(g_0\), hence tends to one in
mean square. For any selected subset use the signed minimum
of [NeutralHeat](NeutralHeat.md) (4). Its norm tends to one, it
has the required character, and its Dirichlet form is at most
the sum of those of the factors. This proves the estimate in
(2). Simplicity follows from the quarter-gap lemma there. Each
singleton has zero momentum by the singleton sign argument of
w-3e71, *Noisy planes VII–VIII*. The signed minima therefore
have zero momentum and their cost below \(g_0/4\) forces that
momentum on each new leading line by the same quarter-gap lemma.

The bounds for the constant in front and the exponent are uniform
on sequences as above. If the conclusion with these constants
required arbitrarily large \(b/\log L\) for arbitrarily large L,
one could select a violating sequence with \(m/b\to0\). This gives
a fixed A for (2).

## 5. Unconditional ordinary consequence

If \(R(n)\le2-\epsilon\) for some fixed \(0<\epsilon<1\), every
excited eigenvalue has \(\lambda^n\le1-\epsilon\). Thus
\(Lg_0\ge c_\epsilon\). In the common translation eigenbasis the
total absolute mass of all non-vacuum terms at time n is at most
\(1-\epsilon\), so \(w\ge\epsilon\), by SpaceTails §1.
Equation (3) now gives a contradiction along any unbounded
sequence with \(m/b\to0\) and \(R(n)\le2-\epsilon\).

For bounded L under that same hypothesized cap the full vacuum
gap is bounded below. The three ordinary thin winding products
of the projected noisy links have fixed bounded Lipschitz price.
Their seven real coordinates have mean zero by the center symmetry
and vanishing second moment by the full vacuum Poincaré inequality
as \(b\to\infty\). Yet the unit-triple inequality holds with
probability tending to one since all raw lengths exceed \(3/4\)
with that probability. This is again impossible. These alternatives
prove the first inequality of (1), and
\(D=\log R(n)-\tfrac12\log R(L)\ge\tfrac12\log R(n)\) proves the
second. The exponential necessity follows by contradiction on
sequences with \((\log L)/b\to0\).

**Reproduction.** Run **check_common_roots.py** and
**check_recurrent_slabs.py** with NumPy. The former checks the
three-grid construction and the actual mixed connector mean,
independent-frame and misplaced-spacing counterexamples, the
seven-coordinate sign law and the long-time sector comparison.
These are local tests. This proof does not establish a uniform
overlap for arbitrary bounded heat, bound the heat on the
physical trajectory, or give magnetic entry there.
