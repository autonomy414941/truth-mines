# Finite curvature spectrum over a local ring

This package proves the affirmative answer to Luchezar L. Avramov,
[*Infinite Free Resolutions*](https://people.math.sc.edu/kustin/teaching/746/Avramov-Infinite-Free-Resolutions.pdf)
(1998), p. 41, Problem 4.3.8: for each fixed commutative Noetherian
local ring R, the set of curvatures of its finitely generated modules
is finite.

The specification is `Claim.finiteCurvatureSpectrum` in
`Statement.lean`; the solution is `finiteCurvatureSpectrum` in
`Solution.lean`. Curvature is the limsup of the nth roots of the
ordinary (total) local Betti numbers. We use actual Tor lengths and
the finite minimal-resolution rank comparison in
[LocalBettiGrowth](../LocalBettiGrowth/README.md), so finiteness of
the Tor lengths is established rather than assumed. The full established proof now lives in Core: import
`TruthMines.Core.RingTheory.LocalHomological.Curvature.Finiteness`
for the general theorem, or use the existing Result solution. The
curvature and spectrum names in this package remain definitional
abbreviations for the identical native definitions. The statement
has no complete-intersection, Cohen--Macaulay, characteristic, or
grading hypotheses.

## Proof

We build on the positive length averages and iteration suggested by
Justin Lyle, [*Exponential growth of Bass numbers over local
rings*](https://arxiv.org/abs/2612.28548), sections 1 and 3, and on
the adopted LocalBettiGrowth proof of Problem 4.3.7. The new step is
to average over **different** modules, in decreasing order of their
curvatures, and bound the number of rates using heterogeneous complete
homogeneous coefficients. Lyle's announced forthcoming resolution of
Problem 4.3.8 is acknowledged below.

Write e for the number of maximal-ideal generators. The initial length
theory is genuine Koszul homology length on connective complexes.
For each positive finite curvature r realized by a module X, construct a
positive normalized mean on the Betti envelope, satisfying translation
eigenvalue r, without any unbounded-moment assumption
(Core `OrdinaryRateMean`, `Curvature.CurvatureRate`). The averaged theory evaluates
lengths on tensors with the successive minimal free syzygy resolutions
of X. It retains all finite filtration and triangle inequalities,
and its value on the residue point convolves exactly with the powers
of r.

If the input theory vanishes above e on every syzygy of X, the
averaged theory vanishes above e on the free unit. If the input also
vanishes there on every syzygy of a module Y of smaller curvature s,
the two cover inequalities, first in the averaged index and then in
the Y index, give the exact new error recurrence f(n+1)=r f(n).
A finite-term filtration bounds f(n) by C times tau^n for s<tau<r.
Consequently f=0. This preserves the necessary vanishing for all
smaller rates and allows successive averaging in strictly decreasing
order (Core `Curvature.Descending`). There is no interchange of infinite means.

For a finite list of m distinct finite positive realized rates, let
h_i be the complete homogeneous coefficient of degree i in them.
Write S for the total initial Koszul homology length of R and T for
the sum of the first e+1 positive-degree residue Betti ranks. The
iterated residue lengths are at least h_i, and the free-unit lengths
are at most S(i+1)h_i. The vanishing of the free-unit length at e+1
and the residue free filtration then give

    h_(e+1) <= S(e+1)T h_e.

The coefficient inequality m h_e <= (e+1) h_(e+1) and positivity of
h_e show m <= (e+1)^2 S T (Core `Curvature.Homogeneous`, `Curvature.SpectrumBound`).
This bounds every finite subset of the finite positive part of the
spectrum. The exceptional values zero and infinity contribute at
most two more points (Core `Curvature.Finiteness`).

## Prior work and an important citation limitation

Checked December 27, 2026: Avramov's source statement; Puthenpurakal,
[*Obstructions to curvature of modules over Cohen-Macaulay
rings*](https://arxiv.org/abs/2511.16109), introduction, which
describes finiteness as unknown in the non-CI Cohen--Macaulay case;
Lyle, arXiv:2612.28548v1 (December 17, 2026), Theorem B and
introduction, which establishes existence of the nth-root limit and
an exponential lower bound, and announces forthcoming resolutions of
Problems 4.3.4, 4.3.7 and 4.3.8. The announcement does not provide a
proof of 4.3.8 in that paper. His Example 6.2 concerns Problem 4.3.9.
Scoped searches of the public literature, the author's research page
and arXiv author listing, and open/recent repository work did not
locate a separate public proof of the unrestricted 4.3.8 claim.
We do not claim chronological priority over work not publicly available.

Shekhar and Gupta, [*On Tor-vanishing of local
rings*](https://arxiv.org/abs/2506.21764), v1, p. 3, attributes a negative
answer to J.-E. Roos, *Modules with strange homological properties
and Chebyshev polynomials*, Contemp. Math. 331 (2003), 295--311,
[DOI 10.1090/conm/331/05915](https://doi.org/10.1090/conm/331/05915),
Corollary 4.5. Their Lemma 3.3 establishes the generalized Golod
special case. We could not inspect Roos's full article or that
corollary through the publisher and institutional records checked.
We **do not assert that Roos's corollary is false**, nor claim to
know its exact wording.

Avramov's own earlier description of the forthcoming Roos work,
[*The work of Jan-Erik Roos on the cohomology of commutative
rings*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2002/0004/0002/HHA-2002-0004-0002-a001.pdf),
HHA 4(2) (2002), p. 11, Theorem [48], gives a particular fixed ring and
a family of prime-indexed modules. The displayed series has an internal
degree subscript i on Tor_i^R(k,k)_i. The two arguments k,k cannot
depend on the family parameter; replacing the second k by M_p is
an inferred correction, not a quotation of Roos. With this reading,
the varying radii refer to the **linear strand**, not the complete
ordinary Betti series. The following independent computation of
that specific example explains the distinction. It is explanatory
literature reconciliation, not an extra formal claim of this package.

### Ordinary and diagonal radii of the family in the 2002 survey

The displayed family has

    R = k[x1,x2,x3,x4]/(x1^2,x1*x2,x3*x4,x4^2),   k = C,
    M_a = coker [[x2,x1,x4],[x3,-x4,x1+a*x4]],
    a = 2 cos(2 pi/p),   p an odd prime.

The homogeneous maximal-ideal localization preserves the graded
minimal free resolutions and their ordinary Betti ranks. For I=(x1,x4)
and S0=k[x2,x3]=R/I the relations imply x1*x4 M_a=0 and
(x2,x3) I M_a=0. In degree one the two I-valued relations eliminate
x1 e1 and x4 e1, leaving the independent vectors x1 e2,x4 e2,
where e1,e2 are the presentation generators. Hence I M_a=k(-1)^2,
and Q=M_a/I M_a is the S0-module (x2,x3)(1), by sending e1 to x3
and e2 to -x2.

The ring is the tensor product over k of A=k[x1,x2]/(x1^2,x1*x2)
and B=k[x4,x3]/(x4^2,x4*x3). In the minimal free resolution of k
over A, basis words in the two letters allow either successor
after x1 and only x1 after x2; the differential drops the last
letter and multiplies by its variable. Exactness follows at each
parent from (x1) intersect (x2)=0 and the annihilators
ann(x1)=(x1,x2), ann(x2)=(x1). The B-resolution is analogous.
Taking their tensor product gives the actual residue resolution
over R. Set a_n=F_(n+1) (Fibonacci), the number of first-symbol
ending words in one factor including the empty word at n=0,
and c_n=sum_j a_j a_(n-j); negative indices are zero. Thus

    P_k(t) = (1+t)^2/(1-t-t^2)^2,
    beta_n(k) = c_n+2c_(n-1)+c_(n-2).

When the resolution is reduced to S0, the x1 and x4 differentials
vanish. Each word ending in x1 (or empty word) and its unique
x2-child form one two-term block with differential x2; likewise
for B and x3. The tensor is therefore the direct sum of shifted
two-variable Koszul complexes, with c_j shifts of degree j.
The S0-Betti sequence of Q is (2,1,0,...) by its two-generator,
one-relation free resolution. Consequently

    P_Q(t) = (2+t)/(1-t-t^2)^2,
    beta_n(Q) = 2c_n+c_(n-1).

The Tor exact sequence for 0 -> k(-1)^2 -> M_a -> Q -> 0 gives

    2 beta_n(k)-beta_(n+1)(Q) <= beta_n(M_a)
                             <= 2 beta_n(k)+beta_n(Q).

The lower bound equals c_n-2a_n-2a_(n+1), using
c_n=c_(n-1)+c_(n-2)+a_n. Since a_n has order phi^n and c_n has
order (n+1)phi^n for phi=(1+sqrt(5))/2, the ordinary nth-root
limit for M_a is precisely phi for every scalar a. In particular
the ordinary radius is 1/phi, independent of p.

For comparison the **diagonal** series L_p(t) counts Tor_n(k,M_a)_n.
Dualizing the differential in that internal degree gives a quotient
of the word algebra E on u,v,w,z (dual to x1,x2,x4,x3), with
v^2=z^2=0 and the two factors anticommuting across each other.
Use the B word before the A word, so appending a B letter produces
the tensor differential sign. There is no incoming group in
internal degree n. The quotient is the module on two dual generators
e1,e2 with the five relations from multiplication M_0 -> M_1:

    v e2=0, z e1=0, v e1=z e2,
    u e2=w e1, u e1=a w e1-w e2.

Indeed the five dual basis vectors of M_1 give precisely these
relations. Equivalently, over C0=k<w,z>/(z^2) start with C0^2,
let P=[[a,1],[-1,0]] and J=e2 e1^T, and define u,v acting on a
homogeneous word b with vector coefficient xi by

    u(b xi)=(-1)^deg(b) b w P xi,
    v(b xi)=(-1)^deg(b) b z J xi.

These operators satisfy the required cross anticommutation and
v^2=0. Quotient by the E-submodule generated by z e1. This
presentation is equivalent to the five relations: any A letters
can successively be moved past C0 letters and substituted on the
generators by the four other relations.

A C0 word without z contributes dimension two. In a word
containing z, a relation starting at its last z always gives
P^l e1, with l the number of final w's. If every interior gap of
n w's between two z's satisfies (P^n)_11=0, every earlier starting
relation dies at its next z, and the word contributes dimension
one. Otherwise choose the rightmost gap with (P^n)_11 nonzero.
Starting there gives a nonzero multiple of e2 at its next z.
Every later gap m has (P^m)_11=0 and thus (P^m)_12 nonzero by
invertibility of P; the relation survives with e2 coefficient at
each next z. At the end it gives P^l e2, independent of P^l e1,
so the word contributes zero. This accounts for the entire relation
subspace word by word, because the operators append single letters
to each monomial with vector coefficients.

The numbers (P^n)_11 satisfy the Chebyshev recurrence with initial
values 1,a. For a=2 cos(2 pi/p) their zeros are precisely
n=mp-1, m>=1. Count the arbitrary initial and final runs of w, the
first z, and the sequence of permitted gaps followed by z. This gives

    L_p(t) = 2/(1-t) + t(1-t^p)/((1-t)^2(1-2t^p)).

The linear-strand radii are exactly 2^(-1/p) and tend to 1. They
are not the ordinary radii 1/phi. The graded Tor sequence also
gives P_M=(1+t^(-1)) L_p+2P_k-t^(-1)P_Q, so these varying poles
can lie strictly outside the ordinary disk of convergence. Varying
linear-strand radii or the absence of a common rational denominator
does not imply variation of ordinary curvature. Roos's later
[*Good and bad Koszul algebras and their Hochschild
homology*](https://doi.org/10.1016/j.jpaa.2004.12.021) (2005)
explicitly studies linear Betti series and common denominators.

This independently reconciles the family as printed in the 2002
survey. The precise scope of the later 2003 Corollary 4.5 remains an
unchecked limitation; a different example or invariant cannot be
ruled out by this computation alone.
