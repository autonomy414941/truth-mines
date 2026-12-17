# Exact minimum influence over signed affine orbits of unate functions

Let f be a unate Boolean sign on the fair cube. Write I for its total
influence, a for its largest coordinate influence, and q for the probability
that f(X) equals f(X+1), where 1 flips all coordinates. Then the minimum
total influence of any character multiple of f after an invertible affine
change of coordinates is exactly min(I, I-a+q).

In particular if D is the minimum over character multiplication with
the input coordinates left unchanged, then D is at most 3/2 times the
signed affine minimum. The factor is sharp for three-bit majority.
This transfers [Shmalo's Theorem A](https://arxiv.org/html/2610.16069v1)
to every character multiple of an arbitrary invertible parity transform
of a regular sign, including all linear threshold functions: the
transfer gives H < 13.4055 I for nonconstant regular-derived signs,
and threshold homogenization below keeps the original H < 8.937 I
for the entire signed affine orbit of linear threshold functions.
Using [Uyar's preprint v2](https://doi.org/10.5281/zenodo.25126903)
instead, the corresponding constants are 7.5 for regular signs and
log2(24+2e)<4.88 for linear thresholds, as detailed below.
This does not prove FEI for general Boolean signs.

## Exact minimum

A translation reverses input axes if necessary, so assume the coordinate
derivatives all have the monotone orientation. Take n>=1; constant
functions satisfy the formula directly. Write I_d = Pr[f(X)!=f(X+d)].
This quantity is nondecreasing under enlarging the support of d.
Indeed for an added coordinate i, fix its two sign restrictions f_+ and
f_- on the other coordinates. The correlation before the addition minus
the correlation after it is one half of the mean of
(f_+-f_-)(x)(f_+-f_-)(x+d), which is nonnegative. Consequently 1-I_d>=q.

Let the columns d_j of an invertible matrix A be the new coordinate
directions, and let b_j be the character bit for that coordinate.
The influence fee c_j is the mean absolute value of
(f(X)-(-1)^b_j f(X+d_j))/2. Correlate this expression with the original
coordinate character i. If A_ij+b_j=1 over F2, it gives the original
first-order coefficient, whose absolute value equals the original
influence a_i by unateness. Thus c_j>=a_i for every nonzero entry
of M=A+1 b^T.

If M is invertible, its determinant gives a perfect matching on its
nonzero entries and the cost is at least I. Otherwise M has rank
n-1; for its nonzero right null vector v, b^T v=1 since Av=1(b^T v).
Pick j with v_j=b_j=1. Removing that column leaves independent
columns: a dependency on them would extend to a null vector with
zero j-th coordinate. Match the remaining columns to n-1 rows by an
invertible minor. They pay at least I-a, while column j pays
1-I_d_j>=q. Conversely, use the original unsigned axes for cost I,
or replace a largest-influence axis by the all-ones direction and
give just that direction a character sign, at cost I-a+q. Both are
valid bases. The sign function is a character in the new coordinates
(plus an irrelevant constant sign after translation).

## Sharp ratio and threshold consequence

Let m=|E f| and delta=I-a. Since q>=m by taking the mean of the
signed half-difference, the affine minimum J is at least
I-max(0,a-m). For any two coordinates, their original influences
sum to at most one: condition on other bits and classify the
two-dimensional monotone truth tables. Therefore
D=I-max(0,2a-1).

If m>=a then J=I and the ratio is at most one. Otherwise set
u=(1-a-m)/2 and v=(1-a+m)/2: these are the two restrictions'
exception probabilities relative to opposite constant signs,
possibly interchanged. Both lie in [0,1/2]. By edge isoperimetry,
delta>=b(u)+b(v) with b(x)=x log2(1/x), b(0)=0.

* If a<=1/2, then 1/4<=v<=1/2 and 1/2-v<=u<=v. By concavity of b,
  minimize over the two endpoints in u. At u=v, b(v)>=1/2.
  At u=1/2-v the sum is 1/2+h(2v)/2 >= 2-4v, using
  h(t)>=2(1-t) on [1/2,1]. Thus delta>=2(a-m).
* If a>=1/2, then u<=1/4 and v lies between u and 1/2-u.
  By concavity b(v)>=min(b(u),b(1/2-u))>=2u, so delta>=4u.
  This is 2(1-a-m).

In the first case, D-(I-a+m)=a-m; in the second case it is 1-a-m.
The estimates above show this gap is at most J/2. For three-bit
majority I=D=3/2 and q=0, so J=1. Shmalo proves H<=C_reg D,
where C_reg<8.937, for a regular sign in its ordinary coordinates.
Fourier entropy is invariant under affine changes and character
multiplication; combining with D<=3J/2 proves the stated consequence.

An alternative transfer is lossless for a unate class already
satisfying the stronger H^+<=C(I-Var), C>=log2(e), where H^+
omits the zero-frequency contribution. When a<=m use J=I and
the DC term at most log2(e) Var. Otherwise Var-a+m>=m because
a<=1-m, and the DC term -m^2 log2(m^2) is at most 2m/(e ln 2).
It follows that H<=CJ in both regimes. This paragraph does not
assume Shmalo's constant for this stronger hypothesis.

## No loss for linear threshold functions

If f is odd under global complementation, its Fourier labels all have
odd cardinality. Forgetting any one coordinate is injective on this
support; in either fixed-coordinate restriction, the single Fourier
amplitude above each remaining label survives up to sign. Thus either
branch has exactly the old Fourier entropy. Its total influence is
I-a_i: global complementation exchanges the branches and preserves the
pivotal event in each remaining coordinate. Fixing a maximum-influence
coordinate therefore realizes both H(f) and the numerical minimum J
as ordinary entropy and influence of a restriction.

For an arbitrary linear threshold sign f(x)=sign(w dot x-theta) in
sign coordinates, choose theta off the finite set of attained scores.
Its homogenization G(x,z)=z f(zx)=sign(w dot x-theta z) is an odd
linear threshold sign. Its Fourier label above S is uniquely at z
when |S| is even and off z when |S| is odd. Thus H(G)=H(f).
The original-axis influences are unchanged and the new-axis influence
is q. Fix a maximum-influence axis of G: the resulting linear threshold
sign has entropy H(f) and influence I+q-max(a,q)=J. Apply the ordinary linear threshold estimate to that restriction:
Shmalo Theorem A gives below 8.937 and Uyar v2 Section 3.5 gives
log2(24+2e), with the fair weighted-threshold bound included in the
author's stated formal scope (not independently replayed here). The
fixed-coordinate sections are linear complements to the all-ones
line; the linear identification of two sections differs from inclusion
by a linear multiple of the all-ones vector. Oddness turns that multiple
into a character sign. Thus the resulting threshold is itself in the
same signed affine orbit, not merely a threshold with the same entropy
and optimal influence. This argument does not assume the homogenization of a general regular sign remains
regular.

For the related near-odd comparison, the even-frequency mass is q.
The two branches, after reflecting the inputs and globally negating
one branch, disagree on fraction q and their squared Walsh laws are
unchanged. Holevo bounds the branch-label information by h(q), since
the equal mixture of the two pure Walsh amplitude vectors has
eigenvalues q and 1-q. The conditional entropy of the forgotten
frequency bit is also at most h(q), since that bit is determined by
the Fourier parity and the remaining label. Hence the mean branch
entropy differs from H(f) by at most 2h(q), without assuming unateness.

## Comparison and checks

[Christofides](https://arxiv.org/abs/0909.5652) proved the
unmodulated linear-change conjecture of
[Keller and Pilpel](https://doi.org/10.1016/j.disc.2008.12.018)
by matching an invertible basis and comparing unsigned directional
influences. The signed rank-one correction, exact all-coordinate
formula and sharp comparison with the coordinatewise sign minimum
are the extensions here. Three-bit majority witnesses the difference:
its unmodulated optimum is 3/2, while complementing all inputs as one
new direction and signing that direction reduces the optimum to 1. Shmalo's result covers character
multiplication but holds its original coordinates fixed.
No claim is made about Keller and Pilpel's other conjecture.
The integer checker enumerates all monotone truth tables up to
dimension five, independently computes all directional fees, and
compares the formula with exhaustive bases through dimension three
and minimum-weight basis selection through dimension five.
It is not a proof certificate or a Lean formalization.
