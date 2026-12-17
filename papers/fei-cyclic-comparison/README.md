# A cyclic Fourier formulation of the Fourier entropy–influence conjecture

For the [Friedgut–Kalai conjecture](https://doi.org/10.1090/S0002-9939-96-03732-X),
we give an equivalent formulation with ordinary cyclic frequency and
translation only. We do not prove the conjecture. The comparison theorem
itself applies to arbitrary complex waveforms, not just Boolean signs.

## Statements

Identify m-bit binary vectors with the usual integers modulo M=2^m.
Let H_W(f) and H_C(f) be the Shannon entropies in nats of the normalized
squared Walsh and cyclic Fourier coefficients of the same f. For any
nonzero complex f define I_W(f) as the expected Hamming weight in its
normalized squared Walsh law. Then for a universal K,

    |H_C(f) - H_W(f)| <= K I_W(f).

For Boolean f let d_f(a)=Pr[f(x+a)!=f(x)] on the cyclic group, and put
C(f)=sum_{j=0}^{m-1} d_f(2^j). We show

    C(f)+d_f(1) <= 2 I_W(f) <= 4 C(f).

Consequently FEI is equivalent to H_C(f)<=K' C(f) for all Boolean f,
with a universal constant. By Parseval the entire formulation is cyclic:
C(f)=E_k sum_j sin^2(pi k 2^j / M), where k is sampled from the
normalized squared cyclic Fourier coefficients.

## The one-twiddle entropy estimate

For every integer M>=1, on M cyclic Fourier coefficients let U be the
unitary obtained by multiplying the physical vector at coordinate u by
exp(-pi i u/M). For 1<p<infinity, both U and its inverse have
dimension-independent l^p operator norm. To see this, represent the
coefficient vector as evaluations of a polynomial of degree <M on the
Mth roots. U takes the evaluations on the grid rotated by half one
mesh step. The [classical Marcinkiewicz–Zygmund comparison,
as stated by Ortega-Cerdà and Saludes in Eq. (1)](https://arxiv.org/pdf/math/0507533)
compares either sampled L^p norm to the same circle L^p norm, since the
comparison applies also to the rotated polynomial. Counting versus
probability normalization has no effect on this operator ratio.

Choose a common l^(4/3) bound C_0>=1 for U and its inverse.
Riesz–Thorin with the exact l^2 norm 1 bounds the l^p norm for 4/3<=p<=2
by C_0^(4/p-2). For ||v||_2=1, the derivative of ln||v||_p at p=2
is -H(|v|^2)/4, including zero coordinates by continuity. Applying
both operator bounds and taking p up to 2 gives

    |H(|Uv|^2)-H(|v|^2)| <= 4 ln C_0 = K.

## Summing only the odd-branch charges

On the physical group of size 2M, write g(u)=(f(u)+f(u+M))/2
and h(u)=(f(u)-f(u+M))/2 for 0<=u<M. Let a be the squared L^2
mass fraction of h. The normalized Walsh spectrum is the disjoint
mixture of the two normalized Walsh spectra with weights 1-a and a.
The cyclic spectrum splits over even and odd frequencies into the
same weights, with the even part the cyclic spectrum of g and the odd
part the cyclic spectrum of exp(-pi i u/M)h. These statements
follow by substituting 2k or 2k+1 directly in the cyclic Fourier sum.
In both entropy chain rules the binary split entropy is the same.
If a=0 or a=1 simply omit the zero-mass child. Subtract the two chain
rules, charge K a for the odd twiddle and apply the recursion to g and
to h **before** modulation. The total weighted charge is K I_W(f)
because

    I_W(f)=a+(1-a) I_W(g)+a I_W(h).

The recursion starts at M=1, which proves the comparison. In
particular the proof does not count all FFT steps uniformly or
propagate the azimuthal modulation down the comparison tree.

## The carry comparison for Boolean signs

If the jth bit is zero, addition of 2^j agrees with the corresponding
bit flip; these directed edges account for exactly half of the XOR
influence. Hence I_W<=2C.

For the other direction split by the *least* significant bit, with
g(u)=f(2u), h(u)=f(2u+1), and let a_0 be the least-bit influence.
We have C(f)=d_f(1)+[C(g)+C(h)]/2. Furthermore d_f(1) is half the sum
of the distance from g(u) to h(u) and the distance from h(u) to g(u+1).
The latter is at most a_0+min(d_g(1),d_h(1)) by the triangle inequality
and translation invariance. Thus

    2 d_f(1) <= 2 a_0 + [d_g(1)+d_h(1)]/2.

Recursion gives C(f)+d_f(1)<=2I_W(f). The single most-significant-bit
character has C(f)=2-2/M and I_W=1, so the asymptotic constant 2 in
C(f)<=2I_W is sharp.

## Continuous-circle option

Embed f as a step function F on M equal consecutive arcs. Its squared
Fourier law on the integer frequencies k is the cyclic law at
k modulo M, multiplied by sinc^2(pi k/M), where sinc(0)=1.
The factors in each residue sum to one (also by Parseval applied to
a single step character). For nonzero residue they have entropy
bounded by an absolute constant: two neighboring aliases may
be treated separately and the remaining probabilities are bounded
by a constant times 1/j^2. In the zero residue only k=0 remains.
Thus 0<= H_circle(F)-H_C(f)<=O(1) Var(f) for Boolean f.
Since Var(f)<=I_W(f), this also gives a continuous version of the equivalence.

## Remaining obstacle and verification scope

For arbitrary abstract frequency laws the final cyclic inequality is
false: a uniform mixture on powers of two has bounded shift cost
and entropy growing as ln m. The proposed open step must therefore
still exploit the Boolean sign, but it can work entirely within the
cyclic group and does not have to quantify carries. The comparison is
not based on a new sampling theorem. Its purpose is the quantitative,
influence-weighted bookkeeping of the twiddles and the equivalence
using only cyclic translations. The independent referee question is
whether this exact two-sided comparison, or the resulting cyclic FEI
statement, already appears in the literature.
