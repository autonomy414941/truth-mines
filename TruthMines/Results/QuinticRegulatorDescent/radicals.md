# A family given by radicals and a degree-81 resolvent

We prove [Theorem 3](README.md). Retain the labeling of the roots of \(X^5-X-1\) used for the permutation action. Put \(u_{1i}=\theta_i\), \(u_{2i}=\theta_i-1\). Both products over \(i\) are one. Choose compatible \(3^b\)-th roots \(r_{ki,b}\) with product over \(i\) equal to one at each level. One can first choose four roots in each row and take the inverse product for the last. Write \(r_{ki}=r_{ki,a_k}\).

## The affine Galois action

With multiplicative notation for roots of unity, the coordinate cocycles
\[
              \kappa_{k,b}(g)_i=\frac{g(r_{k,g^{-1}i,b})}{r_{ki,b}}
\]
take values in \((T/3^b)(1)\). The product condition gives trace zero, and the cocycle rule follows by inserting the intermediate root. Under Shapiro the coordinate for \(\theta\) over \(G_L\) is exactly the Kummer class of \(\theta\) or \(\theta-1\). Their inverse limits were used to normalize \(c_{1,k}(0)\) in [the interpolation argument](arithmetic.md).

Independence modulo three can also be checked without the 3-adic logarithm. In the residue fields at the two indicated degree-one primes, write \(u^{(q-1)/3}=\zeta^e\). The two rows of exponents are independent.

| \(q\) | \(\theta\bmod q\) | \(\zeta\) | \(e(\theta)\) | \(e(\theta-1)\) |
|---:|---:|---:|---:|---:|
| 31 | 29 | 25 | 0 | 1 |
| 43 | 9 | 36 | 2 | 0 |

Use the quotient of (7) obtained by setting the even module to zero and evaluating the two odd coordinates at \(X=0\) modulo \(3^{a_1}\) and \(3^{a_2}\), respectively. Denote its translation module by
\[
                     W=(T/3^{a_1})(1)\oplus(T/3^{a_2})(1).
\]
Zero exponent denotes the zero module. The image of \(N\) is all of \(W\). Adjoining the individual selected radicals to \(F(\mu_{3^m})\) therefore gives a Galois field \(D\) with group
\[
                  W\rtimes\left(S_5\times(\mathbf Z/3^m)^\times\right).
\]
Indeed the kernel of this affine homomorphism fixes the roots, \(F\), and the specified roots of unity, and any element fixing those data is in the kernel.

The joint stabilizer of the two sums \(\sum_i r_{ki}\) is exactly the zero-translation subgroup. A pure linear part permutes the summands. In each row with \(a_k>0\), the five radicals lie in distinct character spaces for \(W\) over \(F(\mu_{3^m})\). Two coordinate characters differ, as seen on a translation that changes the first of the two coordinates and compensates at a third one. Thus the five radicals are linearly independent over this base. A translation fixing the sum must fix each radical. A row of exponent zero has no translation part. This proves the stabilizer assertion, the degrees and the description of \(E\). The linear action is faithful by projective faithfulness modulo three and the cyclotomic action on a row of exponent \(m\). Hence \(D\) is the normal closure of \(E\).

## Exact losses at all weights

In the notation of the simultaneous divisibility proof, the zero-translation subgroup here uses
\[
      J_0=\Lambda^2,\qquad J_1=(3^{a_1},X)\oplus(3^{a_2},X).
\]
The calculation of additional triples in [the degree formula](descent.md) applies verbatim. It uses only the image of \(N_E=N_D\) in \(U\) and pointwise divisibility of cocycles on the stabilizer. In particular it allows these defining evaluations at \(X=0\) in odd parity, even though \(n=1\) is excluded from the higher-twist conclusions. The image of \(J_1\) at \(x_n\) has generators \(3^{\min(a_k,v_3(x_n))}\) in the two coordinates. For odd \(n\ge3\),
\[
 v_3(4^{n-1}-1)=1+v_3(n-1)=v_3(2^{n-1}-1).
\]
For even \(n\), \(J_0\) is unrestricted and \(2^{n-1}-1\) is a 3-adic unit. This proves (4) and sharpness by (9) at \(1+2\cdot3^{m-1}\).

At \(a_1=1,a_2=0\), the second sum is rational. The splitting field of \(X^{15}-X^3-1\) contains \(F\), the selected first-row roots, and their ratios yielding \(\mu_3\) from complete triples over each \(\theta_i\). It is exactly \(D\). Its degree is \(81\cdot240=19440\). In particular the two invariants of restriction for the trace-zero \(K_5\) lattice at the degree-81 field are \(1,3\).

## Resolvent with integer checks

For the first row of this example put \(s=\sum r_{1i}\). Its conjugates are
\[
       \sum_{i=1}^5\zeta^{e_i} r_{1i},\qquad e_i\in\mathbf F_3,\quad
                                \sum_i e_i=0 .
\]
There are 81 distinct sums by the stabilizer calculation. Their product polynomial \(P(Y)=\prod(Y-s^\sigma)\) is monic irreducible of degree 81 over \(\mathbf Q\), with integral coefficients. Here are two independent ways to specify and check all its coefficients.

* The \(b\)-th power sum for \(0\le b\le81\) is
\[
  81 b!\sum_{\substack{0\le r\le2\\k\ge0,\ 3k+5r=b}}
  [t^k]\operatorname{Norm}_{L/\mathbf Q}
                  \left(\sum_{j\ge0}\frac{\theta^j t^j}{(3j+r)!}\right).
\]
Indeed phase averaging kills a multinomial unless its five exponents agree modulo three. The common remainder contributes \((\prod_i r_{1i})^r=1\). The norm is a determinant over power series using \(\theta^5=\theta+1\). Truncate to the indicated degree and scale each matrix entry by \(81!\). Newton identities recover the coefficients with exact divisions.
* At \(q=352813\) the five lifts modulo \(q\) are \(351798,336726,293423,282658,251935\) with product one, and \(\zeta=104616\). The 81 sums separate already modulo \(q\). Hensel lift the five simple roots of \(X^{15}-X^3-1\) and the root of \(X^2+X+1\) to \(q^{16}\). The product of the lifts remains one modulo \(q^{16}\), and direct multiplication recovers \(P\) there. Every complex root \(\theta_i\) has absolute value less than 2 by its equation, so each conjugate sum has absolute value less than 10. The absolute coefficient bound \(11^{81}<q^{16}/2\) identifies the unique centered integral coefficients.

[The executable certificate](checks/quintic.py) performs both computations and prints the coefficients in ascending order. In particular \(P(0)=-9606056659007943744\), and the \(Y^{76}\) coefficient is \(-1944\).
