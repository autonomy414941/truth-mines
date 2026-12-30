# The absolute multiplier

Use the [field, labels and cycle](README.md) and write \(d=4511\). We give the proof of (1), including bounds sufficient to turn the signed bar calculation into an exact identity. This method of certifying volume by transfer and interval isolation is also used in [Menđušić, §8.2](https://arxiv.org/abs/2611.26076v1).

## 1. The field and the lattice

In \(\mathbf Z[X]/f\), multiplication by \(f'(X)\) has determinant \(-13\cdot347\), squarefree. At 2 and 3 multiplication by \(X^{p^2}-X\) has determinant prime to \(p\). Thus there is no factor of degree one or two modulo either prime. In degree five this gives irreducibility. It follows that \(\mathcal O_F=\mathbf Z[t]\), with both primes inert. The negative discriminant gives one complex pair, and the three changes of sign on \((-2,-1),(0,1),(1,2)\) locate the real roots. See [the integer checks](checks/algebra.py).

The Galois group is transitive, hence contains a five-cycle. Conjugating the transposition from infinity by that cycle gives the edges of a connected graph, so the group is \(S_5\). Double transitivity gives absolute irreducibility of the augmentation representation. A transitive monomial realization would give an index-four subgroup of \(S_5\). Its action on the four cosets has kernel containing \(A_5\) by simplicity and order, and an image of order at most two cannot be transitive.

Take the scalar extension \(B=(-1,-1)_F\) of Hamilton's rational quaternion algebra. It is ramified at the three real places and at the unique dyadic place by the local invariant formula, since the dyadic degree is five. The Hurwitz order extended to \(\mathcal O_F\) consists of quaternions
\[
             (A+B_1\mathbf i+C\mathbf j+D_0\mathbf k)/2
\]
whose four integral numerators are congruent modulo \(2\mathcal O_F\). Its trace discriminant ideal is \((4)\), obtained from that of the Lipschitz basis by adjoining \((1+\mathbf i+\mathbf j+\mathbf k)/2\). Hence its reduced discriminant is \((2)\), exactly that of the algebra, proving maximality.

Let \(\Gamma\) be the image of the norm-one group modulo its central signs under the matrix embedding in the README. This is a cocompact lattice in \(\mathrm{PSL}_2(\mathbf C)\) since the algebra is division and \(F\) has one complex place. Borel's covolume formula for the projective norm-one group of a maximal order (Maclachlan–Reid, *The Arithmetic of Hyperbolic 3-Manifolds*, Theorem 11.1.3), in curvature \(-1\), gives
\[
    V_\Gamma=\operatorname{vol}(\Gamma\backslash\mathbb H^3)
      =\frac{d^{3/2}\zeta_F(2)}{(4\pi^2)^4}\,(32-1).                  \tag{3}
\]
No index of a normalizer enters (3).

## 2. A cycle and a discrete set of possible values

Use homogeneous bar chains modulo simultaneous left translation. Before alternation write
\[
       C=\sum_{(w,a,b,c)} w(1,g_a,g_b,g_c)
\]
using the [listed data](checks/cycle.py). For \(k\) vertices put \(A_k=(k!)^{-1}\sum_{\tau\in S_k}\operatorname{sgn}(\tau)\tau\). Deleting a vertex gives \(\partial A_k=A_{k-1}\partial\), since each induced ordering of a given face occurs \(k\) times with the boundary sign.

The routine for the cycle in [algebra.py](checks/algebra.py) tests the common parity and the norm equation
\(A^2+B_1^2+C^2+D_0^2=4\) for every label. It uses Hamilton multiplication and a canonical choice of sign for projective products. For each triangular face it takes the three lists obtained by translating each vertex in turn to the identity. It sorts each list and takes the least sorted list, retaining the sign of the permutation. Opposite signs at the same least representative are excluded by an assertion. Equality of these keys gives equality up to translation and permutation. All 68 sums of signed coefficients, including the boundary signs, vanish. Thus
\[
             z=24 A_4 C \text{ is an integral bar cycle.}
\]
This is a finite chain identity. The search for the chain used a geometric approximation, but no tiling claim is needed.

Use the volume cocycle at a point of the sphere at infinity. On four distinct ideal vertices its value is the Bloch–Wigner function of their cross-ratio up to the global orientation sign. Extend by zero for repetitions. The simplex identity on five vertices gives a cocycle, and changing the basepoint gives a coboundary by the prism formula. Indeed use the sum of the mixed simplices with the switch at position \(j\), with coefficient \((-1)^j\). Mixed faces telescope, leaving the two endpoint cochains and the prisms over the boundary. This works for interior and ideal points by straightening and taking limits for distinct ideal vertices, and by alternation in case of repetitions. Equivalently one may use the usual ideal volume representative of the hyperbolic volume class. Take \([2:1]\) for the calculation. All four projective images in every summand are distinct by the nonzero minor products checked in the routine for the ratios. Since the cocycle is alternating, its pairing with \(z\) is \(\pm24D(\beta)\).

By Selberg's lemma there is a torsion-free subgroup of finite index \(m\). Its quotient is a closed oriented hyperbolic manifold with contractible universal cover. The transfer of \(z\) represents an integral multiple of its fundamental class in degree three. The pairing on that fundamental class is \(m V_\Gamma\), and inclusion after transfer is multiplication by \(m\). It follows that
\[
                        -24D(\beta)/V_\Gamma\in\mathbf Z .            \tag{4}
\]
Elliptic elements in the original group introduce no further denominator in (4).

## 3. Certified intervals

All arithmetic in [volume.py](checks/volume.py) uses integers or rational fractions. We record the estimates justifying each bound.

* Use the Gaussian rational center \(t_0\) with denominator \(10^{70}\) printed in the data of that file. Put \(r=10^{-58}\). The disk lies inside the unit disk and in the upper half-plane. The checks give \(|f(t_0)|<r/10\), \(|f'(t_0)|>3\). The terms of degree at least two in the Taylor expansion are bounded by \(100r^2\) on the disk, directly by the binomial theorem. Rouché's theorem against the linear term gives the required root there.
* Write each ratio as \(u/v\) using the doubled columns. Reduce the three Gaussian polynomials \(u,v,u-v\) modulo \(f\). For any resulting polynomial \(a=\sum c_j X^j\), the variation on the disk is at most \(4r\sum (|\Re c_j|+|\Im c_j|)\). This is checked to be less than \(10^{-40}|a(t_0)|\) in each case.
* The Lobachevsky formula for an ideal tetrahedron, or the Clausen expansion, gives
\[
 D(z)=\tfrac12\sum_{w=z,\,1/(1-z),\,1-1/z}
          \sum_{j=1}^{\infty}\frac{\Im((w/\overline w)^j)}{j^2}.
\]
For a real argument the displayed value is zero. For \(w=a/b\), compute the rotation by squaring \(a\overline b\) and dividing by \(|a\overline b|^2\). A sign on \(w\) has no effect. The relative errors above change the rotation by less than \(10^{-38}\), since each factor \(a/\bar a\) changes by at most \(2\epsilon/(1-\epsilon)\) for \(\epsilon=10^{-40}\). Rounding down both coordinates at scale \(M=10^{32}\) leaves a rotation error below \(6/M\).
* In the successive rounded multiplications the error at step \(j\) is at most \(10j/M\) through \(N=20000\). The recurrence multiplies the preceding bound by \(1+6/M\) and adds at most \(8/M\), using \(\sqrt2/M\) for rounding. Here \(60(N+1)<M\). Allowing one more unit of rounding in each summand and bounding the tail by \(1/N\), the total error is at most
\[
      \tfrac{3\cdot220}{2}\left(\tfrac1N+\tfrac{N(10N+1)}M\right),
           \qquad \sum |w_{\rm chain}|=220 .
\]
* For each prime \(q\le R=12000\), the degree of \(\gcd(f,X^{q^j}-X)\) is the sum of the degrees dividing \(j\) of the **distinct** irreducible factors. This also handles 13 and 347, since the power basis is integral. Successive differences after subtracting the proper divisors recover all residue degrees. Multiply the Euler factors with outward rounding. The omitted product lies between one and
\[
       \prod_{k>R}(1-k^{-2})^{-5}=(1+1/R)^5 .
\]
Bound \(\pi\) by Machin's formula with the alternating arctangent series, and \(\sqrt d\) by an integer square root with one unit of outward rounding.

The resulting enclosures are
\[
\begin{array}{rcl}
 -47.867137 &<D(\beta)<&-47.834136,\\
 3.987521 &<V_\Gamma<&3.989184,\\
 287.783037 &<-24D(\beta)/V_\Gamma<&288.101587 .
\end{array}
\]
Consequently (4) equals \(288\), so \(D(\beta)=-12V_\Gamma\).

Finally the functional equation with completed factors
\[
 d^{s/2}\big(\pi^{-s/2}\Gamma(s/2)\big)^3(2\pi)^{-s}\Gamma(s)
\]
gives \(\zeta'_F(-1)=d^{3/2}\zeta_F(2)/(64\pi^9)\). Therefore
\(V_\Gamma=31\pi\zeta'_F(-1)/4\). Dividing the two special values by
\(\zeta(-1)=-1/12\) and \(\zeta(2)=\pi^2/6\) gives both identities in (1).
