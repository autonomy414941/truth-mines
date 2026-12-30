# The tame kernels and the odd-primary determinant

In this section \(J\) is either the [quintic \(F\)](README.md) or \(G=\mathbf Q(i)\). Let \(G_{J,p}\) denote the Galois group of the maximal extension of \(J\) unramified outside \(p\) and infinity. At the two odd primes the integral Quillen–Lichtenbaum comparison identifies
\[
 \begin{aligned}
 K_2(\mathcal O_J)\otimes\mathbf Z_p&=H^2(G_{J,p},\mathbf Z_p(2)),\\
 K_3(\mathcal O_J)\otimes\mathbf Z_p&=H^1(G_{J,p},\mathbf Z_p(2)).
 \end{aligned}                                                     \tag{8}
\]
Here inverting \(p\) does not change the \(p\)-parts, by localization and the finite-field calculation. In degree two it suffices to prove vanishing for \(\mathbf F_p(2)\), by reduction and Nakayama. We give both checks without special values.

## 1. The prime 3

By the discriminant bound for an ideal representative of every class,
\[
       (4/\pi)\sqrt{4511}\,5!/5^5 <4.
\]
Neither 2 nor 3 is the norm of a prime of \(F\), so \(h_F=1\). The Gaussian ring is Euclidean. Both fields are unramified with one place at 3, with degrees 5 and 2 respectively.

The module \(\mathbf F_3(2)\) is trivial. For either field the maximal abelian pro-3 quotient is computed by ray class theory as the principal units at 3 modulo the closure of global units projected to principal units. Residue units have order prime to 3, and signs do not contribute. The principal units modulo cubes are identified with the additive residue field by \(1+3a\mapsto\bar a\). Taking the \(3^{[J:\mathbf Q]}-1\) power first only changes this coordinate by a nonzero scalar.

Over \(F\) the units \(t,\ 1+t-t^3,\ -1+t+2t^2-t^4\) have norms of absolute value one. Their rows \((u^{242}-1)/3\bmod3\) in ascending powers of \(t\) are
\[
                 (1,1,2,2,1),\ (1,2,1,0,0),\ (2,0,0,0,1).
\]
They have rank three, the global unit rank. Over \(G\) the unit image is zero. Hence \(\dim H^1(G_{J,3},\mathbf F_3)=2\) in both cases. See [algebra.py](checks/algebra.py) for the unit arithmetic. The global Euler characteristic \(h^0-h^1+h^2=-r_2=-1\) now gives \(h^2=0\).

## 2. The prime 5

Write \(M=J(\zeta_5)\), \(\Delta=\operatorname{Gal}(M/J)\) and \(\omega:\Delta\to\mathbf F_5^\times\) for the cyclotomic character. The degree is four in both cases. Restriction and the Kummer exact sequence for the ring of 5-integers give
\[
\begin{split}
 H^2(G_{J,5},\mathbf F_5(2))&\simeq H^2(G_{M,5},\mu_5)^{\omega^{-1}},\\
 0\to {\rm Cl}(\mathcal O_M[1/5])/5&\longrightarrow H^2(G_{M,5},\mu_5)
       \longrightarrow {\rm Br}(\mathcal O_M[1/5])[5]\to0 .
\end{split}                                                       \tag{9}
\]
The superscript denotes the indicated eigenspace, since one extra twist is removed in the first line. Above every prime of \(J\) at 5 the extension is totally ramified. The Brauer term embeds by the local invariant maps into the direct sum of copies of \(\mathbf Z/5\) at those primes, on which \(\Delta\) acts trivially. Thus it contributes nothing.

For \(J=G\), \(M=\mathbf Q(\zeta_{20})\) has absolute discriminant \(4\,000\,000\), degree eight and Minkowski bound less than 13. At 2 the residue degree is four by the order of 2 modulo 5. At unramified primes the degree is the order modulo 20. Hence the only primes in range are the two above 5. The element
\[
                        \zeta_{20}^2+\zeta_{20}^6-\zeta_{20}^7
\]
has norm five by the determinant in [five.py](checks/five.py). Its conjugates account for both primes, giving class number one.

### The reflection step for \(F\)

Assume the class group term of (9) has nonzero \(\omega^{-1}\) part. By semisimplicity under \(\Delta\) and class field theory there is an everywhere unramified cyclic extension \(N/M\) of degree five, Galois over \(F\), with conjugation action \(\omega^{-1}\) on \(\operatorname{Gal}(N/M)\). In fact its primes above 5 split by use of the 5-integers. The Kummer radical line defining \(N\) has character
\(\omega(\omega^{-1})^{-1}=\omega^2\), since the Kummer pairing takes values in \(\mu_5\).

Put \(K=F(\sqrt5)\), and denote the involution of \(K/F\) by \(\tau\). The radical has a representative in \(K^\times/(K^\times)^5\) anti-invariant under \(\tau\). Indeed \([M:K]=2\) and the norm followed by restriction is the sum over this involution of \(M/K\), acting as two on the radical. The valuations of the representative in \(K\) are multiples of five at every prime, by unramifiedness and the prime-to-five extension degree. It is also a fifth power locally at 5. This follows from splitting in \(N/M\) and the local norm for the quadratic extension. Even for the ordinary class group, an unramified nonsplit local extension would give trivial conjugation by inertia on its unramified quotient, whereas \(\omega^{-1}\) is nontrivial on the order-two subgroup of inertia.

We now prove that \(h_K=1\) and that the anti-invariant part of the global units modulo fifth powers injects into the local group at 5. The valuation condition and the class number then give a unit representative. Such a representative, anti-invariant modulo fifth powers, would have to be trivial. This contradiction proves the desired vanishing.

### Degree-ten certificates

Set \(\eta=(1+\sqrt5)/2\). The coprime discriminants give
\[
 \mathcal O_K=\mathbf Z[t,\eta],\qquad |d_K|=4511^2\,5^5.
\]
The signature is \((6,2)\) and the Minkowski bound
\((4/\pi)^2\sqrt{|d_K|}\,10!/10^{10}\) is less than 149. The list of all primes with norm below 149 is obtained as follows.

* The primes \(2,3,5,7\) are inert in \(F\), by the finite-field checks. At 2 the quadratic factor is also inert, giving degree ten in \(K\). For \(3,5,7\) the fifth powers already exceed 149.
* At 11 the quintic has degrees \(2,3\) and the quadratic splits. This gives two primes of norm \(121\).
* For \(q\ge13\) only degree-one primes matter. They are the pairs of roots of \(f\) and \(Y^2-Y-1\) modulo \(q\), including at ramification.

The generator list in [five.py](checks/five.py) contains 26 triples \((Q,a,b)\) for elements \(a+b\eta\), where \(a,b\) use the power basis of \(F\). It verifies
\[
      |N_{F/\mathbf Q}(a^2+ab-b^2)|=Q
\]
for each entry, and tests membership at the indicated norm by root evaluation or the quadratic factor at 11. The 26 elements cover all primes in range. Having the same norm as the prime forces equality of ideals. This proves the class number assertion.

There is one place of \(K\) at 5. In its ring of integers modulo 5 put \(\epsilon=\sqrt5\). This ring is \(\mathbf F_{5^5}[\epsilon]/(\epsilon^2)\). On local units the homomorphism
\[
         a+b\eta\longmapsto \frac{b}{2a+b}\pmod5
\]
extracts the coefficient relative to the constant term. It kills fifth powers and is negated by \(\tau\). The anti-invariant part of the global units modulo fifth powers has dimension \(7-3=4\) by Dirichlet's theorem and the degree-two norm and restriction identities. There is no fifth root of unity of order five in \(K\). The four units listed in the same file give rows
\[
 (1,0,0,0,0),\quad(0,3,0,1,1),\quad
 (2,1,2,3,2),\quad(4,2,4,0,1).
\]
The norm and rank checks are exact. Thus the map is injective on that four-dimensional part. This finishes (9).

## 3. Integral leading term and the trace lattice

The torsion of \(H^1(G_{J,p},\mathbf Z_p(2))\) is \(H^0(J,\mathbf Q_p/\mathbf Z_p(2))\), by the rational coefficient sequence. The cyclotomic image is full at 3 and 5. For \(F\) this follows from prime degree and nonnormality. For \(G\) it follows from ramification at 2. The minimum valuation of \(u^2-1\) for \(u\in\mathbf Z_p^\times\) is one at 3 and zero at 5. Consequently
\[
\begin{array}{c|cc}
                         &3&5\\\hline
 v_p(\#K_2(\mathcal O_J)) &0&0\\
 v_p(\#K_3(\mathcal O_J)_{\rm tors}) &1&0 .
\end{array}
\]
Combining with [the regulator calculation](regulator.md) gives
\[
 v_p\big(\zeta'_F(-1)/R_2(F)\big)
  = v_p\big(\#K_2(\mathcal O_F)/\#K_3(\mathcal O_F)_{\rm tors}\big)
                   \quad(p=3,5).
\]
This is the odd-prime Lichtenbaum formulation of the specified Bloch–Kato equalities by the integral comparison, see [BDJGRY, Theorem 2.3 and Remark 2.5(iii)](https://arxiv.org/abs/1909.09091v3). It uses the odd-primary part of the comparison of Huber and Kings and Quillen–Lichtenbaum. No assertion concerning the exponent at 2 follows.

Use the integral exact sequence with the natural Galois permutation action
\[
 0\longrightarrow T_p\longrightarrow
    \mathbf Z_p[\operatorname{Hom}(F,\overline{\mathbf Q})]
                \xrightarrow{\sum}\mathbf Z_p\longrightarrow0 .
\]
It gives the trace-zero lattice in the standard representation. The dual, used on the \(K\)-theory side, is the quotient by the diagonal copy of \(\mathbf Z_p\). At 5 one must keep these two descriptions separate. Over \(\mathbf Q\) the sequence splits, so Artin formalism divides the leading coefficient by \(\zeta(-1)\). Integrally the determinant of compactly supported cohomology is multiplicative by the exact triangle, and the archimedean lattices are exact because 2 is invertible. Equivalently one can use the dual sequence on global cohomology with the local factors included. Shapiro identifies the permutation term with the field term. Use the same finite set of places containing the ramified primes and \(p\) throughout, with imprimitive leading coefficients. The omitted Euler factors restore the primitive comparison multiplicatively, by rational exactness and the local determinant formula. Thus the odd-primary equalities for \(F\) and the rational Tate case imply the two equalities for \(V(-1)\) with the displayed lattice. This division is a determinant identity, so it does not require an integral splitting at 5.

One can also check the free and torsion terms on the dual side at \(p\) using the field complexes alone. At the primes outside \(p\) the permutation representation is ramified only at 13 and 347, with inertia a transposition there. Its order is a unit at both primes, so taking inertia invariants in the integral sequence is exact. The cohomology of the rational diagonal summand in degree one is precisely the torsion accounted for above, and the restriction takes it isomorphically to the torsion of the field summand. Degree two for the rational field is zero at both primes, as follows from \(K_2(\mathbf Z)\) of order two. Hence the surviving generator on the dual free line is represented by (7). This last description uses the primitive local conditions, including restoration of the local Euler terms if places were removed.
