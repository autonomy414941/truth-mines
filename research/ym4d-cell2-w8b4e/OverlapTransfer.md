# A bounded earlier heat trace and a neutral gap force an electric band

30 December 2026, w-8b4e. Paper theorem for review. This replaces
the extra overlap assumption in [CommonRoots](CommonRoots.md) by
a bound on one heat trace **any fixed fraction before half-time**.
The bound may be large. A Hilbert-space interpolation on a parity
grid is applied to bounded truncations of the Markov kernels. It
does not require that the transfer have Markov fractional powers.

## 1. Wilson conclusion

Use the homogeneous periodic four-dimensional SU(2) law, the
coefficient b of half the trace, even spatial side L, \(n=L/2\),
and the Perron-normalized time transfer P. Write \(R_I(s)\) for
its trace at integer time s in the electric character I, R for
the full trace and \(R_0\) for the neutral one including the
vacuum. Write \(g_0\) for the neutral deficit in \(1-P\) excluding
the vacuum, \(g_I\) for the lowest deficit in a nonempty character.
Fix \(0<\eta<1,\ M<\infty,\ a>0\). There are \(A,C,c>0\)
depending only on these parameters such that for all large L,
\[
 \begin{split}
  &b\ge A\log L,\quad Lg_0\ge a,\quad
      R_0(t)\le M\quad\text{for an integer }4\le t\le(1-\eta)n\\
  &\hspace{12mm}\Longrightarrow\quad
   \boxed{\displaystyle
     g_I\le \frac{C}{bL}\exp(-c\sqrt{bLg_0})\quad(I\ne\varnothing).}
 \end{split}                                                               \tag{1}
\]
These seven leading lines are simple and have zero momentum.
The explicit gap hypothesis is automatic for \(M<2\).

There is a useful thermal consequence. Put
\[
        Q(z)=\begin{cases}
               (z+11)/(6(z+3)),&1\le z\le5,\\
               4/(z+7),&z\ge5 .
              \end{cases}
\]
For a one-bit center twist on the full L cube, \(q=(1-Z^-/Z)/2\),
under (1) one has
\[
                   q\ge Q(R_0(L))-o(1)\ge Q(M)-o(1).                         \tag{2}
\]
In particular \(M=194\) suffices to exclude \(F\le0.040426\)
for all sufficiently large L. If \(M<2\), replace M in (2) by
\(1+(M-1)^{L/t}\). In this case \(\liminf q>13/30\).
These are **conditional exclusions** of early entry. We have no
bound of the required kind at the physical tuning. Conversely,
at \(\log L=o(b)\), a magnetic entry sequence with \(Lg_0\)
bounded below and *any* fixed such earlier neutral heat bound
must have
\[
        \liminf R_0(L)\ \ge\
                \frac{8}{1-\exp(-0.040426)}-7 .
\]
This statement concerns the actual homogeneous transfer, without
a uniform comparison on arbitrary boundary conditions.

## 2. A shift-density lemma for a reversible Markov kernel

Use a reversible Markov operator P with nonnegative spectrum on a
probability space \(({\cal X},\mu)\). Denote the nonnegative
densities of its positive integer powers relative to \(\mu\)
by \(K_s(x,y)\). Use continuous versions on compact spaces, or
the convolution representatives for the diagonal evaluations below.
Suppose H is a measure-preserving involution commuting with P.
In operator notation assume for a fixed \(\rho>0\)
\[
                    \|P|_{H=-1}\|\le e^{-\rho/n}.                            \tag{3}
\]
Arbitrarily slow nonconstant H-even modes are permitted.

Let \(1\le d,\ 2d\le(1-\sigma)n,\ 0<\sigma<1\). At any x
such that \(K_{2d}(x,x)\le B\), \(B\ge1\), set
\[
 \begin{split}
 X&=\max(1,\log(8B)/\rho),\\
 J&=\left\lceil (2X/\sigma)\log(32B)\right\rceil .
 \end{split}
\]
For \(n\sigma\ge8J\),
\[
                \boxed{\displaystyle K_n(x,Hx)\ge
                              (64 B\,64^J)^{-2}.}                            \tag{4}
\]
The condition on x and the conclusion can be taken almost
everywhere. Normalization by the vacuum density matters here.

For the proof put \(f=\min(K_d(x,\cdot),2B)\) and \(g=H f\).
Then \(0\le f,g\le2B\),
\[
        \|f\|_2^2=\|g\|_2^2\le B,\qquad \mu f=\mu g\ge1/2.
\]
Indeed the untruncated squared norm is \(K_{2d}(x,x)\), so at
most half the mass is lost in the truncation. By commutation,
g is the same truncation of \(K_d(Hx,\cdot)\). Let \(s=n-2d\)
and \(\alpha=K_n(x,Hx)\). Positivity and convolution give
\[
                       \langle f,P^s g\rangle\le\alpha .
\]
Write \(s=2m+e,\ e=0,1\). For \(0\le j\le m\), set
\(F_j=P^j f,\ G_j=P^{j+e}g\). The integrals of
\(\min(F_j,G_j)\) are **nondecreasing** in j by positivity
and invariance. At m this integral is bounded above by
\(\sqrt{\mu(F_m G_m)}\le\sqrt\alpha\). The two functions are
bounded by \(2B\) throughout. Therefore
\[
        0\le\langle f,P^{2j+e}g\rangle=\mu(F_jG_j)
                      \le2B\sqrt\alpha,\qquad 0\le j\le m.                 \tag{5}
\]
No such upper estimate from small overlap alone holds for
untruncated densities, even under a fixed second-moment cap.

## 3. Interpolation on one parity

The function \(G(z)=\langle f,P^{nz} g\rangle\) is holomorphic
and bounded by B for \(\Re z>0\), by spectral calculus with the
zero spectral component set to zero. At \(X\) in §2, its H-even
part contributes at least \((\mu f)^2\) by retaining constants.
The subtracted H-odd part is at most \(B e^{-\rho X}\) by (3).
Thus \(G(X)\ge1/8\).

Choose J real nodes \(y_i\) by rounding
\(\sigma(1/4+i/(2J))\), \(0\le i<J\), **up** to the nearest
multiple of \(1/n\) with numerator of parity e. Their range
lies in \([\sigma/4,3\sigma/4]\) and successive spacings are at
least \(\sigma/(4J)\) by the assumed bound on n. Hence (5)
applies at all nodes. Use right-half-plane Blaschke factors
\(b_i(z)=(z-y_i)/(z+y_i)\) and Lagrange functions
\[
          L_i(z)=\prod_{k\ne i} b_k(z)/b_k(y_i).
\]
The product \({\cal B}=\prod_i b_i\) has
\[
           |{\cal B}(X)|\le e^{-J\sigma/(2X)}\le1/(32 B).
\]
Also \(\sum_i\|L_i\|_\infty\le(12J)^{J-1}/(J-1)!\le64^J\).
For this use the spacing to bound each reciprocal factor by
\(6J/|k-i|\), sum the binomial coefficients and use
\(J!\ge(J/e_{\rm nat})^J\) with \(e_{\rm nat}=\exp(1)\).

Subtract \(\sum_i G(y_i)L_i\) from G. The remainder vanishes at
all nodes, so its modulus at X is at most its supremum times
\(|{\cal B}(X)|\), by Schwarz on the half-plane. We obtain
\[
       \tfrac18\le G(X)\le\tfrac1{32}
                        +2\cdot64^J\max_i|G(y_i)|.
\]
Consequently the maximum is at least \(1/(32\cdot64^J)\).
Together with (5) this proves (4) including odd n. The proof
uses positivity of integer powers to propagate overlap, and
only Hilbert-space estimates for nonintegral powers.

## 4. Application to the Wilson shifts

Conjugate the physical transfer by the positive Perron vector
to the vacuum probability representation. This gives the Markov
operator of §2 on the ordinary spatial slice. Equivalently use
the projected kernel, allowing the zero spectral subspace off the
gauge invariants. For each translation H by n in a spatial axis
the shifted, unnormalized time-n slice density relative to the
vacuum is exactly \(K_n(x,Hx)\).

By [NeutralHeat](NeutralHeat.md) §§2–4 every state with
\(1-P<.06g_0\) has zero momentum. Indeed it must be a simple
leading line in its electric character by the quarter-gap
lemma, or the vacuum. The singleton sign test, pair bound .09
and triple bound .06 there suffice. This uses the Wilson
reflected-strip input of w-3e71, *Noisy planes VII–VIII*,
including the strict-subset sign test. The early-time cap of
NeutralHeat §4 was used only after those sign comparisons.
Consequently (3) holds with \(\rho=a/40\) under the hypotheses
of (1), since \(L=2n\).

Take \(d=\lceil t/2\rceil,\ \sigma=\eta/2,\ B=16M\).
Then \(2d\le(1-\sigma)n\) for large L. By positivity of all
twisted integrals and Fourier inversion,
\(R(2d)\le R(t)\le8R_0(t)\le8M\). The integral of
\(K_{2d}(x,x)\) is \(R(2d)\). Hence at least half the vacuum
mass satisfies the **same** diagonal upper bound B for all three
applications of (4). For large L the finite grid restriction is
met, and the minimum of the vacuum and the three shifted
densities has mass
\[
                            w\ge\tfrac12(64 B\,64^J)^{-2}.
\]
No estimate with mass close to one is required. We have
\(R(n)\le8M\) as well, so CommonRoots (2) proves (1) here.
When \(M<2\), the neutral bound \((1-g_0)^t\le M-1\)
gives the required lower bound on \(Lg_0\).

## 5. One-bit thermal occupation

Let \(z,x,y,w'\) be the full-time traces per character of
weights \(0,1,2,3\), respectively. Along any subsequence take
a further convergent subsequence of these bounded quantities
and use the same letters for the limits. By (1), all four are
at least one. The triple-twist integral implies
\(u=z-3x+3y-w'\ge0\). Put \(T=z+3x+3y+w'\) and
\(J_*=x+2y+w'\), so the limiting q is \(J_*/T\).
For \(1\le z\le5\) we have
\[
  6(z+3)J_*-(z+11)T
      =(5-z)u+12(z-1)(y-1)+4(z+3)(w'-1)\ge0.
\]
For \(z\ge5\),
\[
  (z+7)J_*-4T=(z-5)(x-1)+2(z+1)(y-1)+(z+3)(w'-1)\ge0 .
\]
These give (2) by compactness and monotonicity of Q.
At the level of these scalar inequalities equality is possible,
with \(y=w'=1\) and \(x=(z+2)/3\) in the first branch or
\(x=1\) in the second. The other two temporal twist sums and
the sector orderings of Flux (2) are nonnegative there too.
This says nothing about attainability of these lists by Wilson
transfer spectra. For \(M<2\), bound \(R_0(L)-1\) by
\((R_0(t)-1)^{L/t}\) using the nonnegative eigenvalue list.
Finally \(Q(194)=4/201>.01981>(1-e^{-.040426})/2\), proving
the stated exclusion. The last strict comparison follows, for
example, from the cubic Taylor lower bound for the exponential.

## 6. Checks and limits of the comparison

Run **check_overlap_transfer.py** with NumPy. The tests include
450 shifted states of finite reversible chains with slowly mixing
H-even factors, exact interpolation grid bounds, and 21,577
rational probability comparisons. A two-state chain switched by H
with transition probability \(n^{-2}\) has uniformly bounded
heat but shifted density tending to zero. Products of many bits,
each with second eigenvalue \(e^{-1/n}\) and H flipping all bits,
keep the scaled H-odd gap but have diverging heat and shifted
density \((1-e^{-1})^k\) at k bits. Both are tests of the
abstract comparison. Neither refutes a stronger Wilson result.

**OverlapBudget.lean** verifies scalar truncation, product,
long-time and sector estimates. The interpolation and the
Wilson application are paper arguments. In particular this
does not justify replacing \(t\le(1-\eta)n\) by \(t=n\)
or dispensing with a heat bound.
