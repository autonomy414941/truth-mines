# Fixing the sign in the integral module

This is a second derivation of the [order comparison](README.md). It avoids choosing a Shapiro coordinate for the regulator. The sign can be read off from a torsion-valued group action. It also gives the precise presentation and comparison to be tested at every even weight. The regulator inputs at weight two are still those of [the volume and cycle proofs](cycles.md).

## Classes and conventions

For each even \(n\ge2\) write
\[
 W_J=H^1(\mathcal O_J[1/3],\mathbf Z_3(n)),\qquad
 x=41^n-1,\qquad d=v_3(x)=1+v_3(n),
\]
where \(J=K,C,F,L\) is as in the README. All four have the same torsion module in \(W_J\), cyclic of order \(3^d\), via restriction. In fact \(\chi^n\) is trivial modulo \(3^d\) on the absolute group over the rationals, and the totally split place above \(41,y=35\) shows this precision is exact even on \(G_L\). Thus the class of
\[
                    w\mapsto(\chi^n(w)-1)/x                         \tag{3}
\]
is a generator by the divisible coefficient sequence. The action on this torsion by \(\operatorname{Gal}(L/K)\) is trivial. Here and below \(\chi\) denotes the cyclotomic character, and all classes use one choice of coefficient generator.

At these weights unrestricted continuous integral degree-one classes over \(J\) already factor through the group unramified outside 3 and infinity. On inertia elsewhere the action on the coefficients is trivial. The possible pro-3 tame image would transform under arithmetic Frobenius both by the residue cardinality and by its \(n\)-th power, so is zero. Thus for a prime-to-three subgroup fixing \(J\), invariants give exactly \(W_J\) by inflation-restriction, even in the presence of ramification at 2.

The two-term calculation (1) in the README works verbatim over \(C\) with \(x\) in place of \(1680\). In particular \(H^2\) over \(L\) and \(C\) vanishes, reduction gives all mod-three classes there, and
\[
                         (W_L)_H\simeq W_C
\]
by corestriction, since taking coinvariants commutes with the cokernel of the Shapiro column. Set \(R=\mathbf Z_3[H]\), \(D=s-s^{-1}\), \(N=1+s+s^2\), and \(e_\pm=(1\pm\tau)/2\). Here \(s\) is fixed by arithmetic Frobenius at \(v\) over \(41,y=7,t=12\), with the orientation in the README.

Take classes \(A_n,B_n\) over \(C,F\) in the odd \(K_{2n-1}\) localized at three, at weight two exactly \(A,B\) from [the cycles](cycles.md). For higher even weights require \(A_n\) anti under \(\tau\) with the same residual cocycle as \(A\) over \(C\), and \(B_n\) with restriction to \(L\) reducing to that of \(B\). Such choices exist. Over \(C,L\) the residual twist is trivial, the reduction maps are onto and the \(\tau\)-projectors are integral. Over \(F\) use the invariants just proved. The odd-prime Quillen–Lichtenbaum theorem and density give choices over \(\mathbf Z_{(3)}\), so real regulator coordinates are defined. All identifications between residual twists here use generators carried to generators.

We will also use the following detail for the trace \(T_n=N B_n\), suppressing restriction notation. The identity \(T_n=\operatorname{res}_{L/K}\operatorname{cor}_{F/K}B_n\) follows by summing the three embeddings. Since \(K\) is totally real, \(W_K\) is entirely torsion by the rank theorem. At weight two the local test proves \(T_2\) is a generator by evaluation at a split prime \(g\) above \(41,y=35\). Its reduction on \(G_L\) is nonzero, so \(T_n\) generates at every even weight. Write \(T_n=\eta_n t_n\), with \(t_n\) the class in (3). Then \(\eta_n\) is a unit modulo \(x\), and
\[
       A_n(v)\equiv T_n(g)\equiv\eta_n\pmod3.                         \tag{4}
\]
The first equality is the **common local scalar** assertion at 41. For (3), evaluation at \(g\) is one. Changing a representative by a coboundary has no effect modulo three.

## The sign as an extension relation

The residual anti character over \(C\) is a multiple of the quotient to \(H\), so \(A_n|_L\) is divisible by three in \(W_L\). There is a unique anti class \(U_n\) with
\[
                   3U_n=A_n|_L,\qquad \tau U_n=-U_n
\]
because the torsion is fixed. Division can be performed over \(\mathbf Z_{(3)}\) by the same reduction criterion. For an integral cocycle \(A_n\) and \(w\in G_L\), the cocycle identity gives
\[
  \chi^n(v) A_n(v^{-1}wv)
         =A_n(w)+(\chi^n(w)-1)A_n(v).
\]
On restriction the cocycle takes values in three times the lattice. One may divide pointwise, then anti-project. Any change to the divided class is fixed torsion. Thus
\[
 (s-1)U_n=\frac{x}{3}T_n,\qquad
                  D U_n=-\frac{x}{3}T_n .                           \tag{5}
\]
Indeed the right side before substitution in the first equality is \((x/3)A_n(v)\) times (3), and (4) suffices since \(xT_n=0\). In the second equality use \(D=(1+s^{-1})(s-1)\). For \(n=2\), \(x/3=560\equiv-1\bmod3\), so **\(D U_2=T_2\)**. This pins down the orientation of the real coordinate \(r(s^{-1}B)\) through the group action.

### Independent residue tests

The [sign checker](checks/sign.py) starts with only the quaternion data. It solves the finite five-term equations modulo three with constant class one, retains all exceptional residues, then verifies the equations on the entire projective line, including all three common exceptional collisions with all possible remaining arguments. It finds the oriented inert factor using the power sums \(P_j\) of the three cubic roots. For arithmetic \(q\)-power Frobenius the signed discriminant product of the README is \(P_{q+2}-P_{2q+1}\) by expansion. It evaluates the two transfers directly in \(\mathbf F_q\).

| \(q\) | oriented \((y,t)\) | split \(y\) | \(\ell(A)\) | \(\ell(T_2)\) at split prime | \((q^2-1)/3\bmod3\) |
|---:|---:|---:|---:|---:|---:|
| 41 | \(7,12\) | 35 | 1 | 1 | 2 |
| 389 | \(238,142\) | 152 | 2 | 1 | 1 |
| 569 | \(337,326\) | 233 | 2 | 1 | 1 |
| 821 | \(609,96\) | 213 | 2 | 1 | 1 |

For each row the argument with the local cyclic group in [cycles.md](cycles.md) applies since \(q\equiv-1\bmod3\) and \(9\nmid q^2-1\). It gives one common proportionality constant **within** that row. Thus \((q^2-1)\ell(A)/(3\ell(T_2))\equiv-1\bmod3\), exactly as required by (5). Reversing the orientation while retaining the real upper root fails all four tests. This is a check on using the same Frobenius convention throughout.

## The equivariant presentation

Let \(a=-x/3\), or any lift of it modulo \(x\mathbf Z_3\). In particular take \(a=1\) at \(n=2\). For \(G=S_3\) and \(P_\pm=\mathbf Z_3[G]e_\pm\), there is an exact sequence
\[
     0\longrightarrow P_+\xrightarrow{\,e_+\mapsto(aN,-D)\,}
           P_+\oplus P_-\xrightarrow{(B_n,U_n)}W_L\longrightarrow0 .  \tag{6}
\]
Coordinates in the source and middle modules are over \(R\) on \(e_+,e_-\) as appropriate. Indeed (5) gives the relation, with the correct action of \(\tau\). After corestriction \(U_n\) gives \(A_n\) exactly since three times their difference vanishes in the anti part. The class of \(B_n\) gives the torsion generator over \(C\), by base change for the trace. The anti part over \(C\) has rank one, and \(A_n\) is primitive there by (4). Hence the classes generate by Nakayama over \(R\). The first map is injective as multiplication by \(D\) has kernel \(\mathbf Z_3 N\) and \(aN^2=3aN\ne0\). The \(D\)-image is the saturated augmentation ideal, so after eliminating its two free pivots the one remaining relation on the underlying lattice is \(3aN\) in the first copy. Thus the presented module has rank three and torsion of order \(3^d\), the precise rank and torsion of \(W_L\). This proves exactness, including torsion.

## Determinant comparison

On restriction to \(H\), wedge the relation column with the lifted class. The resulting determinant coordinate is
\[
                    \Psi(b B_n+u U_n)=D b+a N u .                   \tag{7}
\]
The integral determinant has lattice \(R\) in this coordinate by (6), including the effect of torsion. A projective presentation of the actual cohomology module suffices here since it is the only nonzero global cohomology of the column and the integral Betti term is projective. More precisely, dualize compact supports as in [the comparison](README.md#2-a-determinant-coordinate-with-a-fixed-sign). The complex has cohomology \(W_L\) in degree zero and the odd Betti lattice in degree one. Its truncation extension splits since the latter is projective. We use the same base embedding for both real coordinates.

Write \(r_A=r(A_n)\), \(r_B=r(s^{-1}B_n)\). In the Betti coordinate \(\sum r(s^{-j}Z)s^j\), the regulator sends \(B_n\) to \(Dr_B\) and \(U_n\) to \(N r_A/3\). Thus the regulator relative to \(\Psi\) has components \(r_A/(3a)\) and \(r_B\). As the two nontrivial characters are conjugate by \(\tau\), their leading terms agree. Artin formalism gives the following pair of normalized components:
\[
             z_0=3a\,\zeta'_C(1-n)/r_A,\qquad
             z_1=\zeta'_F(1-n)/(\zeta_K(1-n)r_B).                   \tag{8}
\]
Suppression of the Euler factor above three makes an order unit change, since it has components \(1-9^{n-1},1\). There is no omitted prime at two for \(L/C\). When using restriction of the full equivariant class, one can first include two on both sides. The determinant of the added finite Euler complex cancels the corresponding removed Euler factor by the localization triangle. This is essential since the factor at two need not be a 3-unit. Equivalently use the intrinsic restriction map on relative classes, which is independent of the auxiliary set.

For all even \(n\), rationality and integral triviality at three for the full comparison are equivalent to the two ratios in (8) being rational 3-units with the same residue. To see this, first apply the cyclic order test of the README to (7). The trivial quotient of the full class is zero by the abelian theorem over \(K\). The induction identities and the explicit unit lift in the README give sufficiency. Conversely rationality gives rational ratios on the split rational constituents and restriction gives the unit test. This is a criterion. The evaluations of these ratios at weights above two remain open here.

At \(n=2\), using \(a=1\) and the common \(c\) of [the volume calculation](cycles.md), one obtains
\[
           (z_0,z_1)=(1/(10c),4/c),\qquad
              z=c^{-1}(4-13N/10)\in R^\times .                     \tag{9}
\]
Substituting the opposite relative sign would fail the common residue condition. The numerical pair differs from the Shapiro pair of the README since (6) uses a different integral basis. Both methods test the same determinant lattice.

### A reduced determinant check

There is also a direct calculation of the three multiplicity determinants, with the same comparison convention and with finite local modifications cancelled. The rational target of (7) is \(P_-\) after inverting three, and a section sends \(e_-\) to \((-D/3,N/(9a))\). Indeed \(D^2=N-3\). The matrix of the relation and section, in the indicated order, is the \(G\)-linear automorphism of \(P_+\oplus P_-\) over \(\mathbf Q_3\) given by these two columns. Its determinants on trivial, sign and standard multiplicities are respectively
\[
                            (3a,\ (3a)^{-1},\ 1).
\]
For the standard representation use the two \(\tau\)-eigenlines. The diagonal contributions of \(N\) vanish and the two off-diagonal entries have product \(-1\) since \(D^2=-3\). On the sign multiplicity the regulator relative to (7) is \(r_A/(3a)\). On standard it is \(r_B\). Thus multiplying the target over regulator by the splitting determinant gives
\[
     \left(3a\zeta_K(1-n),\
        \frac{\zeta'_C(1-n)}{\zeta_K(1-n)r_A},\ z_1\right).
\]
The first two multiply to \(z_0\), as required by cyclic restriction. This check uses the equality of integral cohomology after cancelling the extra primes. At two the inertia order is two, so the local term is on the projective permutation module induced from the trivial inertia character. Its finite determinant is computed by the same Euler polynomial as the imprimitive change. At three the missing Euler polynomial on the trivial constituent is a unit congruent to one modulo three.

At weight two the tuple is \((1/10,1/c,4/c)\). A single representative in the full order is
\[
                   (1/10)e_+ +10 z e_- ,
\]
where \(z\) is the central unit in (9). Its inverse is \(10e_++z^{-1}e_-/10\). This verifies the phase at the multiplicity level as well. The [matrix check](checks/presentation.py) tests the splitting, group action and unit on the integral order. It uses no regulator approximations.

The external comparison steps are those specified in the README. This audit is a second mathematical argument and an arithmetic cross-check. It does not constitute independent peer review or a formal verification of those steps.
