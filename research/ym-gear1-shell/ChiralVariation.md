# The square-root test XXX. The chiral variation term in closed form

We combine the radial auxiliary functions of XXIX and the exact chiral coefficient of XXVII. The scalar comparison now varies continuously from the balanced to the one-sector case. In particular it does not need a prior global bound on the imbalance.

## 1. Conclusion

Use nonnegative \(u=f^2\) with \(0<R=\sum u^2,\ R+\sum u^4/24\le24\pi^2/11,\ u\le\sqrt6 m\) on the full unit lattice. Let \(\mu=u^2/R\). At each site or cube use any nonnegative unit vector \((\ell_+,\ell_-)\). Define
\[
\begin{gathered}
 \chi=\ell_+^2-\ell_-^2,\quad \alpha=|\mathbf E_\mu\chi|,\qquad
 \nu=(1-\alpha^2)/4,\quad t=\mathbf E_\mu \ell_+^2\ell_-^2,\quad
                   \nu-t=\operatorname{Var}_\mu(\chi)/4 ,\\
 f_s=f\ell_s,\quad c=4/\sqrt6,\quad
 {\cal A}=\tfrac12 E(f)+\tfrac32\sum_s E(f_s),\qquad
 {\cal J}=\sum u^2\sqrt{(125+37\chi^2)/162},\quad \kappa=74/81 .
\end{gathered}
\]
In this notation \(E\) is the lattice difference energy on unordered edges. For the following rows,
\[
 \boxed{\quad \frac{{\cal A}}{2cR}>
       a+\frac{3l}{4}(d\nu-t)_+,\qquad
        \frac{{\cal A}}{2c{\cal J}}>\frac{a}{\sqrt{1-\kappa d\nu}} .\quad}      \tag{1}
\]

| m | a | d | l |
|---:|---:|---:|---:|
| 0.0685 | 1.30622 | 0.902 | 2.27 |
| 0.1 | 1.28522 | 0.876 | 2.24 |
| 0.15 | 1.25293 | 0.837 | 2.19 |
| 0.2 | 1.22148 | 0.793 | 2.16 |
| 0.25 | 1.19098 | 0.748 | 2.13 |
| 0.28 | 1.17321 | 0.722 | 2.11 |
| 0.315397 | 1.15263 | 0.692 | 2.09 |
| 0.3195 | 1.15027 | 0.688 | 2.08 |
| 0.33 | 1.14427 | 0.679 | 2.08 |
| 0.39217 | 1.10951 | 0.627 | 2.04 |
| 0.4 | 1.10522 | 0.621 | 2.03 |
| 0.45 | 1.07838 | 0.58 | 2.0 |
| 0.5 | 1.05235 | 0.542 | 1.96 |
| 0.55 | 1.02715 | 0.507 | 1.92 |
| 0.6 | 1.00272 | 0.473 | 1.89 |
| 0.605 | 1.00032 | 0.47 | 1.88 |

For example at .3195 the second factor exceeds 1.2529 at zero net imbalance, 1.2246 at imbalance .5 and 1.1919 at imbalance .75. The factor at full imbalance is 1.15027. For stationary site data the quantity \(2c{\cal J}\) majorizes \(12\sum |T_x|/u_x\) with zero terms omitted. No other terms from XXVIII have been included in this comparison.

## 2. The mass fraction and a concave lower bound

For any \(0\le h\le f\), set \(p=\sum h^4/R\). As in XXIX use a volume profile of h with mass normalized by \(pR\), maximum squared value bounded by \(\sqrt6 m\), and normalized values \(z\in(0,1]\). Write \(I,Z_1,Z_2\) for its radial Green integral and the first two moments of z in the normalized variable of XXIX. The reserve satisfies
\[
        R(1+p\rho Z_2)\le24\pi^2/11,\qquad \rho=m^2/4
\]
since \(\sum h^8\le\sum f^8\). Consequently
\[
 \frac{E(h)}{cR}\ \ge\ \Phi(p)=
   \inf\ \frac{p}{\sqrt{8/11}\ I\sqrt{p/(1+\rho Z_2 p)}+(2m/3) Z_1} .           \tag{2}
\]
Here the infimum can be over all positive decreasing step profiles z bounded by one on the unit interval, independently of p. This follows by applying XXIX to finite supports and then cutting off. Use zero at \(p=0\).

The function \(\Phi\) is concave. Indeed for \(A=C\sqrt{p/(1+Bp)}\) and \(C>0,B\ge0\), one has
\[
 2A'+pA''=3A/(4p(1+Bp)^2),\qquad 2p(A')^2=A^2/(2p(1+Bp)^2).
\]
Thus \(p/(A+D)\) is concave for every \(D\ge0\). Infima preserve this property. On the mesh \(p=(i/20)^2\) take the lower bound \(p/U\), where U is the XXIX upper bound on the denominator for that p. In the verifier this uses argument \(m\sqrt p\) to put \(p\rho\) in the reserve, cap p to scale the continuous coefficient and the unmodified \(k=2m/3\) for the local term. Any positive b data would suffice for validity. The script rescales those for a nearby row in XXIX. Include \((0,0)\), and extend the chords of this polygon as affine lines on the whole real axis. Their pointwise **minimum** P is a lower bound on \(\Phi\) throughout the unit interval, since at each argument it is at most the chord from the containing interval. P is concave even if the tabulated slopes are imperfectly ordered.

## 3. Two endpoints in the overlap parameter

Relabel so \(v=\mathbf E_\mu\ell_+^2,\ w=1-v\le1/2\). Then \(\nu=vw,\ t\le\nu\), and the two fractions in (2) are \(v-t,w-t\). The exact quadratic checks are
\[
 P(v)+P(w)>a+l d\,vw,\qquad P(v-dvw)+P(w-dvw)>a .
\]
For each of the 400 ordered pairs of lines substitute the arguments in these formulas and minimize on \(0\le w\le1/2\), with \(v=1-w\). Also \(P(1)>a\) follows since \(P(0)\le0\). Concavity now gives the interpolated lower bound on \(\sum_s E(f_s)/(cR)\) for \(0\le t\le d\nu\). For larger t use \(\sum_s E(f_s)\ge E(f)\) by the chord identity, with \(E(f)/(cR)>a\) from XXIX's actual certified fractions, or from the same endpoint test. This proves the first inequality of (1).

Finally \({\cal J}/R\le\sqrt{1-\kappa t}\) by Jensen. For \(t\le d\nu\) the concave square root is at most its tangent at \(d\nu\). We verified
\(3l/4\ge a\kappa/[2(1-\kappa d/4)]\), which bounds the required slope uniformly. For \(t\ge d\nu\) use monotonicity of the square root. This proves (1).

## 4. Check

Run radsplit.py beside radialgreen.py from XXIX. All decisions are rational and work under python -O.
