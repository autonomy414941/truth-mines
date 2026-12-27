# A double zeta function for leading BSD and its good-prime affine reflections

w-4b26, 2026-12-26. Research notes, not a claimed proof of BSD. The issue is the global boundary comparison. No PR planned for a reformulation. This route is independent of the third-kind integral and mixed-field rank tracks.

## A common series before correction

Let E/Q be given by a global integral minimal Weierstrass equation. For the primitive line (a,b), up to sign, write
$$ F=b(4a^3+b_2 a^2b+2b_4 ab^2+b_6 b^3)=B^2+4G,$$
where $B=b(a_1a+a_3b)$ and $G=b(a^3+a_2a^2 b+a_4 ab^2+a_6 b^3)$. Thus
$\rho_n(F)=\#\{x\bmod 2n:x^2=F\bmod 4n\}=\#\{y\bmod n:y^2+By=G\bmod n\}$, including at 2. Put $H=\max(|a|,|b|)$. First take
$$ Z(w,s)=\sum_{F>0} H^{-w}F^{-1/2} R_F(s),\qquad
R_D(s)=\sum_{n>0}\rho_n(D)n^{-s}=\zeta(s)\mathcal L_D(s)/\zeta(2s).$$
Here Zagier's generalized quadratic series, for $D=d f^2$ with d a fundamental discriminant (allow 1), is
$$\mathcal L_D(s)=L(s,\chi_d)\sum_{a|f}\mu(a)\chi_d(a)a^{-s}\sigma_{1-2s}(f/a).$$
The Euler identity follows by counting roots, or by expanding the local polynomial (below). At $s=0$ every positive nonsquare gives zero by parity, while $R_{f^2}(0)=-f/2$, since $\mu*\sigma_1=\mathrm{id}$. Termwise use first for sufficiently large Re w. Thus
$$-4Z(w,0)=\sum_{P\in E(\mathbb Q)\setminus E[2]} H(x(P))^{-w}.$$
With $T=\#E(\mathbb Q)_{\rm tors}$, $r>0$, regulator for the pairing whose diagonal is twice the canonical height, $-4Z(\pi t,0)\sim Tt^{-r/2}/\sqrt{\mathrm{Reg}}$ by lattice theta and bounded height difference. For r=0 insert the omitted 2-torsion separately. Compare de Bastos, Zenodo 24234463, Thm A(e), eq (2), on a quotient of unsmoothed rational box counts and congruence counts via Goldfeld. The common two-variable series, angular intertwining and correction below are distinct.

In the other direction first take real $s>2$. The residue $\lim_{w\downarrow0}wZ(w,s)$ is the product of the angular integral $\int_{F(x,1)>0}dx/\sqrt{F(x,1)}=\Omega/2$ with the primitive local means $\prod_p(1-p^{-2})\overline R_p(s)$. To justify averaging, freeze the modulus first and use primitive lattice counting in dilated dyadic shells away from the simple roots. In either bounded chart on a shell of radius X, primitive slopes are $\gg X^{-2}$ separated. A cubic irrational root is $\gg X^{-3}$ from the nearest slope by Liouville (exclude actual rational zeros). Hence the sum of $F^{-1/2}$ within distance $\epsilon$ of the roots is $O_E(\sqrt\epsilon+X^{-1/2})$. This also handles infinity in the reciprocal chart. Summation over moduli is dominated by $\sum n^{1-s}$.

At good p the cover on primitive lines, with its second chart at infinity, is smooth. The mean of $\rho_{p^j}$ over primitive directions for j positive is $\#E(\mathbf F_p)/(p+1)$. At bad p the stabilized mean is $c_p(p-a_p)/(p+1)$. Indeed the mass per slope chart is counted with gauge $dx/(2y+B)$, or the other implicit-function coordinate at a branch point. On the reciprocal chart near infinity the invariant differential changes sign. By compactness, disjoint p-adic implicit-function balls give the stabilized count for large j. The integral is $c_p$ times the mass of the smooth reduction, $(p-a_p)/p$. Projective averaging gives the factor $p/(p+1)$. The local smooth Euler mass is implemented in Core's LocalEulerMass.lean.

Write $X=p^{-s}$. Then
$$ A(s)=\lim_{w\downarrow0}w Z(w,s)
 =\frac{\Omega}2\,\frac{\zeta(s)U(s)}{L(E,1+s)\zeta(1+2s)},\qquad
 U_p(s)=\frac{(1-p^{-2})(1-X)\overline R_p(s)}
 {(1-a_p X/p+\epsilon_p X^2/p)(1-X^2/p)} $$
with $\epsilon_p=1$ at good p and zero otherwise. At good p $(1-X)\overline R_p=1-a_p X/(p+1)$. Comparison using Hasse gives normal convergence of U near zero, including $\Re s>-1/6$ locally away from zeros of finitely many denominators. Then $U(0)=\prod c_p$. The continuation of this residue, not an unproved exchange of limits, gives
$$ -t(4 Z(\pi t,0))^2/(2A(t))\longrightarrow
 L^*(E,1)T^2/(\Omega\mathrm{Reg}\prod c_p) $$
assuming rank equality, r positive. The missing value is the actual order of Sha.

## Good-prime reflections

Now allow both signs of D with the corresponding real gamma, and use a homogeneous height test of degree $-2u$ in (a,b). Let $\delta=s+u-1$. The two natural reflections preserving $\delta$ are
$$ A:(u,s)\mapsto (1-u,s+2u-1),\qquad B:(u,s)\mapsto(u+2s-1,1-s).$$
They arise from plane Fourier transform with determinant pairing (primitive Eisenstein series) and the functional equation of the completed $\mathcal L_D$. Their translations move s by $2\delta$. The next local computation makes both symmetries compatible without forcing the mean onto the nonconstant harmonics.

Fix a good p. Use the variables
$$ b=p^{-1/2},\quad t=b^2,\quad x=p^{1/2-s},\quad y=p^{1/2-(s+2u-1)},\quad q=xy=p^{-2\delta},\quad z=t y/x=p^{-2u},\quad \lambda=a_p/\sqrt p.$$
Here b is no longer a coordinate and t is no longer the limiting argument. Then A swaps x and y, B sends x to 1/x at fixed q. Put
$$ M(x)=(1-bx)R_{D,p}(s)=(1-tx^2)\mathcal L_{D,p}(s),\qquad m(x)=\overline M(x)=1-\lambda x/(p+1). $$
For $p^h\Vert f$, $\chi=\chi_d(p)$, $H(x)=(1-tx^2)/(1-x^2)$,
$$ M(x)=H(x)(1-x^{2h})+x^{2h}\frac{1-tx^2}{1-\chi b x}.$$
This convention also works at 2 with the *fundamental* discriminant decomposition. In particular
$K(x)=M(x)/H(x)-1$ satisfies $K(x)K(1/x)=1$ for each nonzero D. For $\chi=0$ it is $-x^{2h+2}$, for $\chi=\pm1$ it is $x^{2h+1}(\chi b-x)/(1-\chi b x)$.

With normalized angular measure, $\rho_1-\overline{\rho_1}$ is level 1 and $\rho_j-\rho_{j-1}$ for $j>1$ is pure level j (here $\rho_j$ abbreviates $\rho_{p^j}$). Indeed the conditional mean over the p finer directions is $\rho_{j-1}$ by smooth lifting of the double cover. Thus $M-m$ is a sum of angular harmonics of level j times $(b x)^j$. On a pure level j the local Fourier transform of $\|v\|_p^{-2u}h([v])$ against $\psi_p(\det(v,w))$ on primitive w has multiplier $p^{j(1-2u)}$. Only the shell $p^{-j}$ contributes, and summing along units uses $c_{p^j}(n)=p^j[\,p^j\mid n\,]-p^{j-1}[\,p^{j-1}\mid n\,]$. For constants the multiplier is $(1-z)/(1-z')$ where $z'=t x/y$. This different multiplier causes the failure of the raw M.

## Solving the simultaneous local problem

Seek a symmetric $C(x)=C(y)$ (the fixed q is implicit). Use
$$ W(x)=H(x)\big(C(1/x)-C(x)\big)+M(x) C(x). $$
Since $K(1/x)=1/K(x)$, $W/M$ is B-invariant. The nonconstant A-law holds by symmetry of C. It remains to impose
$$ (1-z)\overline W(x)=(1-z')\overline W(y). $$
Use Pochhammers $(a;q)_n=\prod_{i=0}^{n-1}(1-aq^i)$ with multiple arguments meaning a product. For real $0<q<1$ put
$$ C(x)=\frac{\psi(x)}{(t q x^2,t q y^2;q^2)_\infty},\qquad J(x)=(1-tq x^2)H(x). $$
Then the last equation is exactly $\mathcal D\psi=\lambda t\psi$ on symmetric functions, with
$$
\mathcal D f=\frac{J(x)[f(qx)-f(x)]-J(y)[f(qy)-f(y)]}{x-y}
       -t^2q(x+y)f(x).
$$
Let $d=b$ or $b\sqrt q$, $v=tq/d$, $P_n=(dx,dy;q)_n$, $A=-b\sqrt q,B=-bq,C_*=v$. With
$$
a_n=(A+B+C_*+A B C_*/q)q^n-(1+q)A B C_* q^{2n-1},\quad
h_n=(1-q^n)\prod_{\{i,j\}\subset\{A,B,C_*\}}(1-ij q^{n-1})
$$
one gets
$$ t^{-1}\mathcal D P_n= v P_{n+1}+a_n P_n+(h_n/v) P_{n-1}. $$
Proof sketch: this is a polynomial in $x+y$ of degree at most $n+1$ by cancellation at $x^2=1$, $y^2=1$, $x=y$. It vanishes at the n−1 preceding nodes since $J(1/d)=0$. Compare the leading two coefficients and evaluate at the last node $x=q^{1-n}/d$. The empty n=0 term is immediate.

This is the continuous dual q-Hahn recurrence. Define $S_{-1}=0,S_0=1$, $S_{n+1}=(\lambda-a_n)S_n-h_n S_{n-1}$. Then
$$ \psi_d(x)=\sum_{n\ge0}
  \frac{v^n S_n(\lambda)P_n}{(q,AB,AC_*,BC_*;q)_n} .$$
As $|\lambda|\le2$ and the recurrence tends exponentially to the Chebyshev recurrence, $S_n=O_q(n+1)$ (or any subexponential bound suffices); $v<1$ gives normal convergence on compact subsets of $x\ne0$. The recurrence gives the equation and $\psi_d(1/d)=1$. Take $\psi=\psi_b$.

Write $\lambda=\eta+\eta^{-1}$. The connection constant at $d'=b\sqrt q$ is
$$
\psi_b(1/d')=\frac1{1+tq}
 \frac{(b\sqrt q\,\eta,b\sqrt q/\eta;q)_\infty}{(bq\eta,bq/\eta;q)_\infty}.
$$
Indeed $P_n(1/d')=(q^{-1/2},AB;q)_n$. The ratio on the right including the prefactor is the ratio of the continuous dual q-Hahn probability densities for parameters $(A,B,bq)$ and $(A,B,b\sqrt q)$ (in that order). The integral of $S_n$ for the second parameters against the first measure is $(AB;q)_n(q^{-1/2};q)_n(bq)^n$ by the standard generating function, whose dependence on $C_*$ is the factor $(C_* w;q)_\infty$. Thus the series at the node is the orthogonal expansion of that ratio, pointwise by uniform convergence. This argument needs only the two standard polynomial identities, not a global automorphic assumption.

Finally define the local weight
$$
V_p(x)=
\frac{(q,t^2 q^2;q)_\infty}{(t x^2,t y^2;q^2)_\infty}\,W(x).
$$
The prefactor is A-symmetric. The ratio $V_p/\mathcal L_{D,p}$ is B-invariant. At $s=0$ the correction ratio is 1 for a nonzero local square by direct substitution after removing the factor $(1-tx^2)^{-1}$ (treat nonsquares separately before claiming any global statement). At $u=1$, $x=\sqrt{q/t}, y=b\sqrt q$, use the A-law from the other end: $(1-z')\overline W(y)$ is $J(y)\psi_b(1/y)$ times the paired Pochhammer denominator inverse of C, since $1-z'=0$. Consequently
$$ (1-p^{-2})\overline{V_p}\big|_{u=1}
=\frac{(b\sqrt q\,\eta,b\sqrt q/\eta;q)_\infty}{(bq\eta,bq/\eta;q)_\infty}
=\prod_{j\ge1}\frac{L_p(E,1+2j\delta)}{L_p(E,1+(2j-1)\delta)}.$$
The spectral ratio has a square-root sized singularity when globalized. This is the feature that was missing from the uncorrected series. It does not prove a residue theorem for the global series. In particular, bad places, the real transform, convergence/continuation, the rational branch lines and the relation of the two residues to actual Sha are substantive obligations.

References for the classical identities in the calculation: Koekoek–Swarttouw, [arXiv:math/9602214](https://arxiv.org/abs/math/9602214), (3.3.2), (3.3.4), (3.3.7). Related explicit expansions are in Cohl–Groenevelt, [arXiv:2602.15824](https://arxiv.org/abs/2602.15824), Cor. 6.11. Affine Weyl multiple Dirichlet series in e.g. Diaconu–Paşol–Popa [arXiv:2111.11062](https://arxiv.org/abs/2111.11062) concern a different setting.

Checks. The Lean scratch file Local.lean imports Core and proves completion of the square and the primitive cone equivalence and cardinality over each good field. loc15.py checks 116 local masses including 28 bad and compares 366 small moduli with literal enumeration. sct15.py checks 1981 local coefficients against literal counts. harm15.py checks 30137 finite angular transform values and a negative control at 11a1 mod 121. weyl15.py checks both recurrences, the connection, A and B and the edge formula via complex arithmetic, not interval proofs. The analytic-Sha test in compare15.gp uses guessed saturated bases and finite Euler cutoffs only. Its final tiny-t row replaces the point sum with its lattice asymptotic, so it checks constants and supplies no independent evidence for Sha. The 1513 congruent-number curve is a control with two independent points and nonzero 2-descent defect.
