# The square-root test XCV. Seven shells and a reciprocal potential on the primal and dual lattices

Assume a Wilson stationary SU(2) field on the full unit lattice with \(S=\sum_p(1-\Re P_p)\le12\pi^2/11\), with half trace as real part. As in XCII take either the integer sites or the centers of elementary four-cubes. At each point take the 24 faces containing that site or contained in that four-cube, respectively. Let \(H=U^2\) be a quarter of the sum of squared chords, \(u^2\) the corresponding squared-sine sum with the same factor and \(R=\sum u^2\). Write \(c=4/\sqrt6\) and \(E(f)\) for the nearest-neighbor energy, each edge counted once.

| lattice | upper H | lower \(E(\sqrt u)/(cR)\) if nonflat | upper \(cU/{\cal L}\) | upper \(cu/{\cal L}\) |
|---|---:|---:|---:|---:|
| sites | 1.327665 | 1.13682 | .920 | .9055 |
| four-cubes | 1.960343 | 1.10550 | .953 | .9265 |

The last two columns are **form inequalities for every test** in the energy completion. For instance \(c\sum U |f|^2\le.920\, E(f)\) on sites. For the four-cube remainder in the one-shell question §10 the lower bound gives
\[
                  \mathfrak D_\eta > .10550\, (2 c R)                           \tag{1}
\]
on any putative nonflat stationary solution and any weight where the expression is defined. Indeed the on-shell force vanishes and the expression becomes \(2 E(\sqrt u)-2cR\). Thus an independent upper bound at this price would suffice. The estimates below only give the lower direction.

## 1. Stationary inputs

Continue XCIII, so \(s=1-\Re P<.25,\ D_e=\sum_{p\ni e}s_p<.90,\ C_p=\sum_{e\subset p}D_e<3.32\). The same moment systems as XCII with new depths and intervals give the following lower bounds using \(S\le10.76685\).

| mark | depth | objective | lower bound times \(10^{16}\) |
|---|---:|---|---:|
| arbitrary square | 6 | \(-C_p\) | −31712260071920451 |
| arbitrary site | 7 | \(-2H_x\) | −26553284206874574 |
| arbitrary four-cube | 7 | \(-2H_x\) | −39206850173781749 |

In particular \(C<3.18\). The last two rows still use 3.32. None of these objectives requires marking a global maximum. For nonflat fields \(R>0\). As usual
\[
      u^2\le H-H^2/24,\qquad \sum H=2S .
\]
Hence \(u\le\sqrt6\,m\) at \(m=.45721,.54776\), respectively. The radial calculation of XCII with these two values, the same angular comparison and new piecewise affine coefficients gives the bounds .853740758 and .878665377, respectively, on \(cR/E(\sqrt u)\) **before adding** .0259. There are 9,148 and 10,142 nodes in the exact polynomial checks. Adding the fee and inverting gives the displayed lower bounds.

## 2. A reciprocal form price

We prove the following stronger versions of the form estimates. For each row, put \(z=X/(\sqrt6\,m)\). Then
\[
 \boxed{\quad \sum_x\frac{c X}{a-b z}|f|^2\le E(f) .\quad}                     \tag{2}
\]
The two pairs \((a,b)\) give separate estimates.

| lattice | X | m | \(\rho\) | first pair | second pair |
|---|---|---:|---:|---|---|
| sites | U | .4705 | 0 | (.920,0) | (.9999,.1094) |
| four-cubes | U | .5717 | 0 | (.953,0) | (.9999,.0622) |
| sites | u | .45721 | .052 | (.9055,0) | (.9999,.1316) |
| four-cubes | u | .54776 | .075 | (.9265,0) | (.9999,.0963) |

In particular \(X\le\sqrt6\,m,\ \sum X^2(1+\rho z^2)\le A=24\pi^2/11\). In the sine rows use \(\rho\le m^2/4\). A positive weight as in LXXX §4 is thus available also for the potential \(cX/(1-bz)\) of the second pair, with relative form bound .9999.

Take the dual test g of finite support in \(X>0\), normalized by \(\sum |g|^2/X=1\). Positivity of the Green kernel allows us to take \(g\ge0\) for the entire argument. Now \(\|g\|_{4/3}^4\le A\) by Hölder and \(\sum g^4\le6m^2\) by the normalization. Thus XCII (2)–(3) give
\[
     \|\widehat g\|_4^2\le\sqrt{.77 A+2m^2},\qquad
   c\langle g,{\cal G}g\rangle\le
       c\langle Jg,(-\Delta)^{-1}Jg\rangle+
        \sum_x\left(.0264+\tfrac{7m}{15}z\right)g^2/X .
\]
Here J is constant extension on unit cells, and \(c(.023356/6)\sqrt{.77 A+2m^2}<.0264\) in every row. Charging the angular error directly to \(g^2/X\) lets us use a **linear** denominator and retains the complete reciprocal in (2).

It remains by continuum energy duality to check the potential \(c JX/P(Jz)\) against \(-\Delta\) with \(P(s)=g_0-g_1 s\), where \(0<g_1<g_0\le a-.0264\) and \(g_1\ge b+7m/15\). Indeed this bounds the first term on the right by \(\sum(g_0-g_1 z)g^2/X\), which suffices by the same lattice duality as in XLI. Truncation in X and density then give (2) without restrictions on its zero set.

## 3. Integer verification of the radial prices

Use the Riccati crossing test of XLI §§3–4 with \(k=c/P(1)\), \(j(z)=P(1)/P(z)\) and the indicated \(\rho\). In the third row one common comparison covers both chord cases at their second pair. The last column is a lower bound on \(\int_0^2 A(q)\,dq/k^2\), using the notation of XLI. All exceed \(12/11\).

| \(g_0\) | \(g_1\) | \(\rho\) | last coefficient | lower |
|---:|---:|---:|---:|---:|
|.8935|.2196|0|7|1.09389|
|.926|.2668|0|7.86|1.09775|
|.9735|.329|0|9.10|1.09742|
|.879|.2134|.052|6.94|1.09615|
|.8999|.25565|.075|7.78|1.09538|
|.9735|.345|.052|9.56|1.09661|
|.9735|.352|.075|9.78|1.09514|

The polynomial checks still use both charts and the analytic tail in XLI (5), starting the last piece at \(q=1.80\). The XLI comparison uses \(A-D'\) as its final coefficient times \(q(2-q)\). The other pieces and the two 48-interval controls of §1 are given in sevenform.py.

## 4. Replay

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `Reciprocal.md` run

    python3 -E -B -O -W error sevenseat.py

Append tail for just this note or scalar for the seven Riccati checks and two radial comparisons using the previous angular estimate. Repeated transformed cells are interned during the local checks. The signed residual bounds use all entries after the integer Gram squares are accumulated. The remaining stationary window of XCIV is unchanged.
