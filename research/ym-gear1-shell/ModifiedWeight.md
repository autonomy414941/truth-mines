# The square-root test VIII. The modified neighboring-amplitude weight fails a nine-cube estimate for every permitted exterior maximum

Paper proof with interval certificate. Use the definitions from ShellFlux.md and OneShell.md. H consists of the central cube and its eight facet neighbors. In particular no assumption is made about stationarity on cubes meeting it only in lower dimension. The outside of the supplied field is used **only through the possible amplitude maxima**. We do not assume that a globally stationary completion exists.

## 1. Two verified examples

Use VI §4 with parameter \(\theta=3/5\). The central link has scalar numerator w in place of 12 with denominator \(\sqrt{w^2+3}\). A second choice, just as explicit as the first, is
\[
       w=11,\qquad z=(-.12,.01,-.075),\qquad a=.12 .
\]
Here z labels the three colors of the dual witness in VI, distinct from the scalar moment \(z_H\). All arguments proving **exact** stationarity at the 192 links in VI apply unchanged. At this new witness the 552 incident plaquettes have action in \((8.20072,8.20073)\), the full 624 in \((8.37795,8.37796)\), and all real parts are positive with sine below .318358.

Define
\[
 m_C=\max\{u_C,\max_{D\sim C}u_D\},\qquad
 \eta_C=w(u_C,m_C),\qquad
 w(u,m)=1/[u+(m-u)(.1+.15u/m)] .
\]
Use this rule throughout the supplied cubes, including for their weights on the exterior boundary where further neighbors occur. Give **any** missing amplitudes values in \([0,\sqrt6\, .3195]\). Then the following enclosures hold for the combined numerator \(A_C=e_C+\eta_CY_C-\ell_C-s_C\) of VII. As there \(R_H=\sum_Hu_C^2,\ z_H=\sum_Hu_C^3/R_H\) and \(G\) is the proposed scalar budget.

| input on the two-layer complex | \(\sum_H A_C/R_H\), all outer maxima | \(G(z_H)\) |
|---|---|---|
| VI | (3.48887,3.57375) | (3.65863,3.65865) |
| present choice | (3.65196,3.70714) | (3.62240,3.62241) |

The repaired rule thus passes this particular test in the first case, **fails in the second**. This rules out a universal nine-cube proof of VII (3) for (17) using just the 192 equations, the action on the supplied complex, and arbitrary amplitude maxima under the cap. It does not rule out an estimate using action forced **beyond** that complex, a different sampling of the cubes, or the full global inequality of P §10. In particular neither row makes an assertion about the scalar moment of a whole-lattice continuation.

## 2. Robustness to unspecified weights

The denominator of \(w\) has m derivative \(.1+.15 u^2/m^2>0\). All inner weights are known. On the 56 edges leaving H, use VII (2) to compute the dependence on the outer weight f alone. For the inner weight h and facet values J,Q on the respective sides put
\[
       \phi(f)=fx-hy-\tfrac38(f-h)^2(J/h-Q/f),
        \qquad x=p_{CD},\quad y=p_{DC}.
\]
Here the \(p\)'s are computed before choosing weights. On the interval
\[
 w(u_D,\sqrt6\, .3195)\le f\le
 w\!\left(u_D,\max_{C'\sim D,C'\in H}u_{C'}\right)
\]
we have \(J>Q,\ f>h\), and therefore \(\phi''(f)=-\tfrac34(J/h-Q h^2/f^3)<0\). It suffices to check the derivative at the upper endpoint to show that every contribution is increasing. At the eight straight exits it exceeds .020, at the 48 exits in a second direction .0072, for both choices of inputs. Thus summing the two endpoint evaluations gives valid bounds without independence of any exterior data. The bounds are genuine interval estimates. The displays of floating-point minima of derivatives in the script are diagnostic only.

Run shellrobust.py with python-flint and assertions enabled.
