# The square-root test LXXII. A positive hemisphere for every face at the critical action and strict minimization on sparse sets of links

Use the normalization and the full-lattice hypotheses of LXXI. We obtain the following **unconditional classical conclusion** on \(\mathbb Z^4\).
\[
\begin{aligned}
\sum_p(1-\operatorname{Re}P_p)\le 12\pi^2/11,\qquad
       \sum_{p\ni e}\operatorname{Im}P_{p,e}=0\quad(\text{every link }e)
\\
\Longrightarrow\qquad
 \boxed{\quad \min_p\operatorname{Re}P_p>1/20,\qquad
          \max_e\sum_{p\ni e}(1-\operatorname{Re}P_p)<3 .\quad}                    \tag{1}
\end{aligned}
\]
Here \(P_{p,e}\) is traversed along e first, with any one orientation of e fixed in the sum. No small-curvature assumption is made. This is a restriction on candidate stationary dislocations. Flatness over the remaining range and the transfer gap for the quantum measure remain open.

## 1. Proof of (1)

Use the chain of LXXI, including the uncapped start. At its conclusion, for \(s_p=1-\operatorname{Re}P_p,\ D_e=\sum_{p\ni e}s_p\) we have \(s_{\max}<1.15,\ D_{\max}<3.20\). Apply the following three additional certificates in order. They use exactly the same 30-transport Grams and mixed cubic identities, with depth four in all cases. The last column is rounded down.

| integer data | maximum tested | interval | other upper bound used | diagonal depth | action in patch |
|---|---|---|---:|---:|---:|
|north100|face|[1,1.15]|3.20|3|10.86104020|
|north095|face|[.95,1]|3.20|3|10.79205383|
|north300|link|[3,3.20]|1|2|11.01974552|

Each exceeds \(12\pi^2/11\). In particular the last row only uses the face conclusion of the **first** row, so no narrowing of a cap is circular. This proves (1). For every nonidentity face,
\[
 |\operatorname{Im}P_p|^2>(21/20)s_p,\qquad
 |1-P_p|^2<38/20,\qquad
 \|\log P_p\|=\arccos(\operatorname{Re}P_p)<\arccos(1/20).
\]
The real-part hypothesis of the elliptic comparison in XLVI is thus automatic, with a uniformly positive in-plane coefficient. The sine cap .3195 used in some sharper estimates is **not** a consequence.

## 2. Finite changes of any size

For a set I of links define A by zero diagonal and \(A_{ef}=\#\{p\supset e,f\}\) for distinct links in I. A sufficient condition is that every row sum be at most three. More generally assume \(\sup\operatorname{spec}A\le3\) on \(\ell^2(I)\). Among configurations agreeing on the complement of I, U in (1) is a **strict global minimizer** for arbitrary changes V such that \(\sum_{I}|V_e-U_e|^2<\infty\). In fact
\[
 S(V)-S(U)\ \ge\
  \tfrac12(6-D_{\max}(U)-\sup\operatorname{spec} A)
    \sum_{e\in I}|V_e-U_e|^2.                                                  \tag{2}
\]
This includes changing the four edges of any one plaquette simultaneously. It implies uniqueness given these exterior data among solutions under the budget differing in that class.

For finite I, group the terms linear in the **ambient** link differences in the expansion of all plaquettes. Adjoint is real linear for unit quaternions. At e the sum of the six staples equals \((6-D_e)U_e\) by stationarity. Thus the contribution to the action change from the single-link terms is exactly \(\sum_e(6-D_e)|V_e-U_e|^2/2\). In each product of four links first telescope with the new factors on the left and the old on the right. Subtract the single-link terms and telescope just the new prefix in each summand. This leaves one term per pair of changed links on that face, with norm at most the product of the two difference lengths because every other factor is unit. For \(v_e=|V_e-U_e|\), the total adverse contribution is at most \(v^t A v/2\). This gives (2). For infinite I truncate. The plaquette chord differences of the truncated configurations converge in \(\ell^2\) by telescoping, Cauchy and the incidence count six, so the actions converge.

As a consequence the ordinary link Hessian on the same subspace has lower bound \(6-D_{\max}(U)-\sup\operatorname{spec}A>0\) with the unit-quaternion metric. Dense coupled variations are outside this conclusion.

## 3. Integer replay

Run `python3 -E -B -O -W error northern.py` in `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` at the revision with `Northern.md`. This replays all the dependencies. To repeat only the three extra checks, use the argument `tail`. The compressed integers need only Python's standard library. As in LXX the certificate evaluates the full residual at the adverse interval endpoints after subtracting the integer sums of squares. No float or solver status enters the proof.
