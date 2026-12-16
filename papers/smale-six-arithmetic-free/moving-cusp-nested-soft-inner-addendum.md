# Moving cusp: resolved soft inner pairs and the secondary fold obstruction

**Draft local result.** In the nested weak-outer triple geometry, assume \(R/\sqrt{\alpha}\) has a positive limit and the inner pair is soft, \(S/r^3\to0\). The effective soft stiffness of the inner pair after normalization is nonnegative. If it is positive, the coupled physical point is isolated, including degenerate outer solutions and vanishing pair fractions. If it is zero, the effective on-site force has nonzero second derivative: the remaining degeneracy is a fold, never a secondary cubic cusp. This does not yet isolate that coupled fold or a collapsing outer gap.

## The inner coefficient

Write \(t=\sqrt{\alpha}\), \(\lambda=M/t^5\), \(w=S/M\), and \(p(Y)=\gamma+Y-KY^3\) for the limiting reduced polynomial. Let \(P,Q\) be the limiting normalized soft coordinates of the pair group and the singleton, \(P\ne Q\). The scale addendum gives \(X=O(t),\,D=O(t^2),\,L=O(t^2)\), where \(D\) is primary displacement; all bounds here apply along the given sequence. The pair-difference effective matrix tends to \(\operatorname{diag}(0,h)\). Its mixed entry is \(O(t)\): the primary term is \(O(X+D+Z)\), and the singleton term is \(O(L)\). The initial stiff error bound \(Z=O(M^{1/3})\) is \(o(t)\). The stiff transverse equation thus gives Cartesian inner gap slope \(O(t)\). In the stiff rows, inner forces are now \(O(t\nu r)\), with \(\nu=S/r^3\), so
\[
 Z\le C[M+L(tR+Z)+t\nu r]=O(t M^{1/3}+t^4)=o(t^2).
\]
At the primary graph the soft Hessian entry is \(O(t^2)\) because the reduced derivative is \(O(t^2)\) and the mixed entry and graph slope are \(O(t)\). Perturbing off graph by \(Z=o(t^2)\) preserves this estimate, and the singleton correction is \(O(t^2)\). The horizontal row of the inner difference equation, using the slope bound, therefore gives \(\nu=O(t^2)\). Substitute back to improve \(Z=O(t^4)\).

Subtracting the two stiff graph rows now gives \(|z_2-z_1|=O(t^3r)\). Indeed the inner vertical difference is \(O(\nu tr)\), the outer vertical derivative along the pair segment contributes \(O(Ltr)\) since the outer vertical slope is \(O(t)\), and changes of the stiff coefficient multiply \(Z=O(t^4)\). The heavy correction is \(O(Mr)\). Consequently the primary off-graph soft difference is \(o(t^2r)\): its mixed coefficient is \(O(t)\) times the stiff difference, plus an \(O(r)\) coefficient difference multiplying \(Z\). Divide the soft inner difference by \(t^2\) times the soft gap. The reduced primary term tends to \(p'(P)\); the outer singleton contribution has the inverse-square derivative. Thus
\[
 \nu/t^2\longrightarrow B=p'(P)+2\lambda_0(1-w_0)/|P-Q|^3\ge0.
\]
The central outer equations are the ordered two-particle cubic system of the stiff-inner addendum: after averaging, the inner forces cancel exactly, and \(z_i=O(t^4)\) is negligible. Also \(S/t^5=(\nu/t^2)(r/t)^3\to0\), so \(\lambda_0>0\) implies \(w_0=0\).

## Positive coefficient: a coupled analytic chart

If \(B>0\), set \(a=(S/t^5)^{1/3}\). The short gap is comparable to \(ta\) with a nonzero scaled horizontal component. Use outer soft variables \(Y_P,Y_Q\) in scale \(t\), distribute the inner horizontal gap \(ta V\) about the pair soft centre using its internal mass fractions, and set the deviations from each individual primary stiff graph to \(t^3W_P\) and \(t^3W_Q\) at the two groups, with pair deviation difference \(t^3 a U\) distributed by the same internal weights. The observed scaled variables are bounded by the estimates above. Treat \(a,\lambda,w\) and the internal weights as analytic parameters with their physical relations imposed on each actual fibre. The pair vertical gap divided by \(ta\) is the graph divided difference plus \(t^2 U\), and all scaled norms have analytic nonzero square-root branches.

Use the pair-group and singleton stiff rows divided by \(t^3\) and the stiff inner difference divided by \(t^3a\). They extend analytically and have central block \(hI\) in \(W_P,W_Q,U\). The outer force prefactor in group rows is \(\lambda\); the inner mutual term in the stiff inner row has vertical numerator divided by \(ta\), vanishing at the central limit, and unit prefactor \(S/(t^5a^3)=1\). Smooth differences inside the pair divided by \(a\) are analytic divided differences. The heavy correction divided by \(t^3\) has factor \(t^2\lambda\), and its inner difference divided by \(t^3a\) carries an additional spatial factor \(t\). Eliminate this stiff block.

The soft inner difference divided by \(t^3a\) also extends analytically: subtract the exact constant and linear reduced Taylor terms before normalizing, and use the graph-coefficient divided difference for the off-graph term. Its limiting scalar row is \(B V-V/|V|^3\), with \(B\) depending analytically on the remaining outer variables near the chosen solution. Its derivative in \(V\) at a real central solution is \(3B>0\), so eliminate \(V\). At \(a=0\) the two soft group rows do not depend on \(V\): internal forces cancel, and the individual normalized locations in the pair coincide. Their central equations are the outer two-particle cubic rows, already proved to have finite collision-free complex fibres. The small-ball finite-fibre argument now applies to the remaining two equations, including when the outer Jacobian is singular. All scales are fixed by the masses.

## Zero coefficient: no secondary cusp

If \(\lambda_0=0\), then \(B=0\) only at a double root of the normalized cubic, and \(p''(P)\ne0\) since its linear coefficient is one. If \(\lambda_0>0\), then \(w_0=0\), so \(p(Q)=0\). Write \(d=P-Q\ne0\), \(C=p'(Q)\), and \(J=\lambda_0/|d|^3>0\). The outer force at \(P\) gives \(J=C-3KQd-Kd^2\). The effective field is the primary field minus the singleton contribution at fixed \(Q\). If its first and second derivatives both vanish at \(P\), then
\[
 0=C-6KQd-3Kd^2+2J,\qquad
 0=-6K(Q+d)-6J/d .
\]
Elimination gives \(Q=-5d/6\) and \(J=-Kd^2/6\), contradiction. This is valid for either sign of \(d\). So the remaining effective degeneracy is at most an ordinary fold. Isolation at the fold requires a joint argument when the outer singleton can also be degenerate; it is not a consequence of the displayed calculation. No Lean proof is claimed.
