# A spectral obstruction to separate localization of the X and Z layers

## Finite counterexample

For odd \(n\) let \(Z=Z^{\otimes n}_{\rm Pauli}\), \(X=X^{\otimes n}_{\rm Pauli}\). Take the four pure instances
\[
 G_b^{\rm in}=(I-(-1)^b Z)/2,\qquad F_c^{\rm in}=(I-(-1)^c X)/2,\qquad b,c\in\{0,1\}.
\]
Each has ground energy zero. Each of the four half-and-half instances has ground energy \((1-1/\sqrt2)/2\), since the signed sum of the anticommuting Paulis squares to \(2I\) and has trace zero. Each instance can contain any even number of checks by repeating the relevant tests. A single pair of vectors \(u=|0^n\rangle\), \(v=|1^n\rangle\) supplies all four YES witnesses, in the order \(u,v,(u+v)/\sqrt2,(u-v)/\sqrt2\). The same example works on two supports of odd intersection by flipping the second support in the definition of \(v\).

Consider the following family of reductions, on any finite output space.

1. The four pure outputs are Hermitian \(G_0,G_1,F_0,F_1\). One quantum channel applied to the displayed YES witnesses gives output states of **average** energy at most \(a\) on their respective instances. The channel can depend on the size and supports. It can introduce work registers and discard registers.
2. The four mixed outputs \(L_{bc}\) obey \(\|L_{bc}-(G_b+F_c)/2\|\le\varepsilon\). In particular, a common consistency penalty with the same weight in all instances is allowed.
3. Write \((G_b+F_c)/2=A_b+B_c\). Assume \(\|[A_b,B_c]\|\le\delta\) for each pair. One can take \(A_b=G_b/2,\ B_c=F_c/2\), or move a common Hermitian summand between them. There is no commutation requirement within a layer.

**Conclusion.** On at least one of the four NO inputs,
\[
 \boxed{\displaystyle \lambda_{\min}(L_{bc})\ \le\
      a+\varepsilon+2\sqrt{\delta/\sqrt2}.}                         \tag{1}
\]
All energies refer to the entire output space. In particular, fixed threshold separation is impossible if \(\varepsilon,\delta\) tend to zero, even for a positive completeness threshold. No uniform procedure for constructing the channel is needed.

For example, suppose each \(G_b\) is a convex combination of local effects with total weight at most \(\eta\) at each site, and each \(F_c\) a convex combination of effects on at most \(k\) sites. Disjoint terms commute. For effects \(g,f\), centering both at \(I/2\) gives \(\|[g,f]\|\le1/2\). For fixed \(f\), the sum of weights of the intersecting \(g\)'s is at most \(k\eta\). Hence \(\delta\le k\eta/8\) with the half weights, and
\[
 \min_{bc}\lambda_{\min}(L_{bc})\le a+\varepsilon+\sqrt{k\eta/(2\sqrt2)}.
\]
In particular, for \(M\) equally weighted checks of degree at most \(D\) in the first layer use \(\eta=D/M\). The checks may overlap. The other layer can even have unbounded degree. A concentrated common penalty can instead be put wholly into \(B_c=F_c/2+(G_0+G_1)/4\) when the commutator bound holds for the signed difference \(A_b=(G_b-G_{1-b})/4\).

## Proof of the operator inequality

Let \(P_b,Q_c\) be two projective resolutions on a finite reference space, with \(r,s\) outcomes. No relation between the resolutions is imposed. Write
\[
 \mathcal A=\sum_b P_b\otimes A_b,\quad \mathcal B=\sum_c Q_c\otimes B_c,\quad
 h=\sqrt{\min(r,s)}.
\]
If \(A_b+B_c\succeq\beta I\) for every pair, then
\[
             \mathcal A+\mathcal B\succeq(\beta-2\sqrt{h\delta/2})I.       \tag{2}
\]

First, the map \(M\mapsto\sum_{bc} P_b Q_c\otimes M_{bc}\) has norm at most \(h\) for the maximum block norm. Indeed, decompose the output according to \(b\), apply Cauchy–Schwarz to the sum over \(c\) in each component, and use
\(\sum_{bc}\|(P_b Q_c\otimes I)\xi\|^2=\|\xi\|^2\).
This gives \(\sqrt{s}\), and taking the adjoint gives \(\sqrt r\).

Now form the entire matrix function
\[
 T(z)=\sum_{bc}P_bQ_c\otimes e^{iz(A_b+B_c-\beta I)}.
\]
It has norm at most \(h\) on the closed upper half-plane by positivity of each exponent's Hermitian coefficient. Also \(T(0)=I\) and \(T'(0)=i(\mathcal A+\mathcal B-\beta I)\).

For real \(t\), the difference of \(e^{it(A+B)}\) and \(e^{itA}e^{itB}\) has norm at most \(t^2\|[A,B]\|/2\). Indeed, differentiate \(e^{i(t-y)(A+B)}e^{iyA}e^{iyB}\) from \(0\) to \(t\). The derivative has norm \(\|[e^{iyA},B]\|\le |y|\,\|[A,B]\|\), by integrating the derivative of \(e^{iyA}Be^{-iyA}\). Applying the block estimate to the differences compares \(T(t)\) to the unitary \(e^{-it\beta}e^{it\mathcal A}e^{it\mathcal B}\). Thus
\[
                   \|T(t)\|\le1+h\delta t^2/2.
\]

Choose \(\alpha>0\) with \(\alpha^2\ge h\delta/2\). Divide \(T(z)\) by \((1-i\alpha z)^2\). On the real axis the quotient has norm at most one. On the upper semicircle of radius \(R\) it has norm at most \(h/(1+\alpha^2R^2)\). The denominator has no zero there or inside. The maximum modulus principle on arbitrarily large upper half-disks, applied between unit vectors, gives \(\|T(iy)\|\le(1+\alpha y)^2\) for \(y\ge0\). For each unit \(\xi\), the real part of \(\langle\xi,T(iy)\xi\rangle\) attains equality at zero. Its right derivative there is at most \(2\alpha\). This proves (2) on taking \(\alpha\) down to \(\sqrt{h\delta/2}\), including zero.

To obtain (1), set \(\beta=\min_{bc}\lambda_{\min}(L_{bc})-\varepsilon\). Use the two reference qubit measurements in the real Z and X bases. Apply the encoding channel to the second half of \((|0\rangle u+|1\rangle v)/\sqrt2\). Measuring the reference prepares the stated YES ensembles with probabilities \(1/2\). Writing \(A_b=G_b/2+S\), \(B_c=F_c/2-S\), the two \(S\) contributions cancel. The expectation of \(\mathcal A+\mathcal B\) is exactly the mean YES energy. Substitute \(h=\sqrt2\) into (2).

## Scope and checks

* The square root in (2) cannot be improved to a smaller order uniformly. On one physical qubit take \(A_b=t(I-(-1)^b Z)\), \(B_c=t(I-(-1)^c X)\). Then \(\delta=2t^2\), \(\beta=(2-\sqrt2)t\), while the coherent sum has energy zero on the Bell state. For \(0<t\le1/4\) the pure outputs \(2A_b,2B_c\) are effects. This example concerns the commutator exponent, without a claim about optimal degree dependence.
* A compiler that combines the two layers when choosing checks, changes the encoding with the instance, or retains a large cross commutator can evade the hypotheses. Restriction to a narrower source promise can exclude these eight instances. The theorem rules out the stated uniform replacement strategy. It does not settle quantum PCP or the general high-locality reduction problem.
* For comparison, the disjoint-readout no-cloning estimate in the connected-component GHZ note limits two simultaneous contrasts. The comparison here directly bounds full-space soundness at nonzero completeness error, allows overlaps and uses a common linear encoding. It needs the explicit relation between pure and mixed outputs.
* Verification by argument above. `Claim.cross_layer` states (2) for the two real qubit bases on arbitrary component vectors. The Lean theorem `cross_layer_verified` proves this claim via `coherent_verified` for a more general block contraction. The accompanying computation checks the parity algebra, the half weights and an exact family with overlapping tests. The computation is independent of the analytic proof.
