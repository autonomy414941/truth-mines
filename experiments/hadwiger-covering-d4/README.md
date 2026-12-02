# A projected boundary net for Hadwiger covering in dimension five

**Theorem.** Every five-dimensional convex body can be covered by at most **496** translates of a common smaller positive homothet of itself. One uniform choice of scale is \(1-1/80{,}000{,}000\).

Here \(H_n\) is the least integer that works for every compact convex body with nonempty interior in \(\mathbb R^n\). The superscript \(s\) restricts this definition to centrally symmetric bodies. The proof combines a Euclidean lattice net on the boundary with a finite overlap argument. Projecting the lattice centers back into the body makes the overlap estimate apply even to centers whose balls touch the body from outside.

## The boundary net

Use affine invariance to put \(K\) in John's position. Write \(B\) for the Euclidean unit ball. Then \(B\subset K\). In dimension five, Ball's volume-ratio inequality bounds the volume by that of the regular simplex of inradius one,

\[
 |K|\le V=\frac{5^{5/2}6^3}{5!}.
\]

The volume bound is due to Ball. Arman, Bondarenko and Prymak give the simplex formula in this normalization. [Ball](https://doi.org/10.1112/jlms/s2-44.2.351) · [Arman–Bondarenko–Prymak](https://doi.org/10.4153/S0008439525000384)

We use a lattice of covering radius at most one and fundamental volume
\[
 D=\frac{1}{\sqrt6\,R^5},\qquad R^2=\frac{35}{72}.
\]
For completeness, let \(P\) project orthogonally onto the coordinate-sum-zero hyperplane of \(\mathbb R^6\). The vectors \(Pe_1,\ldots,Pe_5\) form a basis of \(P\mathbb Z^6\). Their Gram matrix \(I-J/6\), with \(J\) the all-ones matrix, has determinant \(1/6\), so the fundamental volume is \(1/\sqrt6\). To see the covering-radius bound before rescaling, lift any point in the hyperplane to \(\mathbb R^6\), subtract coordinatewise integer parts and sort the six fractional parts in decreasing order. The result lies in the simplex spanned by the successive initial-segment indicators, including zero and the all-ones vector. This follows by using consecutive differences of the sorted coordinates as barycentric weights. Projection identifies the first and last vertices. Up to a translation and permutation, the six projected vertices are \(v_i=P(e_1+\cdots+e_i)\) for \(0\le i\le5\). The vector \(c=(5,3,1,-1,-3,-5)/12\) has \(|c|^2=35/72\) and \(2\langle c,v_i\rangle=|v_i|^2=i(6-i)/6\). For \(x=\sum_i t_i v_i\) in their convex hull,
\[
 \sum_i t_i|x-v_i|^2=R^2-|x-c|^2\le R^2 .
\]
At least one lattice vertex is within \(R\). Dilate the lattice by \(1/R\) to get the stated fundamental volume and covering radius.

For \(0<\delta<1\), scale this lattice by \(\delta\) and shift it uniformly in one fundamental cell. Retain a center \(b\) if its closed ball \(b+\delta B\) meets \(\partial K\). Every retained center lies in
\[
 (1+\delta)K\ \setminus\ \operatorname{int}((1-\delta)K).
\]
Indeed, \(b\in K+\delta B\subset(1+\delta)K\). If \(b\in\operatorname{int}((1-\delta)K)\), then \(b+\delta B\subset\operatorname{int}K\). Integrating the indicator of the shell over a fundamental cell and summing over lattice translates gives its volume divided by the fundamental volume. Boundaries of convex bodies have volume zero. Consequently some shift has at most
\[
 N=\left\lfloor\frac V D
 \frac{(1+\delta)^5-(1-\delta)^5}{\delta^5}\right\rfloor
\]
retained centers.

Project each retained center onto its Euclidean nearest point in \(K\) and call the resulting finite set \(A\). For \(a=\pi_K(b)\) and \(x\in K\), the nearest-point inequality \(\langle b-a,x-a\rangle\le0\) gives \(|x-a|\le |x-b|\). The lattice balls cover space, hence
\[
 A\subset K,\qquad |A|\le N,\qquad \partial K\subset A+\delta B .
\]

## Covering the representatives

For a nonempty set \(S\subset A\) of \(z\) remaining points, set \(T=rK\) with \(0<r<1-\delta\), and \(f=\sum_{x\in S}{\bf1}_{x+T}\). Its support is contained in \((1+r)K\). Cauchy–Schwarz implies
\[
 \sum_{x,y\in S}|(x+T)\cap(y+T)|
 =\int f^2\ \ge\ \frac{z^2 |T|^2}{(1+r)^5|K|}.
\]
Choose \(x\) uniformly from \(S\) and \(t\) uniformly from \(T\). The translate \(x-t+T\) contains \(y\) exactly when \(t\in T\) and \(t+y-x\in T\). Its probability for fixed \(x,y\) equals \(|(x+T)\cap(y+T)|/|T|\), since the covariogram of any measurable set is even. Therefore some translate of \(T\) covers at least
\[
 \left\lceil z\left(\frac r{1+r}\right)^5\right\rceil
\]
points. Gorodzha proves a covering-measure version for arbitrary compact sets. The finite sum here suffices at each greedy step. [Gorodzha, Proposition 1](https://arxiv.org/abs/2609.23913)

Start at \(z_0=N\) and iterate
\[
 z_{j+1}=z_j-\left\lceil z_j(r/(1+r))^5\right\rceil .
\]
The map on the right is nondecreasing on nonnegative integers, so \(z_j\) bounds the actual number left at step \(j\), even if \(|A|<N\). With
\[
 \delta=\frac{77}{625},\qquad r=\frac{8767999}{10^7},
 \qquad (V/D)^2=\frac{6565234375}{3981312},
\]
the exact computation gives \(N=1\,816\,252\) and the following upper bounds.

| Step \(j\) | 0 | 100 | 200 | 300 | 400 | 495 | 496 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| \(z_j\) | 1,816,252 | 191,305 | 20,130 | 2,100 | 201 | 1 | 0 |

Enlarge the selected translates by replacing \(rK\) with \((r+\delta)K\). They cover \(\partial K\) because \(B\subset K\). Here \(r+\delta=1-10^{-7}<1\). If \(x\in\partial K\cap(w+(r+\delta)K)\), then \(x-w\in\operatorname{int} K\), and \(w\ne0\). Thus direction \(-w\) illuminates \(x\). To cover the interior as well, move each translation vector to \(s w\) with \(s=1/8\). The following argument gives a common scale for the whole body.

Write \(p_K\) for the gauge of \(K\), and put \(\eta=1-r-\delta=10^{-7}\). John's containment \(K\subset 5B\) gives \(-K\subset 5K\). Every selected vector has the form \(w=a-t\) with \(a\in K\) and \(t\in rK\), hence \(p_K(-w)\le 5+r\). For \(x\in K\) write \(q=p_K(x)\). If \(q\ge s\), then \(y=x/q\) lies on the boundary. Choose \(w\) with \(p_K(y-w)\le1-\eta\). Since \(x-sw=(q-s)y+s(y-w)\), subadditivity gives
\[
p_K(x-sw)\le q-s+s(1-\eta)\le1-s\eta.
\]
If \(q<s\), use any selected vector. Then \(p_K(x-sw)\le q+s(5+r)<7/8<1-s\eta\). Thus the same list of at most 496 vectors \(sw\) covers the whole body at scale \(1-s\eta\), as claimed.

## Previous bounds

- In dimension five the 2025 journal paper gives \(H_5\le933\) and \(H_5^s\le305\). Gorodzha's Proposition 3, equation (8), gives \(1+\lceil 5[(2-2u)/(1-2u)]^5\log(4/u+2)\rceil\). Taking \(u=1/27\) yields the ratio \(52/25\) and the logarithm \(\log 110<4.7005\), giving \(H_5\le917\). [Arman–Bondarenko–Prymak](https://doi.org/10.4153/S0008439525000384) · [Gorodzha](https://arxiv.org/abs/2609.23913)
- For a centrally symmetric five-dimensional body there is also the elementary blocking bound \(3^5-1=242\). Take a maximal \(1\)-separated set on the unit sphere of its norm. Translates of the open half-unit ball about the chosen points are disjoint in the annulus between radii \(1/2\) and \(3/2\), and the open unit balls about those points cover the sphere. For the relation between blocking and covering, see [Wu, Section 1](https://doi.org/10.7153/mia-17-93).
- Prymak and Shepelska prove \(H_4\le96\) for arbitrary bodies. In a December 2, 2026 preprint, Prymak reports \(H_4^s\le32\). Aiger, Har-Peled and Žužić's shadow-boundary proof concerns dimension three. [Prymak–Shepelska](https://arxiv.org/abs/1811.08962) · [Prymak](https://hexagonmath.org/pdf/2612.00234v1) · [Aiger–Har-Peled–Žužić](https://arxiv.org/abs/2611.32334)

The search through December 2, 2026 also located Pieck’s earlier Zenodo bound of 60 for centrally symmetric bodies in dimension four and Gorodzha’s Lean repository for the fractional and asymptotic bounds. [Pieck](https://doi.org/10.5281/zenodo.24620286) · [Gorodzha’s formalization](https://github.com/egor1729/hadwiger-lean) · [Search record](prior-work.md)

## Reproduction and audit

Run the following commands from this directory.

```sh
python3 verify.py
python3 audit_independent.py
```

The first command uses the Python standard library. It certifies the shell count by integer square root and computes every step of the recurrence with exact rational arithmetic. The second requires NumPy. Its author, Claude Opus 5.5, received the mathematical specification and the two comparison papers without the first program or manuscript. It independently computes the certificate and uses sampled lattices and polygons as supplementary geometric tests. The general geometric conclusions follow from the proof above.

A separate Claude Opus 5.5 review accepted the written proof. The independent run passed 41 checks, including ten negative controls. These covered changes including a reflection sign error on an asymmetric triangle, omission of projection for an exterior center, loss of strict shrinkage, and stopping the recurrence after 495 steps. The exterior-center control also checks that the center is close enough to a vertex for its ball to meet the boundary.

The radial rescaling and its explicit full-body scale also received an independent ACCEPT. A square illustrates why the translation vectors change. Let \(K=[-1,1]^2\) and take the eight nonzero centers in \(\{-1,0,1\}^2\). At any scale \(1/2\le\lambda<1\), the translates cover every edge since the nearest center on that edge is at distance at most \(1/2\) in the maximum norm. All eight centers have norm one, so every translate misses the origin.
