# Density of unit-distance-avoiding sets in four dimensions

Let $m_1(\mathbb R^4)$ be the supremum of the centered-cube upper densities of Lebesgue-measurable sets that avoid distance one. We prove $m_1(\mathbb R^4)\le 44721/500000=0.089442$. This improves the upper bound in Carson Crocker's November 2, 2026 release by about $0.23\%$. Crocker used the Davies derivative condition and finite configuration inequalities to prove $m_1(\mathbb R^4)\le 8964961832167/10^{14}$ and $\chi(\mathbb R^4)\ge 12$. Our certificate uses the same framework with additional finite configurations. [Crocker's release](https://doi.org/10.5281/zenodo.23887544).

## The spectral measure

Take a compact subset $K$ of a cube of side $L$ in a measurable unit-distance-avoiding set. Inner regularity allows arbitrarily small loss of measure. Repeat $K$ with period $L+2$ in each coordinate to obtain a periodic set $A$ of positive density $\delta$. Different copies are separated by a gap of at least two. Along cubes that approach the upper density, the periodization loss factor $(L/(L+2))^4$ tends to one. Compactness of $K$ also gives a gap around the distance one within a copy. Thus these periodic sets suffice and avoid a whole interval of distances around one.

On the period torus with normalized volume, let $g=1_A$. Average the autocorrelation of $g$ at displacement length $r$ over directions and divide by $\delta$, writing the result as $F(r)$. Its Fourier expansion gives

$$
F(r)=\int_0^\infty \Omega(rt)\,d\mu(t), \qquad \Omega(x)=\frac{2J_1(x)}{x},\qquad \Omega(0)=1,
$$

where $J_j$ is the Bessel function of the first kind of order $j$. The measure has an atom of mass $|\widehat g(\xi)|^2/\delta$ at $t=\|\xi\|$ for each angular frequency $\xi$. Plancherel and $g^2=g$ give $\mu([0,\infty))=1$, and $\mu(\{0\})=\delta$. Averaging a Fourier exponential over unit directions in four dimensions gives $\Omega$. The unit-distance exclusion gives $F(1)=0$.

For $r>0$, the Bessel recurrence gives $\frac{d}{dr}\Omega(rt)=-2J_2(rt)/r$, including $t=0$. Since $|J_2(x)|\le1$ for real $x$, the derivative is bounded by 4 for $r\ge1/2$. The measure $\mu$ has finite mass, so dominated convergence permits differentiation under the integral near $r=1$. The excluded annulus gives $F'(1)=0$. Thus both $\int\Omega(t)\,d\mu(t)=0$ and $\int 2J_2(t)\,d\mu(t)=0$ hold for the same indicator measure. [Davies, Section 8](https://arxiv.org/abs/2610.12301v1).

## Finite configurations

Rotate a finite point configuration uniformly, translate it uniformly in the torus, and write $X_i$ for the indicator that its $i$-th point is in $A$. For a Boolean inequality $\sum_{i\le j}c_{ij}X_iX_j\ge0$, averaging and dividing by $\delta$ give $\sum_{i\le j}c_{ij}F(r_{ij})\ge0$, where $r_{ij}$ is the distance between the points and $r_{ii}=0$. In the certificate, the coordinates are exact rationals and the coefficients are in lexicographic $(i,j)$ order. The 21 Boolean cuts use configurations of three, five, or seven points. The verifier checks each inequality on every Boolean pattern. The cut search uses hypermetric inequalities $S(S-1)\ge0$ for integer $S=\sum_i b_iX_i$ and more general quadratic forms found by linear programming on the Boolean patterns.

The remaining inequality uses the 120 vertices of a regular 600-cell scaled to radius $1/\sqrt3$. The graph joining pairs at distance one has independence number 26 (Bachoc, Passuello and Thiéry, Section 4.2, squared distance 3 before scaling). If $X_0$ is occupancy at its center, then $X_0(26-\sum_i X_i)\ge0$, since the occupants of the vertices form an independent set. Averaging gives $26-120F(1/\sqrt3)\ge0$. [600-cell independence number](https://arxiv.org/pdf/1401.6140#page=14).

## Rational dual and verification

Replace each $F(r)$ in a cut by $\Omega(rt)$ to obtain a function $R_j(t)$ with $\int R_j\,d\mu\ge0$. The certificate gives exact rational $B,a,d$ and nonnegative $y_j$ with

$$
H(t)=B+a\Omega(t)+2dJ_2(t)-\sum_j y_jR_j(t)\ge0\quad(t\ge0), \qquad H(0)\ge1.
$$

Consequently $\delta=\mu(\{0\})\le\int H\,d\mu\le B$.

The verifier combines equal squared radii and checks $H(0)$ with rational arithmetic. On an interval of width $h$, the deviation from linear interpolation is bounded by $Mh^2/8$ when $|H''|\le M$. For $\Omega$, averaging cosines over the unit sphere gives $|\Omega''|\le 1/4$. The Bessel recurrences give $\Omega''(x)=-2J_1(x)/x+6J_2(x)/x^2$. The integral $J_j(x)=\pi^{-1}\int_0^\pi \cos(x\sin\theta-j\theta)\,d\theta$ for integer $j$ gives $|J_j|\le1$ and $|J_j''|\le1$. For $J_2''$, the Bessel equation and $2J_2'=J_1-J_3$ also give a decaying bound at large arguments.

For $j=1,2,3$ set $u(x)=\sqrt{x}J_j(x)$ and $q(x)=1-(j^2-1/4)/x^2$. The Bessel equation gives $u''+qu=0$. On $[4,\infty)$, $q$ is positive and increasing, and the derivative of $u^2+(u')^2/q$ is $-(u')^2q'/q^2$. The verifier encloses the energy at 4 and checks that it is less than one, giving $|J_j(x)|\le x^{-1/2}$ for $x\ge4$. It uses this bound for the tail and for the derivative estimates on the finite intervals. The intervals start at zero and use exact dyadic endpoints. Arb encloses both endpoint values and every error bound.

Use Python with [python-flint 0.9.0](https://pypi.org/project/python-flint/0.9.0/).

```sh
cd experiments/four-d-unit-distance-density
python3 -B verify.py certificate.json --bound 0.089442
```

The certificate has SHA-256 `0a1c15a89e5ecdac728d7b3422a08a6e2e444c65c1fb789b219ee16f30a2ded0`. The verifier combines the terms into 129 positive radii, checks 4,359 intervals, and proves the tail from frequency 4,096.

The verifier uses the published independence number for the 600-cell. The independent audit also constructed a 26-vertex independent set and ruled out 27 by checking a DRAT proof for its own graph and SAT encoding. Its separate spectral verifier uses Taylor bounds, Bessel series, and Hankel remainders. It passed with both Arb and mpmath.iv, with the mpmath.iv run covering $[0,2624]$ in four intervals and the analytic bound covering the tail from 2,624. The smallest certified lower bound in those four intervals was $1.45\cdot 10^{-8}$. Both verifiers rejected all 19 negative controls. [Bachoc, Passuello and Thiéry, Section 4.2](https://arxiv.org/pdf/1401.6140#page=14), [NIST DLMF, Section 10.17(iii)](https://dlmf.nist.gov/10.17#iii).

## Prior work and numerical search

The published bound of DeCorte, de Oliveira Filho and Vallentin is $0.0985701$. With their 600-cell and two Boolean cuts the finite-grid LP gives $0.0985441843$. With Davies's derivative condition the same cuts give $0.0943562362$. These are finite-grid objectives. We also reproduced Crocker's exact bound with the verifier here, using the same cut coefficients, coordinates, and dual weights. [DeCorte, de Oliveira Filho and Vallentin, Table 2 and `anc/rn4.dat`](https://arxiv.org/abs/1804.09099v4), [broad prior-art search](prior-work.md), [Crocker certificate](https://doi.org/10.5281/zenodo.23887544).

The search started with the configurations in Carson Crocker's `r4/cert4_ssJ1.json` (SHA-256 `f5414890b307af6b8ea98dd5c69da4d4ea1bc7e60a2c951322af71bef4e937a5`). Two of Crocker's Boolean cuts are retained in the final certificate, with coefficients and coordinates re-encoded in our JSON format. The adapted data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The approximate finite-grid objective fell from $0.089640$ with these configurations to $0.089498$ after the hypermetric search, and to $0.089421$ after adding more general Boolean cuts. Searching rooted candidates based on the 24-cell, 600-cell, and hypercube did not improve the objective in our trials. [Crocker's release and license](https://doi.org/10.5281/zenodo.23887544).

Run `python3 -B search.py --baseline` to reproduce the baseline objectives. With NumPy and SciPy, `mine.py` and `mine_boolean.py` extend a cut list, and `polish.py` refines the frequency grid and rounds a dual candidate. The dual search includes a constraint derived from the large-argument Bessel bounds. Numerical search can vary with the solver and its tolerances. Use the fixed rational certificate above to reproduce the proved bound.
