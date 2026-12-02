# Density of unit-distance-avoiding sets in three dimensions

See the [radial derivative certificate](RADIAL-DERIVATIVE.md) for the stronger bound $m_1(\mathbb R^3)\le0.148430$.

A rational certificate gives **$m_1(\mathbb R^3) \le 93/625 = 0.148800$**, where $m_1$ is the supremum of centered-cube upper densities of Lebesgue-measurable sets containing no pair at distance one. The proof uses a finite sum of sinc functions and 11 quadratic inequalities on occupancy patterns of three to five active points. The certificate improves Galán's $0.15158538$ by $0.00278538$. The target $1/7$ remains open.

## Certificate

Run the verifier with Python and [python-flint 0.9.0](https://pypi.org/project/python-flint/0.9.0/).

```sh
cd experiments/unit-distance-density
python3 -I verify.py certificate.json --bound 0.148800
```

The JSON stores the dual constant $B$, the coefficient $a$ for the unit-distance equality, and nonnegative multipliers $y_j$ for the geometric constraints. Each point in a constraint is given by three rational coordinates and divided by the square root of the common positive scale in its `data` field. The upper-triangular coefficients of a Boolean cut, including the diagonal, are ordered lexicographically by $(i,j)$. The verifier checks the coefficients on every zero-one occupancy pattern and constructs the squared distances with rational arithmetic. The check also supports rooted graph inequalities, where the last point is the root and the verifier computes the independence number of the graph on the other points. No rooted graph inequality occurs in this certificate.

Let $A$ be a periodic measurable unit-distance-avoiding set of density $\delta>0$. The periodic case suffices. Intersect any measurable unit-distance-avoiding set with a centered cube of side $L$ and repeat that piece with period $L+2$ along all three axes. Distinct copies have a gap of at least two. As $L$ tends to infinity along cubes approaching the original upper density, the loss factor $(L/(L+2))^3$ tends to one.

Let $g=1_A$ on the period torus with normalized volume. Average the autocorrelation of $g$ over all directions of a displacement of length $r$, then divide by $\delta$ to obtain $F(r)$. Plancherel gives

$$
F(r)=\int_{[0,\infty)} \Omega(rt)\,d\mu(t),\qquad
\Omega(x)=\begin{cases}\sin(x)/x & x\ne0,\\1 & x=0.\end{cases}
$$

Here the frequency shell of radius $t$ has mass $\sum_{\|\xi\|=t}|\widehat g(\xi)|^2/\delta$, with the Fourier frequencies in radians. Averaging $e^{i\xi\cdot h}$ over $\|h\|=r$ gives $\Omega(rt)$. The masses sum to $1$, the zero shell has mass $\delta$, and $F(1)=0$.

For a Boolean cut, translate the configuration uniformly over the period torus and rotate it uniformly. Write $X_i$ for the indicator of occupancy of its $i$-th point. If $\sum_{i\le j}c_{ij}X_iX_j\ge0$ pointwise, averaging and dividing by $\delta$ give $\sum_{i\le j}c_{ij}F(r_{ij})\ge0$. In particular the three-point cut follows from
$X_0-X_0X_1-X_0X_2+X_1X_2\ge0$.
For a rooted cut with independence bound $\alpha$, use $X_0(\alpha-\sum_i X_i)\ge0$, where the sum is over vertices and $X_0$ is occupancy at the root. Let $R_j(t)$ be the cut with each $F(r)$ replaced by $\Omega(rt)$.

The verifier checks that

$$
\Phi(t)=B+a\Omega(t)-\sum_j y_jR_j(t)\ge0\quad(t\ge0),\qquad
\Phi(0)\ge1.
$$

The verifier combines equal squared radii before evaluating. Since $\Omega(rt)=\int_0^1\cos(rtu)\,du$, a term $b\Omega(rt)$ has second derivative of magnitude at most $|b|r^2/3$. If $M$ is the sum of these bounds, the linear interpolant on an interval of width $h$ differs from $\Phi$ by at most $Mh^2/8$. Arb bounds both endpoints from below and the verifier bisects when necessary. Beyond the last interval, $|\Omega(rt)|\le1/(rt)$ for $r>0$ and the constant term gives a positive lower bound. These checks give

$$
\delta=\mu(\{0\})\le\int\Phi(t)\,d\mu(t)\le B.
$$

The certificate has 89 positive radii, with the tail check starting at $t=1024$.

An independent audit rederived the density argument and checked the same certificate with a separate verifier using second-order Taylor enclosures and a rational tail bound. Both the Arb and mpmath interval backends passed. The audit also rejected modified certificates that violated the Boolean, zero-frequency, or spectral inequalities.

## Numerical search

The finite frequency LP maximizes the mass at zero under frequency positivity, normalization, the zero at distance one, and currently known cuts. The three translated-tetrahedron cuts reproduce the 2010 baseline to within $2\times10^{-6}$. We reoptimized the seven finite inequalities from `rn3.dat` before adding violated triple inequalities. Subsequent rounds sample 192 lattice configurations of up to 40 vertices for candidate rooted cuts and optimize the positions in small Boolean templates. The lattice search found no violated rooted cut in these samples. The successful cuts came from the Boolean templates.

| Constraints or round | Finite-grid objective | Gain in mining round |
| :--- | ---: | ---: |
| Sinc alone | 0.1784618426 | |
| Centered tetrahedron | 0.1754229149 | |
| Three translated tetrahedra | 0.1656071776 | |
| Reoptimized published Boolean constraints | 0.1532592188 | |
| Add three-point constraints | 0.1530174570 | |
| First mining round | 0.1497410195 | 0.0032764375 |
| Second mining round | 0.1489151321 | 0.0008258874 |
| Third mining round | 0.1487291424 | 0.0001859897 |

We stopped mining after two consecutive gains below $0.001$ with the objective above $0.146$. A dual rounded directly from the last grid violated the spectral inequality past $t=200$. Reoptimizing its selected cuts on a wider, finer grid gave $0.1487986004$. Rounding the dual and raising the constant produced the verified $0.148800$.

To rerun the search, extract `anc/rn3.dat` from the [source of arXiv:1804.09099v4](https://arxiv.org/src/1804.09099v4). Its SHA-256 is `0d884b0a70bfa1d887673e4de30e22cf5d869a4466e1e1d32d0e22a0724d5783`. The end-to-end replay used Python 3.12.3, NumPy 1.26.4, and SciPy 1.11.4. Solver and floating-point differences can change the selected positions and multipliers. Check any regenerated witness with the verifier. The committed certificate provides a fixed input for the proof.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B search.py anc/rn3.dat --rounds 9 --output trial-witness.json
OPENBLAS_NUM_THREADS=1 python3 -B polish.py trial-witness.json reproduced.json --padding 0.000001
python3 -I verify.py reproduced.json --bound 0.148800
```

## Prior work

De Oliveira Filho and Vallentin's sinc and translated-tetrahedron program gave $0.165609$. DeCorte, de Oliveira Filho and Vallentin added inequalities of the Boolean quadric polytope and obtained $0.1532996$ in their Table 2. [2010 paper](https://arxiv.org/abs/0808.1822), [2022 paper](https://arxiv.org/abs/1804.09099).

Ambrus, Csiszárik, Matolcsi, Varga and Zsámboki used inclusion–exclusion constraints in dimension two. Galán applied that method in dimension three to a 27-point configuration, certifying $0.15158538$. We replayed his verifier and obtained the same bound at revision `cb660f322dce47a773f347d39818ffc46e6ca72c`. The [recorded broad search](prior-work.md) preceded this manual check. [Planar inclusion–exclusion paper](https://arxiv.org/abs/2207.14179), [Galán's three-dimensional certificate](https://github.com/decalion89/chromatic-number-of-the-plane/tree/cb660f322dce47a773f347d39818ffc46e6ca72c/data/forbidden_distances/m1r3).
