# A radial derivative certificate in three dimensions

The rational certificate proves **$m_1(\mathbb R^3)\le 14843/100000=0.148430$**. Here $m_1$ is the supremum of centered-cube upper densities of Lebesgue-measurable sets with no pair at distance one. This improves Crocker's bound of $0.148452599442$ by $0.000022599442$. The bound remains above $1/7$.

## Replay

Use Python with [python-flint 0.9.0](https://pypi.org/project/python-flint/0.9.0/).

```sh
cd experiments/unit-distance-density
python3 -I verify.py derivative-certificate.json --bound 14843/100000
```

The certificate uses the [original format](README.md#certificate) with an optional rational `cosine` coefficient. The proof input is the committed JSON. Its 112 cuts are Boolean inequalities on three- and five-point rational configurations. The verifier checks 806 positive radii on 34,757 intervals and the tail from $t=32768$.

## The second Fourier equality

Let $A$ be a measurable unit-distance-avoiding set. In a centered cube of side $L$, take a compact subset $K$ of $A$ with volume arbitrarily close to that of the intersection. Repeat $K$ with period $L+2$ in the three coordinate directions, obtaining a periodic set with indicator $g$ and density $\delta$. Distinct copies have separation at least two. The distance set within $K$ is compact and omits one, so there is an open interval about one containing no distance of the periodic set. The density loss from periodization is the factor $(L/(L+2))^3$, which tends to one along cubes approaching the upper density of $A$.

For $\delta>0$, let $F(r)$ be the directional average of the autocorrelation of $g$, divided by $\delta$. With $\Omega(x)=\sin(x)/x$ and $\Omega(0)=1$, the radial Fourier representation is

$$
F(r)=\int_{[0,\infty)}\Omega(rt)\,d\mu(t),
\qquad
\mu=\delta^{-1}\sum_{\xi}|\widehat g(\xi)|^2\,\delta_{\|\xi\|}.
$$

The sum is over the angular Fourier frequencies of the period torus, and $\delta_s$ is the unit mass at $s$. Parseval gives total mass one, and the atom at zero has mass $\delta$. The missing interval about one implies $F(1)=F'(1)=0$. For $r>0$,

$$
r\,\frac{d}{dr}\Omega(rt)=\cos(rt)-\Omega(rt).
$$

This derivative, after division by $r$, is uniformly bounded in $t$ on any compact interval of positive $r$. Differentiation under the integral at $r=1$ therefore gives

$$
\int\Omega(t)\,d\mu(t)=\int\cos(t)\,d\mu(t)=0.
$$

This is the three-dimensional form of the derivative constraint in [Davies, Theorem 8.1](https://arxiv.org/html/2610.12301v1).

## Boolean inequalities and the certificate

For each cut $j$ the verifier checks that $\sum_{i\le k}c_{ik}X_i X_k\ge0$ for every Boolean occupancy pattern of the specified points $p_i$. Translating and rotating the configuration uniformly and taking $X_i$ as its occupancy in the periodic set gives $\sum_{i\le k}c_{ik} F(\|p_i-p_k\|)\ge0$. Thus $\int R_j\,d\mu\ge0$, where $R_j(t)=\sum_{i\le k}c_{ik}\Omega(\|p_i-p_k\|t)$.

The JSON gives the constant $B$, two equality multipliers $a,b$, and cut weights $y_j\ge0$. The verifier proves

$$
H(t)=B+a\Omega(t)+b\cos(t)-\sum_jy_j R_j(t)\ge0
\quad(t>0),
\qquad H(0)\ge1.
$$

Consequently $\delta\le\int H\,d\mu\le B$. In the last inequality the cosine and sinc integrals vanish and the cut integrals are nonnegative.

The verifier aggregates equal squared radii exactly, giving $H(t)=z+b\cos(t)+\sum_{r>0}d_r\Omega(rt)$. On each finite interval it encloses the endpoints with Arb and bounds the error of linear interpolation by $Mh^2/8$, where $h$ is the interval width and $M$ bounds $|H''|$. For each sinc term, the integral formula $\Omega(x)=\int_0^1\cos(xv)\,dv$ gives the global bound $r^2/3$ on its second derivative in $t$. On a cell starting at $u>0$, direct differentiation also gives the bound $r/u+2/u^2+2/(ru^3)$. This decreases with $u$, so a cell's bound also holds on its subintervals. The cosine contributes at most $|b|$. On the tail $t\ge T$, the check is

$$
z-|b|-\frac{1}{T}\sum_{r>0}\frac{|d_r|}{r}>0 .
$$

## Search and prior work

We started from the [earlier certificate](README.md) and [Carson Crocker's archive](https://doi.org/10.5281/zenodo.23887544). We used or adapted Crocker's point configurations under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We converted the scaled integer coordinates to rationals, expanded the integer hypermetric forms, and reoptimized the coordinates and the dual weights. A hypermetric form is $S(S-1)\ge0$ for $S=\sum_i b_iX_i$ with integer $b_i$. We also generated cuts by separating trial autocorrelations from Boolean moment polytopes and tuning the positions in the violated forms.

On the first set of added cuts, the sampled objective of about $0.1484165$ became $0.1484460$ after frequency refinement. We then optimized more integer hypermetric configurations and refined the frequency grid again at local spectral minima. The sampled objective reached about $0.148429236$. Rounding the dual and setting the constant to $0.148430$ gave the fixed certificate. Additional cuts with larger supports gave small gains in the sampled relaxation. The finite-grid objectives describe the search, while the proof covers every frequency.

Crocker's comparison value is exactly $74226299721/500000000000$ in `m1r3/cert_r3a.json` in his archive. We checked it with the same verifier after conversion to the rational cut format. The [search record](prior-work-derivative.md) covers the relevant repositories and indexes. [Wong's November certificate](https://zenodo.org/records/23972923) gives $0.149564$. [Davies's December preprint](https://arxiv.org/abs/2612.00608) concerns lower bounds on the density in high dimensions.
