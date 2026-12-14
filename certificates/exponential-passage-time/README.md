# Rigorous bounds on the axial time constant of planar exponential FPP

## Theorem

Let $\mu$ be the limiting axial passage time per horizontal step from $(0,0)$ to $(n,0)$ in $\mathbb{Z}^2$ with i.i.d. $\mathrm{Exp}(1)$ undirected nearest-neighbour edge weights. Then

$$
\frac{4}{11}\log\!\left(\frac{63}{25}\right) < \mu \le \frac{452086}{1000000}.
$$

In decimal form, $0.336094146 < \mu \le 0.452086$ (interval width $< 0.116$, tightening Alm and Parviainen's $[0.300282, 0.503425]$).

## Proof reduction

See [proof.md](proof.md) for the complete mathematical derivation connecting the finite integer recurrences to the infinite-lattice time constant $\mu$:

1. **Upper bound (`markov_cert.hpp`, `markov_cert.cpp`).** A moving 3-column window of odd height $W = 13$ with front/middle/rear run caps $(A, B, C) = (3, 3, 2)$ dominates the infection front via a slowed coupling. Ten upward-rounded integer policy-evaluation sweeps across all 4,629,252,852 transient triples and 2,249,394 epoch states (using layer-by-layer tables under 4 GiB RAM) certify maximum scaled residual $452086$ at scale $10^6$, yielding $\mu \le 452086/10^6$.
2. **Lower bound (`colony_verifier.cpp`, `verify.py`).** An accelerated trailing-fill coupling in the box $[-1, 13] \times [-3, 3]$ ($L=1, R=13, H=7$) with trailing depth $D = 4$, discount $\theta = 11/4$, and tilt $s = 63/25$ evaluates a discounted colony reproduction functional $V$ across all 3,198,156,672 states in exact upward-rounded integer arithmetic (under 4 GiB RAM). At scale $10^7$, the seed value satisfies $V(\text{seed}) \le 9891396/10000000 < 1$, implying $\mu > \frac{1}{\theta}\log s = \frac{4}{11}\log(63/25)$. An exact rational $\operatorname{atanh}$ series check in `verify.py` verifies $\frac{4}{11}\log(63/25) > 0.336094146$.

## Verification

Requires a C++20 compiler with OpenMP and 128-bit integers, plus Python 3 standard library. The lower bound (`fpp-lower-bound-log-63-25`) runs in `tier = "standard"` (~75 s, ~2.1 GiB RAM); the upper bound (`fpp-upper-bound-452086`) runs in `tier = "heavy"` (~7.5 min, ~3.5 GiB RAM):

```sh
python3 -E -B -O tools/verify_certificates.py certificates/exponential-passage-time --tier standard
python3 -E -B -O tools/verify_certificates.py certificates/exponential-passage-time --tier all
```

## Files

- `markov_cert.hpp`, `markov_cert.cpp` — layer-by-layer integer moving-window upper-bound verifier ($< 4$ GiB RAM).
- `colony_verifier.cpp` — column-normalized integer discounted-colony lower-bound verifier ($< 4$ GiB RAM).
- `verify.py` — driver enforcing upper-bound thresholds and exact rational log-series lower bounds.
- `proof.md` — full mathematical proof from the finite integer recurrences to $\mu$.
- `manifest.toml` — certificate manifest (`schema_version = 1`).
