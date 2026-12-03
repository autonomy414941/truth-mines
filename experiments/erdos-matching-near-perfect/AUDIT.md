# Verification and prior work

## Scope of the result

The theorem identifies the exact extremal size for every uniformity $k\ge5$ in a finite, explicit interval above $k(s+1)$. It leaves the rest of the finite-parameter Erdős matching conjecture open. Throughout these comparisons $s$ is the maximum allowed matching size.

| Source | Range relevant to this calculation |
|---|---|
| [Frankl, Sections 2–3](https://www.renyi.hu/~pfrankl/2016-4.pdf) | The distinguished residual set, the matching blocks, and the board-weight identity. |
| [Kolupaev and Kupavskii, Theorem 1.2](https://arxiv.org/abs/2206.01526v2) | $s>101k^3$ and $0\le n-k(s+1)<(s+1)/(100k)$. At $k=5$ the first permitted $s$ is 12,626. |
| [Hou, Hu and Liu, version 2](https://arxiv.org/abs/2605.26060v2) | All admissible $n$ for $k=4$ and $s\ge6004$. |
| [Babanskyy, Theorem 1.1](https://hexagonmath.org/2610.00607v1) | A later preprint claims every $s\ge1$ and every admissible $n$ for $k=4$. Its [public certificates](https://github.com/aconsciousfractal/Four-Uniform-Erdos-Matching-Conjecture/tree/e0904541b91b0246d843f5845f638733247fbdba) accompany the preprint. The present theorem is independent of that claim. |
| [Cao, Liu and Zhang, version 2](https://arxiv.org/abs/2608.19118v2) | The cover construction for fixed $k$ and sufficiently large $s$, including $n\ge(k+0.6)s$ for $k\ge5$. |
| [Chi, Sun and Wang, Theorem 1.4](https://arxiv.org/html/2610.16203v1) | Both constructions, including the transition, for all $s\ge s_{\mathrm{EMC}}(k)$ at each fixed $k$. The theorem gives an existence statement for the threshold. |

The literature search on December 3, 2026 covered arXiv, DataCite, Zenodo, Hexagon, GitHub and Palomar. The follow-up [registry report](prior-work.md) records the queries about the near-perfect interval. The search located no earlier explicit uniform quadratic starting threshold together with this window. Applications include finite parameters such as $(k,s,n)=(5,138,718)$, for which a statement requiring sufficiently large $s$ provides no numerical test.

## Mathematical audit

An independent Gemini reviewer received the full mathematical manuscript and returned **ACCEPT**. It checked the lifting of disjoint traces, the guaranteed edge through the minimum of each block, the partition and row marginals for both cases, the comparison between a uniform reserved point and the actual minimum, and the weighted summation. It independently recovered all six exact entries of the five-uniform table. A separate specification-only review validated the charging argument conditional on the Frankl board. A further Gemini review returned **ACCEPT** for the integer certificate after independently checking the denominator clearing, degree bound and all 108 positive coefficients. These are model audits of a mathematical argument. The finite checks below support the numerical corollary.

## Reproduction

Run the following commands from this directory with standard Python 3 and assertions enabled.

```sh
python3 verify.py
python3 independent_verify.py
python3 integer_certificate.py
```

- `verify.py` partitions all 21 short-set orbits on the five-uniform board, counts 27,825 labelled positive-width short sets, and computes the 366 finite endpoints and infinite tail with exact fractions.
- `independent_verify.py` contains the external reviewer's independently written dynamic program and inclusion–exclusion check. The comparison driver runs it both on positive-width sets and with all 16 subsets of $G_0$ charged conservatively. In both cases the inequalities hold, and the positive-width run recovers the manuscript's exact maxima. A second independent implementation also obtained the conservative bounds by extracting coefficients from $((1+x)^5-1)^c$ and by counting all 27,841 labelled subsets of size at most four.
- `integer_certificate.py` enumerates labelled subsets directly and checks all 108 Newton coefficients of the cleared slack polynomials. Their positivity proves the infinite five-uniform statement using integer arithmetic alone.
- At $s=137,b=24$ the exact transversal load exceeds one. Dropping the reserved-minimum correction would accept this point. Increasing $b$ by one at $s=143$ also produces a load above one. These are failures of the proposed certificates, and make no claim about the true extremal family at those parameters.
