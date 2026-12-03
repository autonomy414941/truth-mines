# Earlier bounds on lambda3/lambda1 and (lambda2 + lambda3)/lambda1

Checked on 2026-12-03. This file records what was read and what was not. It does not prove
that no better bound has been published.

## Sources that were read

The statements below were read in the TeX sources on arXiv.

- M. S. Ashbaugh, *Isoperimetric and universal inequalities for eigenvalues*,
  [arXiv:math/0008087](https://arxiv.org/abs/math/0008087).
  - The setting is "a bounded domain (=connected open set) Omega in Euclidean space R^n".
  - Equation (2.16) and the text after (2.18): `lambda2/lambda1 <= j_{1,1}^2/j_{0,1}^2`,
    about 2.5387, in the plane. "This PPW conjecture was proved in 1990 by Rafael Benguria and
    the author", with references to Ashbaugh and Benguria, Ann. Math. 135 (1992) 601-628 and
    Commun. Math. Phys. 147 (1992) 181-190.
  - Equation (3.31), "the main (or 'first') inequality of Hong Cang Yang":
    `sum_{i=1}^m (lambda_{m+1} - lambda_i)(lambda_{m+1} - (1 + 4/n) lambda_i) <= 0`.
    The reference is a 1995 preprint of H. C. Yang, a revision of ICTP preprint IC/91/60.
  - Equations (3.44) and (3.45): `5.077 <= sup (lambda2 + lambda3)/lambda1 <= 5.50661` and
    `3.1818 <= sup lambda3/lambda1 <= 3.83103`, both attributed to Ashbaugh and Benguria,
    *Bounds for ratios of the first, second, and third membrane eigenvalues*, in Nonlinear
    Problems in Applied Mathematics, SIAM, 1996, pp. 30-42. The survey calls 5.077 for the sum
    a conjecture of Payne, Pólya and Weinberger.
- M. Levitin and R. Yagudin, *Range of the first three eigenvalues of the planar Dirichlet
  Laplacian*, [arXiv:math/0203231](https://arxiv.org/abs/math/0203231). It quotes the same
  bound 3.83103, attained by the Ashbaugh-Benguria curve at `lambda2/lambda1` about 1.65728,
  and the lower bound 35/11 from a rectangle. It lists the Ashbaugh-Benguria bounds for
  `y = lambda3/lambda1` in terms of `x = lambda2/lambda1` as five curves: `y < K x` with
  `K = 2.5387...` for `x <= 1.396`, Yang's bound up to 1.634, the middle root `F(x)` of a
  cubic up to 1.676, `H(x) - x` up to 2.198 and `G(x)` up to 2.539, where

      G(x) = inf over beta > 1/2 of  e + (x - e) / (C(beta) (x - e) - 1),   e = beta^2/(2 beta - 1),
      C(beta) = ((2 beta - 1)/beta)  int_0^j t^3 J_0(t)^(2 beta) dt / int_0^j t J_0(t)^(2 beta) dt,

  with `j = j_{0,1}` and the infimum over the `beta` with `x > e + 1/C(beta)`.
- Q.-M. Cheng and X. Qi, [arXiv:1104.5298](https://arxiv.org/abs/1104.5298). After the bounds
  6 (Payne, Pólya, Weinberger), `3 + sqrt 7` (Brands), 5.622 (Hile and Protter) and
  `(15 + sqrt 345)/6` (Marcellini) for `(lambda2 + lambda3)/lambda1`: "very recently, Chen and
  Zheng have obtained 5.3507." The reference is D. Chen and T. Zheng, *Bounds for ratios of
  the membrane eigenvalues*, J. Differential Equations 250 (2011) 1575-1590.
- Q. Wang and C. Xia, [arXiv:1810.09415](https://arxiv.org/abs/1810.09415), states the same
  bound of Chen and Zheng as `5.3507^-`.
- Y. Li, Q. Tang and H. Zhang, *The Ashbaugh-Benguria reciprocal-gap conjecture for Dirichlet
  eigenvalues*, [arXiv:2607.01135](https://arxiv.org/abs/2607.01135) (version 1, July 2026).
  Theorem 1.2: "Let N >= 2. Then every bounded domain Omega in R^N satisfies"
  `sum_{i=1}^N lambda_1/(lambda_{i+1} - lambda_1) >= N/(j_{nu+1,1}^2/j_{nu,1}^2 - 1)` with
  `nu = (N - 2)/2`. Only the statement and the introduction were read, not the proof. The
  introduction says that "the sum conjecture remains open in full generality" and that the
  reciprocal-gap inequality "does not imply the stronger PPW sum conjecture". The paper states
  no numerical bound for `lambda3/lambda1` or for the sum. In the plane the theorem gives a
  bound for `lambda3/lambda1` when `lambda2/lambda1 > 1.77`, which the README compares with
  the bound of this directory.

## Sources that were not read

- The paper of Chen and Zheng itself. The value 5.3507, and the fact that it holds without an
  extra condition, are taken from the two citing papers.
- The original papers of Ashbaugh and Benguria and the preprint of Yang. Their statements are
  taken from Ashbaugh's survey.

## Search for later work

- Two literature searches in this project, on 2026-12-03, for improvements of either bound
  after 2011 and for semidefinite or computer-assisted bounds on ratios of Dirichlet
  eigenvalues. Neither found one. They used web search and arXiv listings, not citation
  databases.
- `tools/check_prior_art.py` with queries for the two ratios and the constants 5.3507 and
  3.83103: no arXiv hit; the OpenAlex and lefttosolve lookups failed that day.
- A later lookup in the OpenAlex citation database, on 2026-12-03. It listed the works that
  cite Chen and Zheng (29), Levitin and Yagudin (14), the published version of Wang and Xia
  (8), the preprint of Li, Tang and Zhang (2), and, from 2012 on, two papers of Ashbaugh and
  Benguria from 1993 (9 and 47). All titles were read, and the abstracts of the works from 2025
  and 2026 whose titles concern ratios or sums of Dirichlet eigenvalues. The only one that
  changes the comparison is the preprint of Li, Tang and Zhang above; the two searches before
  it had missed it. The 1996 paper of Ashbaugh and
  Benguria was not found in the database, so works that cite only that paper were not listed.

## Comparison

| quantity                         | earlier bound                        | this directory |
| :------------------------------- | :----------------------------------- | :------------- |
| `lambda3/lambda1`                | 3.83103 (Ashbaugh, Benguria 1996)    | 3.6872         |
| `(lambda2 + lambda3)/lambda1`    | 5.3507 (Chen, Zheng 2011)            | 5.2742         |

Combining the bound 5.3507 for the sum with Yang's inequality gives about 3.770 for
`lambda3/lambda1`; this combination was not found in the literature that was read.

For `lambda2/lambda1` above about 2.2475 the reciprocal-gap inequality is below the bound of
this directory, and so is the curve `G` above about 2.265 (floating point evaluation at 2.5:
2.580 and 2.596 against 2.771). The README compares the curves and gives the bound for the sum
that follows when the reciprocal-gap inequality is used as well, 5.2549.
