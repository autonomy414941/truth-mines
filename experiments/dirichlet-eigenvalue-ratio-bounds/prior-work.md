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
  and the lower bound 35/11 from a rectangle.
- Q.-M. Cheng and X. Qi, [arXiv:1104.5298](https://arxiv.org/abs/1104.5298). After the bounds
  6 (Payne, Pólya, Weinberger), `3 + sqrt 7` (Brands), 5.622 (Hile and Protter) and
  `(15 + sqrt 345)/6` (Marcellini) for `(lambda2 + lambda3)/lambda1`: "very recently, Chen and
  Zheng have obtained 5.3507." The reference is D. Chen and T. Zheng, *Bounds for ratios of
  the membrane eigenvalues*, J. Differential Equations 250 (2011) 1575-1590.
- Q. Wang and C. Xia, [arXiv:1810.09415](https://arxiv.org/abs/1810.09415), states the same
  bound of Chen and Zheng as `5.3507^-`.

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

## Comparison

| quantity                         | earlier bound                        | this directory |
| :------------------------------- | :----------------------------------- | :------------- |
| `lambda3/lambda1`                | 3.83103 (Ashbaugh, Benguria 1996)    | 3.6872         |
| `(lambda2 + lambda3)/lambda1`    | 5.3507 (Chen, Zheng 2011)            | 5.2742         |

Combining the bound 5.3507 for the sum with Yang's inequality gives about 3.770 for
`lambda3/lambda1`; this combination was not found in the literature that was read.
