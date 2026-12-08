---
status: obstructed
---

# Kobon triangles K(16)

Checked on 2026-12-03. The Kobon triangle number $K(n)$ asks for the maximum
number of non-overlapping triangular regions formed by $n$ straight lines in
the Euclidean plane.

In Parpalak and Utkin ([arXiv:2611.03096v1](https://arxiv.org/abs/2611.03096),
§5.2, Conjecture 5.1, 2026-11-02), $K(16)$ is the smallest open Kobon number,
with the current record standing at $72 \le K(16) \le 74$ (and Conjecture 5.1
predicting $K(16) = 72$). The public archive
[`ud1/kobon-solutions@29f406e`](https://github.com/ud1/kobon-solutions/tree/29f406e33199cdcb381ac100effa4dd2bd2c7858)
collects $1{,}199$ realizations achieving $72$ Kobon triangles, including
`16-pa4j4nw096ra`.

## Verified obstructions for first-pass approaches

- **Single-line projective replacement from `16-pa4j4nw096ra`.** Keeping any
  $15$ lines of the $72$-triangle arrangement `16-pa4j4nw096ra` from
  `ud1/kobon-solutions@29f406e33199cdcb381ac100effa4dd2bd2c7858` and replacing
  the $16$th line with any real projective line and any choice of the line at
  infinity yields at most $72$ triangles across all $242{,}524$ dual strata in
  exact integer arithmetic. Confirmed by independent Euler face counts and an
  independent exact determinant and triangle-count audit (Claude Opus 5.5).
- **Single-line pseudoline replacement across all $1{,}199$ public arrangements.**
  Across all $1{,}199$ public $72$-triangle arrangements in
  `ud1/kobon-solutions@29f406e33199cdcb381ac100effa4dd2bd2c7858`, all
  $1{,}199 \times 17 \times 16 = 326{,}128$ ordered choices of the line at
  infinity and the deleted line from the $17$ supporting projective lines,
  together with an arbitrary pseudoline insertion, yield at most $72$
  triangles. Confirmed by an independent primal triple count and an independent
  source audit (Claude Opus 5.5).
- **Multi-line perturbations and global upper bounds.** Arrangements that
  differ from every one of the $1{,}199$ public $72$-triangle configurations on
  at least two lines, as well as an unconditional proof of $K(16) \le 72$,
  remain open.
