---
status: settled
---

# Exact positive Waring bounds from Wooley's intermediate powers theorem

## Verified obstructions

For exponents 7 through 16, an anchor construction that adds a positive
overhead to Wooley's Table 1 cannot improve the corresponding exact positive
bound. This comparison concerns upper bounds only. The optimal values remain
a separate question.

[Wooley, On Waring's problem for intermediate powers](https://arxiv.org/pdf/1602.03221)
states Theorem 1.1 for at most H(k) summands. Equation (2.1) counts exactly
t + u summands with every base positive, including the smooth bases in
[1, P]. Table 2 gives t + u = H(k), and the end of Section 4 proves
positivity of this count for all sufficiently large integers.

For each fixed j ≥ H(k), represent n − (j − H(k)) and append j − H(k)
ones. The threshold may depend on j, as allowed by the definition in
[Benfield and Lippard, Section 1](https://arxiv.org/pdf/2404.08193).
Thus the proof already gives the following comparison bounds.

| k | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|----|----|----|----|----|----|----|
| Upper bound on G(1,k) | 31 | 39 | 47 | 55 | 63 | 72 | 81 | 90 | 99 | 108 |

This argument uses the positivity of the variables in the counting theorem.
An abstract bound on G(k) alone does not supply that information.
