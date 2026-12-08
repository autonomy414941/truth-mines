---
status: active
---

# Linear Hirsch conjecture counterexample dimension

Checked on 2026-12-03. For bounded $d$-polytopes with $n$ facets, the Hirsch
bound $\Delta(d, n) \le n - d$ is proved for $d \le 3$ (all $n$) and for all
$n - d \le 6$ (Bremner and Schewe, [arXiv:0809.0915](https://arxiv.org/abs/0809.0915),
2011; Bremner, Deza, Hua, and Schewe,
[arXiv:0911.4982](https://arxiv.org/abs/0911.4982), 2012). From above,
Venkatesh ([hexagon:2611.01335v2](https://hexagonmath.org/abs/2611.01335v2),
2026-11-30, Lean 4) constructed a rational counterexample in dimension $d = 14$
($n = 28$, diameter $15$), while Chen and Wiebe
([arXiv:2611.38348](https://arxiv.org/abs/2611.38348), 2026-11-27) proved all
$4{,}091$ Criado-Santos topological prismatoids non-realizable.

Thus the minimum counterexample dimension satisfies $4 \le d_{\min} \le 14$ for
arbitrary facet counts $n$, and $7 \le d \le 13$ in the $n = 2d$ ($d$-step)
form (see [hexagon:2611.01335v2 §9](https://hexagonmath.org/pdf/2611.01335v2)).

## Verified obstructions for first-pass approaches

All checks below cover every continuous real placement via exact rational cone
subdivision (handling boundary/degenerate walls by taking limits from the
relative interior of each base) rather than finite sampling, and pass $60/60$
positive controls recovering known width-$6$ and width-$7$ witnesses.

- **Single-point base replacement from $17$-point subsets of $Q_{19}$ and $Q_{20}$ ($5$-prismatoids).**
  Adding any real point on either base to any $17$-point subset of the
  published $Q_{19}$ ($342$ cases) or main $Q_{20}$ ($2{,}280$ cases) yields
  width $\le 5$ everywhere (5 degenerate test configurations independently
  verified at widths $5, 4, 5, 5, 5$ with the public verifier).
- **Single-point base replacement from $18$-point subsets of the published $6$D $21$-point prismatoid.**
  Adding any real point on either base across all $2{,}660$ subsets yields
  width $\le 6$ everywhere.
- **One-point deletion from $Q_{19}$, suspension of another vertex, and opposite-side point perturbation.**
  Across all $3{,}060$ families and $602{,}324$ intervals/boundaries, every
  configuration has width $\le 6$ (positive control on the published $20$-point
  $6$D lift attains width $7$).
- **General novel coordinate configurations** outside these local perturbations
  of $Q_{19}/Q_{20}$ remain open.
