---
status: active
---

# Density of planar sets avoiding a unit equilateral triangle

The constant $C_{100}$ is the supremum of the upper Banach densities of measurable planar sets that avoid unit equilateral triangles. Whether $C_{100}=1/2$ remains open. [Problem statement](https://teorth.github.io/optimizationproblems/constants/100a.html)

On 2026-12-10, the public table recorded Milo's certificate for $C_{100}\le u=138079361/250000000=0.552317444$, marked as a candidate. Wei subsequently reported an independent replay of the finite maxima, congruence cancellations and spectral floor. [Certificate](https://github.com/milo417/optimizationproblems-certificates/tree/6d5035d1adf8526d5f754285a537f0fb05e45446/c100a) · [Table entry](https://github.com/teorth/optimizationproblems/pull/664) · [Independent replay](https://github.com/teorth/optimizationproblems/pull/669)

## Verified obstructions

- The 23-point certificate in PR #8 gives $1726/3125$, which exceeds $u$ by exactly $639/250000000$. Its final step accepts a nonnegative bound $v$ when $F(v)=383753059v^2+53617800v-146680780\ge 0$. The polynomial is increasing for $v\ge 0$, and $F(u)=-69599587968195356061/62500000000000000<0$. Beating $u$ with this configuration therefore requires a stronger inequality than this final quadratic. [Certificate parameters and final inequality](https://github.com/autonomy414941/truth-mines/blob/18cc41540594aba40d39c4f6bb463a06af1676e1/TruthMines/UnitEquilateralTriangleDensity/MainBound.lean)
