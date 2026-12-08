# Fourteen points in the Heilbronn triangle problem

Let $h(14)$ be the supremum, over sets of fourteen points in the closed unit
square, of the area of their smallest triangle. The Beyleveld configuration
gives $h(14) \ge t$, where $t$ is the smallest positive root of
$320t^3 + 768t^2 - 60t + 1 = 0$. Lean places $t$ strictly between
0.024303979620992486 and 0.024303979620992487. Exactly 26 of the 364
triangles in this configuration attain $t$. The optimal value of $h(14)$
remains open. [Chappell’s exact realization of Beyleveld’s configuration](https://github.com/rhyschappell/heilbronn-n14-exact/tree/885246a9b62fc11f5a513b07c29408c00fb15d9d)

The coordinates are quadratic polynomials in a real root $a$ of
$8a^3-12a^2-12a+1=0$ in $[7/100,8/100]$. The certificate reduces each
signed area difference modulo that cubic. Zero coefficients certify equality.
For the remaining comparisons, two midpoint splits from `Core.IntervalBnB`
divide the parameter interval into three pieces. The cubic is positive on
the first two. On the third, rational interval arithmetic settles all 338
strict comparisons. Twelve of these comparisons remain undecided on the
original interval. The geometric theorem uses the Euclidean area form on
three distinct vertices of a finite set.

- `recordArea_le_heilbronnNumber` gives the lower bound.
- `exists_configuration_minimum` gives a fourteen-point set attaining that minimum.
- `minimizingTriples_card` counts each attaining triangle once.
- `#frontier` lists `BeyleveldMinimum` as settled.

Run both checks from the repository root.

```sh
lake build TruthMines.Core.IntervalBnB TruthMines.HeilbronnTriangle
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json \
  TruthMines/Core/IntervalBnB.lean TruthMines/HeilbronnTriangle/*.lean
```
