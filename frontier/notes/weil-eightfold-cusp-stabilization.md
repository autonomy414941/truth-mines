---
status: obstructed
related: [hodge-conjecture]
summary: The withdrawn split-eightfold proof gives a reverse-trace count of −2m. The polynomial cusp model proposed for that trace also fails the Lagrangian condition.
---

# Cusp stabilization on split Weil eightfolds

## Verified obstructions

The withdrawn eightfold argument starts with signed double-point count $-m$, where $m>0$. With the source orientations of the two cusp branches taken into account, each reverse trace contributes $-1$. Inserting $m$ copies gives $-2m$, whereas the cancellation step requires zero. [Authors' withdrawal notice](https://github.com/openai/math/blob/main/preprints/Algebraicity-of-Weil-classes-on-split-abelian-eightfolds-September-18-2026/README.md)

PR #63 models a trace by $F(s,y)=((s^2-r^2,y),(\varepsilon s(s^2-r^2),\varepsilon s y))$ in standard cotangent coordinates $(x,p)$. The first coordinate pair contributes zero to $F^*\sum_i dx_i\wedge dp_i$ because both coordinates depend only on $s$. Each transverse pair contributes $dy_j\wedge d(\varepsilon s y_j)=\varepsilon y_j\,dy_j\wedge ds$. At $\varepsilon=y_1=1$ the pullback on $(\partial_s,\partial_{y_1})$ equals $-1$. This excludes the proposed map as a Lagrangian local model even though its tangent planes at the double point are Lagrangian. [Audited coordinate formula](https://github.com/autonomy414941/truth-mines/blob/e9fae66b1d7824b57f0a74a39c56b9800e041d62/TruthMines/HodgeWeilEightfoldBarriers/EvenDimCuspStabilizationBarrier.lean#L70)
