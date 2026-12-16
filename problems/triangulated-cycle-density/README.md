# Vertex density of triangulated cycle fillings

Status: solved

## Target
[Briggs and Wells, Question 1.3](https://arxiv.org/abs/2602.17859)
ask for the asymptotic minimum number of vertices of an abstract
triangulation isometrically filling a cycle. Improve their lower bound
of 1/8 on the area density, including the near-isometric limit D*
of [He](https://arxiv.org/abs/2605.08909), who gives an upper bound
of 1/6. This is separate from signed square-filling costs.

## Central gap
The target of a strict improvement is met. The finite theorem
in Lean gives 5V ≥ 91k² whenever 12k ≤ m and boundary-to-boundary
walk lengths are at least 12k/m times cycle distances on the m-cycle.
Taking k = ⌊δm/12⌋ gives a leading bound 91δ²/720. Both isometric
density and D* are at least 91/720.

The six heights are short extensions of distances from anchors ik
on a compressed 12k-cycle, with antipodal complements. In projection
i use the transverse coordinate 5(H[i+1]+H[i+5])+3H[i+3].
Across both sides of all levels, parity forces 308k² thresholds per
anchor. The kernel checks a joint absolute determinant bound of 48
per face over all 7⁶ height difference patterns.

A pair of perpendicular heights forces a diamond of 18k² distinct
grid points. Choose one representative of each, leaving B=V−18k²
others. At most 2V+4B triangles have a horizontal edge touching a
representative, by edge incidence. All other bases must touch a
nonrepresentative, who can account for at most 52 thresholds per
anchor, independently of vertex degree. This yields
1848k² ≤ 48(2V+4B)+312B.

## Ruled out
- **Argument.** Euler's formula alone cannot turn a lower bound on
  triangles into the desired vertex count because each additional
  orientable handle allows four more triangles at fixed vertex count.
- **Lean.** Leading density 1/8 cannot be attained, even with no
  genus restriction and lower distance ratios tending to one.

## Next
The sharp constant remains open between 91/720 and 1/6. A meaningful
next step would control the simultaneous contribution of exceptional
vertices or replace the coarse estimate by a new global principle.

## Branch / PR
[Ready PR 566](https://github.com/tomato414941/truth-mines/pull/566)
on branch `triangulated-cycle-density`. All eight modules passed the
compiled audit and submission checks.
