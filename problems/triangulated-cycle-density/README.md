# Vertex density of triangulated cycle fillings

Status: open

## Target
[Briggs and Wells, Question 1.3](https://arxiv.org/abs/2602.17859)
ask for the asymptotic minimum number of vertices of an abstract
triangulation isometrically filling a cycle. Improve their lower bound
of 1/8 on the area density, including the near-isometric limit D*
of [He](https://arxiv.org/abs/2605.08909), who gives an upper bound
of 1/6. This is a separate graph problem from the square-filling count.

## Central gap
A projection onto two distance coordinates requires a diamond of
grid points. To beat that count, exploit the fact that six such
distance functions are simultaneously short, even in arbitrarily
high genus. Face counts alone do not control the number of vertices.

## Ruled out
- **Argument.** Euler's formula alone cannot turn a lower bound on
  triangles into the desired vertex count because each additional
  orientable handle allows four more triangles at fixed vertex count.

## Next
Use parity at two consecutive height levels to force a triangle for
each integer threshold of a combination of the other five functions.
Combine the six bounds using a local determinant estimate. Count
faces near vertices with duplicated coordinates separately.

## Branch / PR
No submission yet.
