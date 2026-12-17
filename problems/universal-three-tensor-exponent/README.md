# The universal asymptotic rank exponent for three tensors
Status: parked

Determine the least α for which every n × n × n tensor over a field F has asymptotic rank at most n^α. Does equality α = 2/√3 hold over every field?

**Prior art (checked statements).** Zhou [Problem 8.3](https://arxiv.org/abs/2611.38525), sharp σ₃ part. Alman, Michałek and Vassilevska Williams [Theorem 1.1](https://hexagonmath.org/2611.01211v1) give 2/√3 ≤ α ≤ 10161/8503. OpenAI Math Family 379 supplies the CAT(0) geometry, Euclidean triangle and polynomial multiplication methods. The general-format results of Truth Mines #310 and #317 do not settle order three. The weighted question in [Tomar](https://hexagonmath.org/2612.00226v5) gives related test cones.

**Plan (argument, unverified).** Bound the geometric median cost of three points by 2/√3 times their diagonal price in every spectral geometry. Analyze the tangent cone at a Fermat point, combining angular variation on sectors with the polynomial multiplication profile. Test proposed estimates on products of a Euclidean flat with a tripod before formalizing.

**December 17, argument only.** Derived a directional lower bound on three sheets meeting in a plane, the tripod times R² obstruction discussed by Tomar. Put tips (z_i,t_i) in different sheets. For a uniform planar unit u let a_i = u·z_i, b = max_{i<j}(t_i a_j+t_j a_i)/(t_i+t_j), e_i = t_i+(a_i−b)(π/2+arctan((a_i−b)/t_i)). The shared price is at least E[π b+Σe_i−min e_i]. Enlarge all tips by the same big disk in the plane, then add planar caps with disjoint sets of normal directions. Intersecting submodularity bounds each cap increment in a flat formed by two sheets, choosing the two best sheets separately for each direction. The disk width cancels. See log for the proof, with OpenAI Family 379 inputs.

**Computation.** For unit radii with three horizontal directions at 120 degrees and common vertical height t, the target price is 3√3/2. Numerical quadrature and the integrated formula both give 2.640466 at t=.5, sufficient there. But at t=.82, both this estimate and the ordinary tripod bound fall short. Tested radial rescalings with AMVW Prop. 8.4 also leave slack. These are test geometries, not asserted spectral realizations. No Lean result.

**Next step.** A stronger inequality detecting the price of all three sheets at a given normal is needed. The log describes a conditional analogue of the copositive bound and the obstacle with copying polynomial degrees. General cones need further work even if that succeeds.
