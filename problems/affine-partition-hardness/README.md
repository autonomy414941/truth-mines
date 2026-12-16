# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head a9f49d27 replaces the binary Fourier-based completion step with a mixed-size, all-field result. If disjoint removed affine pieces all have dimension at least d and leave exactly q^d points, the hole itself is an affine d-flat. Every linear projection of the holes is constant or uniform by fiber-count congruences; counting collisions of two points under a random functional then shows the holes fill their affine span. Finite replay confirmed 686 fixed-seed cases over q=2,3,4. Static gate passed.

The dimensions of the removed pieces are necessary; this neither asserts completion for multiple same-size holes nor improves the graph compression exponent. Draft unchanged.
