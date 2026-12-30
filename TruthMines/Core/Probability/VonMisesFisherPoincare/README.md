# The sharp von Mises–Fisher Poincaré inequality on S³

The target is the round unit sphere in actual Euclidean four-space,
with the canonical normalized surface measure and its genuine
exponential tilt `vmf 4 b` for an arbitrary vector parameter `b`.
The Dirichlet energy of a continuously differentiable Euclidean
test function restricted to the unit sphere is the squared norm of
its gradient projected orthogonally to the tangent plane.

For the axial parameter, polar coordinates give weight
`sin(θ)^d exp(κ cos(θ))`; the angular decomposition uses the actual
normalized sphere measure. Barta's positive comparison function
`sin(θ) exp(-c κ cos(θ))`, with `c=(p+1)/(d+3)`, yields the gap
`d+1` when `p=0` for the angular component and `p=1` for the
differentiated radial operator. In the radial step the inverse
weighted derivative is constructed explicitly using the primitive
of the mean-zero test times the density, divided by the density.
The bound by a constant times sine gives the needed endpoint flux
conditions. Integration by parts and a nonnegative square prove
the radial estimate without assuming a spectral decomposition.
The angular step starts from the circle Fourier/Parseval Wirtinger
inequality and uses exact lower-sphere Dirichlet energies. Rotating
the axis covers every vector tilt. At zero tilt the coordinate
function gives variance 1/4 and round energy 3/4.

The intended public entry points in `Poincare.lean` are
`vmf_four_poincare`, `vmf_four_poincare_equality`, and
`vmf_four_poincare_optimal`.

## Source and scope

This is the uniform gap 3 in Lemma A1 and Appendices D.1–D.2 of
[*The Yang–Mills Mass Gap from One Bound at One Scale*, fixed preprint
version 1](https://www.preprints.org/manuscript/202611.1282/v1).
The proof here uses the same ground-state comparison and a direct
interval Dirichlet-form argument in place of its spectral-eigenfunction
route. All measures, gradients, and Fourier coefficients are the
native mathematical objects; no assumption of a spectral gap or
a replacement sphere law is introduced. This is not a statement
about the interacting lattice measure or a Yang–Mills mass-gap
resolution.

**Work in progress:** the complete proof chain is not yet verified;
this README describes the exact mathematical target and proof design,
not a claim of kernel verification.
