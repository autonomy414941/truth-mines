# Smooth compact-group actions: Bochner linearization

The library gives the classical fixed-point linearization theorem for an
arbitrary compact Lie group acting jointly smoothly on a finite-dimensional real
manifold, using boundaryless charts directly in the model vector spaces. This
is the smooth case, rather than the whole finite-regularity or continuous-group
formulation of the classical theorem. The meanings are those of native Mathlib
manifold charts, smooth group actions, Bochner-Haar integration, and
manifold derivatives, not a prescribed linear local model.

Reference: J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Theorem 2.2.1,
"Bochner's Linearization Theorem"; S. Bochner, *Compact Groups of
Differentiable Transformations*, Ann. Math. 46 (1945), 372–381.

| Module | Mathematical content |
|---|---|
| `InvariantCore` | Compactness makes the largest invariant subset of an open set open. |
| `CoordinateAction` | Native invariant chart domain, actual smooth action and its differentiated multiplication law at a fixed point. |
| `PartialJets` | Joint continuity of the partial jets, including the actual derivative representation, in arbitrary local group charts. |
| `AveragedChart` | Haar probability average, exact all-order differentiation, identity derivative at the fixed point, and equivariance. |
| `BochnerLinearization` | `fixedPointRepresentation`, `mfderiv_fixedPoint`, and `bochner_linearization`: an actual open partial homeomorphism with smooth forward and inverse maps, invariant source and target, and equivariance for the tangent representation. |

The proof uses the standard chart-averaging argument. In native coordinates
with fixed point `u₀`, and coordinate action `a_g` with derivative `ρ(g)` at
`u₀`, average `ρ(g)(a_(g⁻¹)(u) - u₀)` over normalized left Haar measure.
Compactness and the proved continuous partial jets supply all local
dominating bounds for the existing Bochner differentiation API. The
identity derivative permits the inverse function theorem; taking the
invariant open core of its source makes both neighborhoods invariant.

This is the fixed-point linearization theorem itself, not a claim of the
general nonfree slice theorem, an exceptional stabilizer classification,
or a global quotient manifold construction. In particular it does not
assume an invariant Riemannian metric or an already-linear action.
