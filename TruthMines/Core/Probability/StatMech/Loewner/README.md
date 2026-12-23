# The Chordal Loewner Equation

## Scope and track alignment

This directory starts Target 3 (*Critical scaling limits & Loewner evolution*) of the approved
`lattice-statmech-critical` foundation track in [`FOUNDATIONS.md`](../../../FOUNDATIONS.md), under
the namespace `TruthMines.Core.Probability.StatMech`. It treats the chordal Loewner equation in the
upper half-plane `ℍ` for a continuous driving function. Chordal `SLE_κ` is the case of the driving
function `√κ B` for a Brownian motion `B`. Everything here is deterministic. The theorems are
classical, and no new result is claimed.

## Main results

Let `U : ℝ → ℝ` be continuous. For `z ∈ ℍ`, let `g_t(z)` be the solution of

```text
∂_t g_t(z) = 2 / (g_t(z) - U_t),   g_0(z) = z.
```

Let `H_t ⊆ ℍ` be the set of points whose solution exists on `[0, t]` and does not meet `U` there,
and let `K_t = ℍ \ H_t` be the Loewner hull. For all `s, t ≥ 0`:

1. `H_t` is open, and `g_t` is a holomorphic bijection of `H_t` onto `ℍ` with the derivative
   `exp (-∫₀ᵗ 2 / (g_s(z) - U_s)² ds)` (`isOpen_loewnerDomain`, `bijOn_loewnerMap`,
   `hasDerivAt_loewnerMap`).
2. `g_t(z) = z + 2 t / z + O(1 / |z|²)` at infinity (`loewnerMap_sub_sub_isBigO`).
3. `g_t` is the only conformal map of `H_t` onto `ℍ` with `g(z) - z → 0` at infinity
   (`isMappingOut_loewnerMap`, `IsMappingOut.eqOn`).
4. `K_t` is bounded and relatively closed in `ℍ`, `H_t` is simply connected, and `K_t` has
   half-plane capacity `2 t` (`isHalfPlaneHull_loewnerHull`, `hasHalfPlaneCapacity_loewnerHull`).
5. The hulls are strictly increasing and have the local growth property: `g_s(K_{s+t} \ K_s)` is
   close to `U_s` for small `t`, uniformly for bounded `s` (`loewnerHull_ssubset`,
   `exists_loewnerHull_subset_ball`).
6. `U_s` is the only point in the closure of `g_s(K_{s+t} \ K_s)` for all `t > 0`. So the hulls
   determine the driving function (`iInter_closure_image_loewnerHull`, `eqOn_of_loewnerHull_eq`).
7. Markov property: `g_{s+t} = g̃_t ∘ g_s`, and `g_s(K_{s+t} \ K_s) = K̃_t`, where `g̃` and `K̃`
   belong to the driving function `U_{s + ·}` (`loewnerMap_add`, `image_loewnerHull_diff`).
8. Scaling and translation: for `a > 0`, the hull for `a U_{· / a²} + b` at time `a² t` is
   `a K_t + b` (`loewnerHull_affine`, `loewnerMap_affine`).

In the notes by Berestycki and Norris, Proposition 8.2 states that the hulls `K_t` have the local
growth property and half-plane capacity `2 t`, that `g_t` is the mapping-out function of `K_t`, and
that `U` is recovered from the hulls as in item 6. The uniqueness in item 3 and the form of the
expansion in item 2 are in their Theorem 4.3.

## Modules

- [`Trajectory.lean`](Trajectory.lean): solutions of the equation, the formula for the difference of
  two solutions, and existence, forwards for points far from `U` and backwards for all points.
- [`MappingOut.lean`](MappingOut.lean): hulls, mapping-out functions and half-plane capacity for
  arbitrary bounded sets. Uniqueness is proved with a Schwarz–Pick inequality for `ℍ`, without
  boundary values or the reflection principle.
- [`ConformalMap.lean`](ConformalMap.lean): item 1.
- [`Hull.lean`](Hull.lean): items 2 to 4.
- [`Chain.lean`](Chain.lean): items 5 to 8.

## Not treated here

- The existence of a mapping-out function for every hull, and the converse direction of Loewner's
  theorem: that every family of hulls with the local growth property and half-plane capacity `2 t`
  comes from a continuous driving function.
- The equation on the real line and the swallowing of boundary points.
- `SLE_κ` itself: its law, the trace (Rohde–Schramm), and its phases.

## References

- N. Berestycki, J. R. Norris,
  [*Lectures on Schramm–Loewner Evolution*](https://www.statslab.cam.ac.uk/~james/Lectures/sle.pdf),
  2016, Theorem 4.3, Section 7.1, Propositions 8.1 and 8.2.
- G. F. Lawler, *Conformally Invariant Processes in the Plane*, Mathematical Surveys and Monographs
  114, AMS, 2005, Section 4.1.
- O. Schramm, *Scaling limits of loop-erased random walks and uniform spanning trees*, Israel J.
  Math. 118 (2000) 221–288.
