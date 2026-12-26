# Localized finite-laminate completion of determinant-preserving atomic measures

Let a finite positive measure on real 2×2 matrices have barycentre `A₀=(p₀,q₀)`. Restrict all matrices, **including intermediate splitting nodes**, to a product of open convex sets of rows `P × K`. Does determinant preservation alone permit an exact finite laminate, if one may add mass only on the row plane `{p₀} × K`?

The proposed result is **yes, if and only if**. All original masses stay unchanged, with exactly one original leaf per support point. The extra mass has barycentre `A₀` and uses at most `2n−1` additional leaves for `n` original support points, counted with multiplicity. Neither a mass bound nor a splitting of the original measure alone is asserted.

- **Main statement:** `Claim.finiteLaminateCompletion` in `Statement.lean`. Its witness is a positive binary splitting tree, not a limit, a determinant moment condition restated, or a claim that a particular convex hull contains the root. `CompletedTree` records the two colours of leaves independently, even if an original and a correcting atom coincide.
- **Variational consequence:** `Claim.flatRowPolyaffineSupport`. If a finite rank-one convex integrand is affine on `{p₀} × K`, a single affine function of the entries and the determinant supports it from below on the whole cylinder and agrees with it on that entire slice. No smoothness, isotropy or homogeneity is required. This does **not** settle the unrestricted planar Morrey conjecture.
- **Nontrivial example:** With at most two atoms, determinant balance already forces a trivial or rank-one split (the defect for two normalized weights is their product times the determinant of the difference). Three is therefore the smallest possible nontrivial support size. `ThreeWell.lean` gives three determinant-balanced atoms with no rank-one-connected pair and exhibits the entire compensated six-leaf tree explicitly. The common zero of the three determinant lines lies outside the allowed half-plane, so the construction cannot simply use their intersection. Adding any amount of mass at the barycentre alone still leaves pairwise rank-two differences. Thus at least two distinct correction sites are necessary; the exhibited tree uses three. No optimality claim is made for the general leaf bound.

## Why the completion exists

An atom with mass `w` and rows `(p,q)` carries the affine functional `L(z)=w·det(p−p₀,q−z)`. Barycentre and determinant balance say that the sum of these functionals vanishes identically. A zero of one functional lets us move the atom's second row to that zero, with one additional leaf on the prescribed row plane. Openness keeps the correcting leaf inside the domain; its mass need not be small.

A balanced family always contains a pair that can be joined after such moves. Either the two functions have a common zero inside the domain, or they are both positive at one point and both negative at another. In the latter case, transport the two atoms to their respective zeros on the chord between the two points. Choosing their new masses in the ratio of the slopes makes the transported pair rank-one connected. A merge reduces the number of active atoms by one. After at most `n−1` pair merges, one final flat leaf recentres the root. Conversely, the determinant is affine on each rank-one edge and on the correction plane, so completion forces the original determinant identity.

In the variational consequence, subtract the affine restriction from the integrand. All correcting leaves now have zero cost. Jensen on each genuine finite tree shows that every positively weighted balanced family has nonnegative cost. A finite-dimensional supporting functional on minor coordinates gives the common polyaffine minorant. The proof uses only weighted finite sums, not an assumption that arbitrary gradient measures are laminates.

[Geometric construction](LaminationCompletion.md) · [Scope and prior results](Scope.md)

**Verification status:** research branch. The proof has been reviewed on paper; the entire Lean implementation, downstream checks and formal repository review are not yet confirmed.
