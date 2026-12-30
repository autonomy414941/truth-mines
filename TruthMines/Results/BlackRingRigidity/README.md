# Smooth Stationary Rigidity Near Rotating 5D Emparan–Reall `S¹ × S²` Black Rings

Formal specification (`Statement.lean`) of smooth (`C^∞`, non-analytic) global exterior Hawking
rigidity near every centrifugally balanced singly-spinning five-dimensional Emparan–Reall
`S¹ × S²` black-ring exterior (`0 < ν < 1`; R. Emparan and H. S. Reall, *Phys. Rev. Lett.* **88**
(2002), 101101, `https://arxiv.org/abs/hep-th/0110260`; R. Emparan, *JHEP* **0403** (2004), 064,
`https://arxiv.org/abs/hep-th/0402149`).

## Scope and Claim

`Claim.smoothRigidity` asserts that for every dimensionless shape parameter `0 < ν < 1`, there
exists `ε > 0` (chosen before the unknown metric `g` and before any collar width) such that every
smooth stationary pure-vacuum (`Ric(g) = 0`) Lorentzian metric `g` on an open stationary domain
`U ⊆ ℝ⁵` covering `{x | 1 ≤ rho ν x}` with `{rho ν x = 1}` null and `Close ν g (reference ν) ε`
(`C⁰` on `1 ≤ rho ν x`, `C¹` on `rho ν x ≤ 4 / (1 + ν)²`, and `C²` on `rho ν x ≤ 2 / (1 + ν)`)
admits an effective smooth isometric `ℝ/ℤ` circle action `F` on the entire open exterior
`{x | 1 < rho ν x}` commuting with time translation `shift`.

No Killing collar, pseudoconvex exhaustion hypothesis, real analyticity, outer symmetric collar, or
asymptotic derivative falloff is assumed.

## Global Pole-Free Chart and Key Mathematical Ingredients

1. **Global pole-free Cartesian ingoing Eddington–Finkelstein reference metric (`reference ν`):**
   Using flat ring C-metric level variables `u₁ = x₁² + x₂²`, `u₂ = x₃² + x₄²`,
   `σ₀ = √((u₁ + u₂ - 1)² + 4 u₁)`, `ξ = -(u₁ + u₂ - 1) / σ₀`, `η = -(u₁ + u₂ + 1) / σ₀`, and
   `rho ν = -1 / (ν η)` (with local scaled differentials `dξ`, `dη` equal to `(σ₀ / 2)` times the
   coordinate differentials of `ξ`, `η`), the balanced equilibrium parameters `λ = 2 ν / (1 + ν²)`,
   `R² = (1 + ν²) / (1 - ν)` and ingoing twist shift `w(η) = ν (η + 1) / (ν - 1)` cancel all
   apparent poles at `1 + 2 ν η + ν² = 0`, `1 + ν η = 0`, `ξ = ±1`, and `η = -1`, yielding
   `det(reference ν) = -(1 + 2 ν ξ + ν²)² / (1 - ν)⁴ < 0`, positive-definite 4D spatial restriction
   on `u 0 = 0`, `Ric(reference ν) = 0` (via `Coordinate.ricci_eq_zero_of_dense_chart_pullback` on
   the open dense slit belt `0 < rho ν ∧ rho ν ≠ 1 ∧ ¬(x₁ ≤ 0 ∧ x₂ = 0) ∧ ¬(x₃ ≤ 0 ∧ x₄ = 0)`),
   and `O(|x_sp|⁻²)` asymptotic convergence to `diag(-1, 1, 1, 1, 1)` as spatial radius `|x_sp| → ∞`.
2. **Collapsing-cone horizon limit and transported-tangent comparison:** At `rho ν x = 1`
   (`Σ ≅ S¹ × S²`), the stationary null tangent cone collapses to `ℝ K(x)`, along which
   `(Hess(rho ν))(X, X) / (rho ν - 1)` tends to `-(1 - ν)³ / (4 ν²) * (X 0)² < 0`; projected
   tangent-vector transport along `∇_sp(rho ν)` with total geodesy at `rho ν = 1` controls the
   moving `g`-null cones uniformly on `1 < rho ν ≤ 2 / (1 + ν)` via `C²` closeness.
3. **All-spin ergoregion strict conditional null-convexity:** Across `1 < rho ν ≤ 2 / (1 + ν²)`,
   `Hess(η)(X, X)` on `T`-orthogonal null tangent vectors factors through
   `P₃(ν, η) = G H' - H G' < 0` (`H = 1 + 2 ν η + ν² ≤ 0`, `G = (1 - η²)(1 + ν η) > 0`, so
   `P₃' = -H G'' = -H (-2 - 6 ν η) ≥ 0` and `P₃|_{H=0} = 2 ν G < 0`; cf. M. Durkee,
   `https://arxiv.org/abs/0812.0235`, §3.3.1 eq. (18)), while `reference ν x 0 0 ≤ -(1 - ν)² / (2 (1 + ν)²) < 0`
   on `rho ν x ≥ 4 / (1 + ν)²`.
4. **Toroidal sweep, codimension-2 ring-axis extension, and Euclidean-radius completeness:**
   `s_ν = (1 - ν) / (1 - ν rho ν) ∈ (1, ∞)` sweeps compact regular `S¹ × S²` toroidal levels across
   `{1 < rho ν < 1 / ν} = exterior ν \ {x₃ = x₄ = 0}` (both the ring axis `{x₃ = x₄ = 0}` and
   `|x_sp| → ∞` lie at the limiting value `rho ν = 1 / ν`). Linear Killing-prolongation ODE
   transport (`TruthMines.Core.Geometry.Lorentzian.KillingTransport`) on convex balls extends `Z`
   smoothly across `{x₃ = x₄ = 0} ⊂ exterior ν`, splitting `{|x_sp| ≤ R(ν)}` vs `{|x_sp| ≥ R(ν)}`
   yields global flow completeness via `O(|x_sp|⁻²)` Minkowski coercivity, and connectedness of
   `exterior ν` propagates the `ℝ/ℤ` period kernel globally.

## Closest Prior Art and Delta

- `TruthMines.Results.MyersPerryRigidity` (`#1928`): treats spherical (`S³`) subextremal
  Myers–Perry exteriors where `r` is homogeneous of degree `1` and spherical levels `r > 1` exhaust
  the entire exterior without a non-spherical `S¹ × S²` ergoregion or interior codimension-2 axis
  `{x₃ = x₄ = 0}` at `rho ν = 1 / ν`.
- S. Hollands, A. Ishibashi, and R. M. Wald (`https://arxiv.org/abs/gr-qc/0605106`, Theorem 2):
  assumes real analyticity (`C^ω`) throughout the exterior.
- O. L. Petersen (`https://arxiv.org/abs/1903.09135`, Theorem 1.23): constructs only a local smooth
  horizon Killing collar near a non-degenerate compact horizon section.
- A. D. Ionescu and S. Klainerman (`https://arxiv.org/abs/1501.01587`, Theorem 2.4): requires a
  pre-existing Killing collar and strict conditional null convexity on a given hypersurface.
