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
   `rho ν = -1 / (ν η)`, the balanced Emparan–Reall equilibrium values `λ = 2 ν / (1 + ν²)`,
   `R² = (1 + ν²) / (1 - ν)` and the ingoing twist shift `w(η) = ν (η + 1) / (ν - 1)` cancel all
   apparent poles at `1 + 2 ν η + ν² = 0`, `1 + ν η = 0`, `ξ = ±1`, and `η = -1`, yielding
   `det(reference ν) = -(1 + 2 ν ξ + ν²)² / (1 - ν)⁴ < 0`, positive-definite 4D spatial restriction
   on `u 0 = 0`, and `O(|x|⁻²)` asymptotic convergence to `diag(-1, 1, 1, 1, 1)`.
2. **Collapsing-cone horizon divided-Hessian limit:** At `rho ν x = 1` (`Σ ≅ S¹ × S²`), the
   stationary null tangent cone collapses to `ℝ K(x)`, along which `(Hess(rho ν))(X, X) / (rho ν - 1)`
   has the constant negative limit `-(1 - ν)³ / (4 ν²) * (X 0)² < 0` across all of `S¹ × S²`.
3. **All-spin ergoregion strict conditional null-convexity:** Across the entire ergoregion
   `1 < rho ν ≤ 2 / (1 + ν²)`, `Hess(η)(X, X)` on `T`-orthogonal null vectors tangent to
   `rho ν = const` factors through `P₃(ν, η) = 4 ν² η³ + (3 ν³ + 5 ν) η² + (2 ν² + 2) η + (ν - ν³) < 0`
   (certified by an 18-term positive-integer polynomial identity under `ν = 1 / (1 + s)`, `s > 0`),
   while `reference ν x 0 0 ≤ -(1 - ν)² / (2 (1 + ν)²) < 0` on `rho ν x ≥ 4 / (1 + ν)²`.
4. **Toroidal sweep and codimension-2 ring-axis extension:** `s_ν = (1 - ν) / (1 - ν rho ν)` sweeps
   compact regular `S¹ × S²` levels across `{1 < rho ν < 1 / ν} = exterior ν \ {x₃ = x₄ = 0}`, and
   linear radial Killing transport ODEs extend the stationary Killing field and its `ℝ/ℤ` period
   smoothly across the codimension-2 axis `{x₃ = x₄ = 0} ⊂ exterior ν`.

## Closest Prior Art and Delta

- `TruthMines.Results.MyersPerryRigidity` (`#1928`): treats spherical (`S³`) subextremal
  Myers–Perry exteriors where radial levels `r > 1` foliate the entire exterior without an interior
  `S¹ × S² → S³` topological transition or codimension-2 ring axis `{x₃ = x₄ = 0}` inside the exterior.
- S. Hollands, A. Ishibashi, and R. M. Wald (`https://arxiv.org/abs/gr-qc/0605106`, Theorem 2):
  assumes real analyticity (`C^ω`) throughout the exterior.
- O. L. Petersen (`https://arxiv.org/abs/1903.09135`, Theorem 1.23): constructs only a local smooth
  horizon Killing collar near a non-degenerate compact horizon section, without global extension
  across the non-spherical `S¹ × S²` ergoregion.
- A. D. Ionescu and S. Klainerman (`https://arxiv.org/abs/1501.01587`, Theorem 2.4): requires a
  pre-existing Killing collar and strict conditional null convexity on a given hypersurface; here a
  single tolerance `ε(ν) > 0` is chosen prior to `g` and any collar width, controlling the moving
  collapsing horizon cone on `S¹ × S²`, the full non-spherical ergoregion, and the codimension-2
  ring-axis extension globally.
