module

public import TruthMines.PentagonalK3.CubicPencil
public import TruthMines.PentagonalK3.Domination

/-!
# A two-parameter family of K3-type surfaces dominated by products of pentagonal curves

Let `q t = t (t - 1)`, `g t = t² - t + 1`, `h t = (t + 1) (2 t - 1) (t - 2)` and
`D₅ v = v⁵ - 5 v³ + 5 v`.  For parameters `s`, `t` consider

* the pentagonal curves `C_s : q s · y⁵ = x (x - 1) (x - s)` (the cyclic covers of the line of
  degree five with local monodromies `(1, 1, 1, 2)`; they form the one-parameter family of
  genus-four curves in Moonen's list of special families of cyclic covers, and already appear in
  de Jong–Noot);
* the surface `X_{s,t} : 27 · q s · q t · Y² = (v + 2) (4 X³ - 12 · g s · g t · X + 2 · h s · h t
  + 27 · q s · q t · D₅ v)`, an elliptic surface over the `v`-line.

The modules below prove, over an arbitrary field in which `2` and `3` are invertible:

1. `OnPencil.model`, `OnModel.pencil`, `hidden_involution` (`CubicPencil`): the pencil of plane
   cubics `q t · μ · x (x - 1) (x - s) = q s · y (y - 1) (y - t)` is birational, by explicit maps
   in both directions, to `27 · q s · q t · (P² - μ² - 1) = μ · (4 X³ - 12 · g s · g t · X
   + 2 · h s · h t)`, hence carries an involution covering `μ ↦ μ⁻¹`.
2. `curves_to_surface` (`Domination`): an explicit rational map `C_s × C_t ⇢ X_{s,t}`.  It is
   the composite of the quotient by the diagonal action of the fifth roots of unity (coordinates
   `x₁`, `x₂`, `z = y₂ / y₁`, so that `μ = z⁵`) and the quotient by the lift `z ↦ z⁻¹` of the
   involution of 1.
3. `exists_curve_points` (`Domination`): over an algebraically closed field the map of 2 is onto
   the regular locus of `X_{s,t}`, which is non-empty (`regular_surface_point`); so the map is
   dominant.

## Relation to earlier work

With `v = q² - 2` the surface `X_{s,t}` is the quotient by `(q, y) ↦ (-q, -y)` of a surface
`y² = x³ - 3 x + b · D₁₀ q + c`.  That family and this quotient appear in unrefereed online papers
(rStation, Hodge conjecture, papers 65, 106 and 111, 2026), dominated there by products of other
curves.  The modules below add a second dominating product and machine-checked explicit maps;
see the README.

## References

* B. Moonen, *Special subvarieties arising from families of cyclic covers of the projective
  line*, Doc. Math. 15 (2010), 793–819 (Table 1, the entry `m = 5`, `a = (1, 3, 3, 3)`).
* J. de Jong, R. Noot, *Jacobians with complex multiplication*, in: Arithmetic algebraic
  geometry (Texel, 1989), Progr. Math. 89 (1991), 177–192.
* K. Paranjape, *Abelian varieties associated to certain K3 surfaces*, Compositio Math. 68
  (1988), 11–22 (the prototype of a family of K3 surfaces dominated by products of curves).
-/
