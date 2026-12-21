module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Cohen–Lenstra heuristics for imaginary quadratic class groups

For an odd prime `p` and a finite abelian `p`-group `G`, Cohen and Lenstra (1984) conjectured
that among imaginary quadratic fields `K_d = ℚ(√d)` (`d < 0` squarefree) ordered by absolute
field discriminant `|disc(K_d)| ≤ X`, the proportion of fields whose `p`-Sylow ideal class-group
subgroup `Cl(𝓞_{K_d})[p^∞]` is isomorphic to `G` converges as `X → ∞` to

`w_{p, 0}(G) = (∏'_{k ≥ 1} (1 - p^{-k})) / |Aut(G)|`.

This module states the target definitions and conjecture purely in standard Mathlib types using
`QuadraticAlgebra ℚ (d : ℚ) 0`, `NumberField.discr`, `NumberField.RingOfIntegers`, `ClassGroup`,
and `Sylow p`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

open Filter Topology

/-- The quadratic `ℚ`-algebra `ℚ(√d) = QuadraticAlgebra ℚ (d : ℚ) 0` attached to an integer
radicand `d`. -/
abbrev ImagQuadField (d : ℤ) : Type :=
  QuadraticAlgebra ℚ (d : ℚ) 0

/-- For `d < 0`, `X^2 - d` has no rational roots, equipping `ImagQuadField d` with its canonical
Mathlib `Field` structure. -/
theorem imagQuadField_fact {d : ℤ} (hd : d < 0) :
    Fact (∀ r : ℚ, r ^ 2 ≠ (d : ℚ) + 0 * r) :=
  ⟨fun r hr => by
    have hsq : (0 : ℚ) ≤ r ^ 2 := sq_nonneg r
    have hneg : (d : ℚ) < 0 := Int.cast_lt_zero.mpr hd
    linarith⟩

/-- Canonical `NumberField` structure on `ImagQuadField d` for `d < 0`. -/
theorem imagQuadField_numberField {d : ℤ} (hd : d < 0) :
    let _ := imagQuadField_fact hd
    NumberField (ImagQuadField d) := by
  let _ := imagQuadField_fact hd
  exact
    { to_charZero := inferInstance
      to_finiteDimensional := Module.Finite.of_basis (QuadraticAlgebra.basis (d : ℚ) (0 : ℚ)) }

/-- Absolute field discriminant `|disc(ℚ(√d))|` of `ImagQuadField d` for `d < 0`, defined via
Mathlib's canonical `NumberField.discr` (and `0` for `d ≥ 0`). -/
noncomputable def imagQuadAbsDiscr (d : ℤ) : ℕ :=
  if hd : d < 0 then
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    (NumberField.discr (ImagQuadField d)).natAbs
  else 0

open scoped Classical in
/-- Negative squarefree radicands `d < 0` whose imaginary quadratic field `ℚ(√d)` has absolute
field discriminant `|disc(ℚ(√d))| ≤ X`. Since `|d| ≤ |disc(ℚ(√d))|` for all squarefree `d < 0`,
every such radicand lies in `[-X, -1]`. -/
noncomputable def imagQuadRadicands (X : ℕ) : Finset ℤ :=
  (Finset.Icc (-(X : ℤ)) (-1)).filter fun d => Squarefree d ∧ imagQuadAbsDiscr d ≤ X

/-- Predicate that `d < 0` is squarefree and the `p`-Sylow subgroup of the ideal class group
`ClassGroup (𝓞 (ℚ(√d)))` is isomorphic to `G`. -/
def HasPSylowClassGroupIso (p : ℕ) (G : Type) [CommGroup G] (d : ℤ) : Prop :=
  ∃ hd : d < 0, Squarefree d ∧
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    ∃ P : Sylow p (ClassGroup (NumberField.RingOfIntegers (ImagQuadField d))),
      Nonempty (P ≃* G)

/-- The Euler product factor `η_p = ∏_{k ≥ 1} (1 - p^{-k})` in the unit-rank-zero Cohen–Lenstra
measure. -/
noncomputable def cohenLenstraEulerFactor (p : ℕ) : ℝ :=
  ∏' k : ℕ, (1 - (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))

open scoped Classical in
/-- The unit-rank-zero Cohen–Lenstra probability weight
`w_{p, 0}(G) = (∏_{k ≥ 1} (1 - p^{-k})) / |Aut(G)|` on a finite abelian group `G`. -/
noncomputable def cohenLenstraWeight (p : ℕ) (G : Type) [CommGroup G] [Fintype G] : ℝ :=
  cohenLenstraEulerFactor p / (Fintype.card (G ≃* G) : ℝ)

open scoped Classical in
/-- Empirical proportion of imaginary quadratic fields `ℚ(√d)` with `|disc(ℚ(√d))| ≤ X` whose
`p`-Sylow ideal class-group subgroup is isomorphic to `G`. -/
noncomputable def imagQuadPSylowDensity (p : ℕ) (G : Type) [CommGroup G] (X : ℕ) : ℝ :=
  (((imagQuadRadicands X).filter (HasPSylowClassGroupIso p G)).card : ℝ) /
    ((imagQuadRadicands X).card : ℝ)

/-- **Cohen–Lenstra Conjecture for Imaginary Quadratic Class Groups** (Cohen–Lenstra 1984,
Example 5.9(i) and Section 9.I (C3); Cohen 1993, Conjecture 5.10.1(3)): for every odd prime `p`
and every finite abelian `p`-group `G`, the empirical density `imagQuadPSylowDensity p G X`
converges to `cohenLenstraWeight p G` as `X → ∞`. -/
def Conjecture : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
    ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup p G →
      Tendsto (imagQuadPSylowDensity p G) atTop (𝓝 (cohenLenstraWeight p G))

end TruthMines.CohenLenstraImaginaryQuadratic
