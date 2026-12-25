module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Non-Split `K₂ + A₃ + 2 A₁` Degree-Two Index-Two Log Del Pezzo Family and Batyrev–Tschinkel Constant

For any non-square integer `d : ℤ` (`¬ IsSquare d`), let `S_d ⊂ ℙ_ℚ(1, 1, 1, 2)` be the normal
projective surface of weighted degree `4` defined in weighted homogeneous coordinates
`[x₀ : x₁ : x₂ : x₃]` of weights `(1, 1, 1, 2)` by

`x₀ x₁ x₃ = (x₀² - d x₂²)²`.

This one-parameter family realizes non-split `ℚ`-forms of the singularity configuration
`K₂ + A₃ + 2 A₁` within the Alexeev–Nikulin / Kapustka–Kapustka classification of degree-two
(`K² = 2`), Cartier-index-two log del Pezzo surfaces (cf. G. Kapustka and M. Kapustka,
*Math. Z.* **261** (2009), 169–188; preprint `arXiv:math/0512527`, Theorem 1.1(b), Theorem 3.1,
Corollary 4.1, Remark 4.3, and Example 6.2; note that quartics through the weighted vertex of
`ℙ(1, 1, 1, 2)` have their unique index-two singularity at that vertex—yielding other
single-index-two configurations in `ℙ(1, 1, 1, 2)` outside this `K₂ + A₃ + 2 A₁` family—whereas
degree-two surfaces with two index-two singularities are realized as degree-`8` hypersurfaces in
`ℙ(1, 1, 4, 4)`).

Directly from local affine/orbifold charts of `ℙ(1, 1, 1, 2)` for any non-square integer `d`
(`¬ IsSquare d`, hence `d ≠ 0`; note that the geometric `ℚ̄`-singularity type `K₂ + A₃ + 2 A₁`
holds for every `d ≠ 0`, whereas when `d ≠ 0` is a rational square the two `A₁` points `[±√d : 0 : 1 : 0]`
are `ℚ`-rational and fixed individually by `Gal(ℚ̄/ℚ)` rather than Galois-conjugate):
* At the ambient `μ₂(-1, -1, -1)` orbifold vertex `[0 : 0 : 0 : 1]` (`x₃ = 1`), the
  `μ₂`-equivariant polynomial automorphism `(u₀, u₁, u₂) = (x₀, x₁ - x₀³ + 2 d x₀ x₂², x₂)`
  transforms `x₀ x₁ - (x₀² - d x₂²)² = 0` into `{u₀ u₁ = d² u₂⁴} / μ₂(-1, -1, -1)`, which over
  `ℚ̄` is the cyclic quotient `𝔸²_{(s, t)} / μ₈(1, 3)` via `(u₀, u₁, u₂) = (s⁴, d² t⁴, s t)`—an
  isolated non-du-Val index-two klt singularity of type `(1/8)(1, 3) = K₂` (`8/3 = 3 - 1/3`,
  resolved by two transverse `(-3)`-curves `C̃₀, C̃₁` of discrepancy `-1/2`);
* On the smooth ambient locus `(x₀, x₁, x₂) ≠ (0, 0, 0)`, vanishing of the gradient of
  `x₀ x₁ x₃ - (x₀² - d x₂²)²` yields only `[0 : 1 : 0 : 0]` (`x₁ = 1`:
  `x₀ (x₃ - x₀³ + 2 d x₀ x₂²) = d² x₂⁴`, a du Val `A₃` singularity) and `[±√d : 0 : 1 : 0]`
  (`x₂ = 1`, `u = x₀ ∓ √d`: `(±√d + u) x₁ x₃ = u² (u ± 2 √d)²`, which for `¬ IsSquare d` form a
  `Gal(ℚ(√d)/ℚ)`-conjugate pair of du Val `A₁` singularities);
* By weighted adjunction on the normal weighted-degree-`4` hypersurface `S_d ⊂ ℙ(1, 1, 1, 2)`,
  `-K_{S_d} = 𝒪_{S_d}(1 + 1 + 1 + 2 - 4) = 𝒪_{S_d}(1)` is `ℚ`-Cartier of index `2`,
  `-2 K_{S_d} = 𝒪_{S_d}(2)` is Cartier and very ample, and `K_{S_d}² = 4 / (1 · 1 · 1 · 2) = 2`.
  Any automorphism of `S_{d,ℂ}` preserves the unique `K₂` vertex, the unique `A₃` point, and the
  `2 A₁` pair, forcing `[x₀ : x₁ : x₂ : x₃] ↦ [x₀ : λ x₁ : x₂ : λ⁻¹ x₃]` (`λ ∈ 𝔾_m¹`) on the
  identity component, so `dim Aut⁰(S_{d,ℂ}) = 1 < 2` and `S_d` is non-toric.

Explicitly, for `¬ IsSquare d`, rational projection `[x₀ : x₁ : x₂ : x₃] ↦ [y₀ : y₁ : y₂] = [x₀ : x₁ : x₂]`
realizes `|-2 K_{S_d}|` on `ℙ²_ℚ` as the quartic system with base ideal `⟨y₀ y₁, (y₀² - d y₂²)²⟩`, whose
minimal resolution `π : S̃_d → S_d` is the `8`-fold blow-up `ρ : S̃_d → ℙ²_ℚ` along:
* the curvilinear length-`4` subscheme `⟨y₀, y₂⁴⟩` at `P₀ = [0 : 1 : 0]` (total transforms
  `E₁, E₂, E₃, E₄` of multiplicity `1` each in `π*(-2 K_{S_d})`, giving three `(-2)`-curves
  `E₁ - E₂, E₂ - E₃, E₃ - E₄` above `A₃` and the strict transform `C̃₁ = H - E₁ - E₂ - E₃ - E₄` of
  `{y₀ = 0}`, with `C̃₁² = 1 - 4 = -3`), and
* the `Gal(ℚ(√d)/ℚ)`-conjugate curvilinear length-`2` subschemes `⟨y₁, (y₀ ∓ √d y₂)²⟩` at
  `P_± = [±√d : 0 : 1]` (`ℚ`-rational orbit total transforms `F₁, F₂` with `F₁² = F₂² = -2`,
  giving the conjugate `(-2)`-pair `F₁ - F₂` above `2 A₁` and the strict transform
  `C̃₀ = H - F₁ - F₂` of `{y₁ = 0}`, with `C̃₀² = 1 - 2 - 2 = -3` and `C̃₀ · C̃₁ = 1`).

Thus `K_{S̃_d} = -3 H + E₁ + E₂ + E₃ + E₄ + F₁ + F₂` (`K_{S̃_d}² = 1`, `ρ(S̃_{d,ℚ̄}) = 9`,
`ρ(S̃_d) = 7`) and `π*(-2 K_{S_d}) = 4 H - E₁ - E₂ - E₃ - E₄ - F₁ - F₂` (`(-2 K_{S_d})² = 8`).
The very ample Cartier bundle `-2 K_{S_d} = 𝒪_{S_d}(2)` induces the closed embedding
`Ψ : ℙ_ℚ(1, 1, 1, 2) ↪ ℙ⁶_ℚ`,
`[x₀ : x₁ : x₂ : x₃] ↦ [x₀² : x₁² : x₂² : x₀ x₁ : x₀ x₂ : x₁ x₂ : x₃]`, and the anticanonical
Weil height `H_{-K_{S_d}}(P) = H_{ℙ⁶}(Ψ(P))^{1/2}`.

The five non-contracted `(-1)`-curves on `S̃_d` (`E₄`, the two components of `F₂`, and
`H - E₁ - F_{±,1}`) project to the five accumulating curves on `S_d`:
* `L₁ = {x₀ = 0, x₂ = 0}`: passes through `[0 : 0 : 0 : 1]` and maps via `Ψ` to a line in `ℙ⁶_ℚ`
  of `(-2 K_{S_d})`-degree `1` (`deg(-K_{S_d}|_{L₁}) = 1 / 2`, Fujita invariant
  `𝔞(L₁, -K_{S_d}) = 4`, containing `≍ B⁴` `ℚ`-rational points of height `≤ B`),
* `L₂ ∪ L₃ = {x₁ = 0, x₀² - d x₂² = 0}`: conjugate curves through `[0 : 0 : 0 : 1]` of
  `(-2 K_{S_d})`-degree `1` each (`deg(-K_{S_d}|_{L_{2,3}}) = 1 / 2`, Fujita invariant `4`), and
* `L₄ ∪ L₅ = {x₃ = 0, x₀² - d x₂² = 0}`: conjugate conics avoiding `[0 : 0 : 0 : 1]` of
  `(-2 K_{S_d})`-degree `2` each (`deg(-K_{S_d}|_{L_{4,5}}) = 1`, Fujita invariant `2`).

Because `K_{S̃_d} - π* K_{S_d} = -H + (1/2)(E₁ + E₂ + E₃ + E₄ + F₁ + F₂) = -(1/2)(C̃₀ + C̃₁)` is
non-crepant, the Batyrev–Manin (*Math. Ann.* **286** (1990), Conjecture C') and Batyrev–Tschinkel
(*Astérisque* **251** (1998), 299–340, `arXiv:alg-geom/9712002`, §§3.3–3.4) invariants on
`U_d = S_d \ ⋃_{i=1}^5 L_i` are `𝔞(S_d, -K_{S_d}) = 3 / 2` and `𝔟(ℚ, S_d, -K_{S_d}) = 1`: the
rigid adjoint divisor
`L = (3/2) π*(-K_{S_d}) + K_{S̃_d} = (1/4)(E₁ + E₂ + E₃ + E₄ + F₁ + F₂) = (1/4)(E₁ - E₂) + (2/4)(E₂ - E₃) + (3/4)(E₃ - E₄) + E₄ + (1/4)(F₁ - F₂) + (2/4) F₂`
(`L² = -1/2 < 0`, Iitaka dimension `κ(L) = 0`) has strictly positive coefficients on all six
generators `{E₁ - E₂, E₂ - E₃, E₃ - E₄, E₄, F₁ - F₂, F₂}` of the `6`-dimensional simplicial face
`H^⊥ ∩ Eff(S̃_d) ⊂ Pic(S̃_d)_ℝ ≅ ℝ⁷` (codimension `𝔟 = 1`), contracting `supp(L)` to `ℙ²_ℚ` with
projected polarization `D := ρ_* π*(-K_{S_d}) = 2 H` (equivalently `ρ_* π*(-2 K_{S_d}) = 4 H`,
`𝔞 D = 3 H = -K_{ℙ²}`). Under height rescaling `H_D = H_H² = H_{-K_{ℙ²}}^{2/3}` on `Y = ℙ²_ℚ`,
`N_{Y, D}(B) = N_{Y, -K_Y}(B^{3/2})`, and by degree-`-1` homogeneity `𝒳(c L) = c⁻¹ 𝒳(L)` of the
effective-cone function on `Λ_eff(ℙ²) = ℝ_{≥0} H`, `γ(ℙ²) = 𝒳(-K_{ℙ²}) = 𝒳(𝔞 D) = 1 / 3`
(Batyrev–Tschinkel Definition 2.3.16) already incorporates the division `𝒳(D) / 𝔞 = (1 / 2) / (3 / 2) = 1 / 3`
(equivalently `𝒳(4 H) / 𝔞(S_d, -2 K_{S_d}) = (1 / 4) / (3 / 4) = 1 / 3`, matching the radial cone
factor `∫₀^1 r² dr = 1 / 3` in `volume_realConePos_eq` and Schanuel's `4 / ζ(3) = (1 / 3) · (12 / ζ(3))`
on `(ℙ²_ℚ, 2 H)` itself; dividing `γ(ℙ²) = 1 / 3` by `𝔞 = 3 / 2` a second time as written in
Batyrev–Tschinkel §3.4 Step 4 would apply `𝔞⁻¹` twice and give `2 / 9` instead of `1 / 3`), together
with local `Pic(ℙ²_ℚ)` convergence factors `λ_p = 1 - p⁻¹`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter MeasureTheory
open scoped Topology Classical

noncomputable section

namespace TruthMines.Results.DegreeTwoIndexTwoManin

/-- Nonzero rational `4`-tuples `(x₀, x₁, x₂, x₃) ∈ ℚ⁴ \ {0}` before weighted `𝔾_m(ℚ)`-quotienting. -/
abbrev P1112Coord : Type :=
  { x : ℚ × ℚ × ℚ × ℚ // x ≠ (0, 0, 0, 0) }

/-- Weighted `𝔾_m(ℚ)`-equivalence relation of weights `(1, 1, 1, 2)`:
`(x₀, x₁, x₂, x₃) ~ (c x₀, c x₁, c x₂, c² x₃)` for `c ∈ ℚˣ`. -/
def P1112Rel (x y : P1112Coord) : Prop :=
  ∃ c : ℚˣ,
    y.1.1 = (c : ℚ) * x.1.1 ∧
    y.1.2.1 = (c : ℚ) * x.1.2.1 ∧
    y.1.2.2.1 = (c : ℚ) * x.1.2.2.1 ∧
    y.1.2.2.2 = (c : ℚ) ^ 2 * x.1.2.2.2

lemma p1112Rel_refl (x : P1112Coord) : P1112Rel x x :=
  ⟨1, by simp, by simp, by simp, by simp⟩

lemma p1112Rel_symm {x y : P1112Coord} (h : P1112Rel x y) : P1112Rel y x := by
  rcases h with ⟨c, h0, h1, h2, h3⟩
  have hc : (c : ℚ) ≠ 0 := Units.ne_zero c
  refine ⟨c⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [h0, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ hc]
  · rw [h1, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ hc]
  · rw [h2, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ hc]
  · rw [h3, Units.val_inv_eq_inv_val, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hc)]

lemma p1112Rel_trans {x y z : P1112Coord}
    (hxy : P1112Rel x y) (hyz : P1112Rel y z) : P1112Rel x z := by
  rcases hxy with ⟨c₁, hx0, hx1, hx2, hx3⟩
  rcases hyz with ⟨c₂, hy0, hy1, hy2, hy3⟩
  refine ⟨c₂ * c₁, ?_, ?_, ?_, ?_⟩
  · rw [hy0, hx0, Units.val_mul, mul_assoc]
  · rw [hy1, hx1, Units.val_mul, mul_assoc]
  · rw [hy2, hx2, Units.val_mul, mul_assoc]
  · rw [hy3, hx3, Units.val_mul]; ring

/-- Setoid of rational `𝔾_m(ℚ)`-orbits of weights `(1, 1, 1, 2)` on `ℚ⁴ \ {0}`. -/
def p1112Setoid : Setoid P1112Coord where
  r := P1112Rel
  iseqv := ⟨p1112Rel_refl, p1112Rel_symm, p1112Rel_trans⟩

/-- Rational `𝔾_m(ℚ)`-orbit quotient `(ℚ⁴ \ {0}) / ℚˣ` of weights `(1, 1, 1, 2)`.
At the index-`2` vertex `(0, 0, 0, x₃)` (`x₀ = x₁ = x₂ = 0`), non-square scalings `x₃ ↦ a x₃`
define distinct `ℚˣ`-orbits above the single coarse geometric point `[0 : 0 : 0 : 1] ∈ L₁`;
on `{x₀ ≠ 0} ∪ {x₁ ≠ 0} ∪ {x₂ ≠ 0}`—and in particular on the counted open complement
`U_d(ℚ) ⊂ {x₀ ≠ 0}` away from `L₁` (`Torsor.lean`)—`P1112` stands in exact `1`-to-`1` bijection
with coarse scheme-theoretic `ℚ`-rational points of `ℙ_ℚ(1, 1, 1, 2)`. -/
def P1112 : Type :=
  Quotient p1112Setoid

/-- Weighted degree-`4` defining equation `x₀ x₁ x₃ = (x₀² - d x₂²)²` of `S_d ⊂ ℙ_ℚ(1, 1, 1, 2)`
on nonzero coordinate representatives. -/
def OnSurfaceCoord (d : ℤ) (x : P1112Coord) : Prop :=
  x.1.1 * x.1.2.1 * x.1.2.2.2 = (x.1.1 ^ 2 - (d : ℚ) * x.1.2.2.1 ^ 2) ^ 2

lemma onSurfaceCoord_congr (d : ℤ) {x y : P1112Coord} (h : P1112Rel x y) :
    OnSurfaceCoord d x ↔ OnSurfaceCoord d y := by
  rcases h with ⟨c, h0, h1, h2, h3⟩
  have hc4 : (c : ℚ) ^ 4 ≠ 0 := pow_ne_zero 4 (Units.ne_zero c)
  unfold OnSurfaceCoord
  rw [h0, h1, h2, h3]
  constructor
  · intro hsurf
    calc ((c : ℚ) * x.1.1) * ((c : ℚ) * x.1.2.1) * ((c : ℚ) ^ 2 * x.1.2.2.2)
        = (c : ℚ) ^ 4 * (x.1.1 * x.1.2.1 * x.1.2.2.2) := by ring
      _ = (c : ℚ) ^ 4 * (x.1.1 ^ 2 - (d : ℚ) * x.1.2.2.1 ^ 2) ^ 2 := by rw [hsurf]
      _ = (((c : ℚ) * x.1.1) ^ 2 - (d : ℚ) * ((c : ℚ) * x.1.2.2.1) ^ 2) ^ 2 := by ring
  · intro hsurf
    apply mul_left_cancel₀ hc4
    calc (c : ℚ) ^ 4 * (x.1.1 * x.1.2.1 * x.1.2.2.2)
        = ((c : ℚ) * x.1.1) * ((c : ℚ) * x.1.2.1) * ((c : ℚ) ^ 2 * x.1.2.2.2) := by ring
      _ = (((c : ℚ) * x.1.1) ^ 2 - (d : ℚ) * ((c : ℚ) * x.1.2.2.1) ^ 2) ^ 2 := hsurf
      _ = (c : ℚ) ^ 4 * (x.1.1 ^ 2 - (d : ℚ) * x.1.2.2.1 ^ 2) ^ 2 := by ring

/-- Membership of `P ∈ ℙ_ℚ(1, 1, 1, 2)` in the surface `S_d : x₀ x₁ x₃ = (x₀² - d x₂²)²`. -/
def OnSurface (d : ℤ) : P1112 → Prop :=
  Quotient.lift (OnSurfaceCoord d) (fun _ _ h => propext (onSurfaceCoord_congr d h))

/-- Open complement `U_d = S_d \ (L₁ ∪ L₂ ∪ L₃ ∪ L₄ ∪ L₅)` of all five geometric `(-1)`-curves
(`L₁ = {x₀ = x₂ = 0}`, `L₂ ∪ L₃ = {x₁ = 0, x₀² - d x₂² = 0}`, and
`L₄ ∪ L₅ = {x₃ = 0, x₀² - d x₂² = 0}`) on coordinate representatives. -/
def OffExceptionalCoord (d : ℤ) (x : P1112Coord) : Prop :=
  ¬ (x.1.1 = 0 ∧ x.1.2.2.1 = 0) ∧
  ¬ (x.1.2.1 = 0 ∧ x.1.1 ^ 2 - (d : ℚ) * x.1.2.2.1 ^ 2 = 0) ∧
  ¬ (x.1.2.2.2 = 0 ∧ x.1.1 ^ 2 - (d : ℚ) * x.1.2.2.1 ^ 2 = 0)

lemma offExceptionalCoord_congr (d : ℤ) {x y : P1112Coord} (h : P1112Rel x y) :
    OffExceptionalCoord d x ↔ OffExceptionalCoord d y := by
  rcases h with ⟨c, h0, h1, h2, h3⟩
  have hc : (c : ℚ) ≠ 0 := Units.ne_zero c
  have hc2 : (c : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hnorm : ((c : ℚ) * x.1.1) ^ 2 - (d : ℚ) * ((c : ℚ) * x.1.2.2.1) ^ 2 = 0 ↔
      x.1.1 ^ 2 - (d : ℚ) * x.1.2.2.1 ^ 2 = 0 := by
    have hfac : ((c : ℚ) * x.1.1) ^ 2 - (d : ℚ) * ((c : ℚ) * x.1.2.2.1) ^ 2 =
        (c : ℚ) ^ 2 * (x.1.1 ^ 2 - (d : ℚ) * x.1.2.2.1 ^ 2) := by ring
    rw [hfac, mul_eq_zero, or_iff_right hc2]
  unfold OffExceptionalCoord
  rw [h0, h1, h2, h3, mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero,
    or_iff_right hc, or_iff_right hc, or_iff_right hc, or_iff_right hc2, hnorm]

/-- Open-complement predicate `P ∈ U_d(ℚ) = (S_d \ ⋃_{i=1}^5 L_i)(ℚ)` on `ℙ_ℚ(1, 1, 1, 2)`. -/
def OffExceptionalLines (d : ℤ) : P1112 → Prop :=
  Quotient.lift (OffExceptionalCoord d) (fun _ _ h => propext (offExceptionalCoord_congr d h))

/-! ### Very Ample `-2K` Embedding `Ψ : ℙ_ℚ(1, 1, 1, 2) ↪ ℙ⁶_ℚ` and Anticanonical Height -/

/-- Weighted degree-`2` Veronese embedding `Ψ : ℙ_ℚ(1, 1, 1, 2) ↪ ℙ⁶_ℚ` attached to the Cartier
very ample bundle `-2 K_{S_d} = 𝒪_{S_d}(2)` (cf. Kapustka and Kapustka, `arXiv:math/0512527`,
Corollary 4.1):
`[x₀ : x₁ : x₂ : x₃] ↦ [x₀² : x₁² : x₂² : x₀ x₁ : x₀ x₂ : x₁ x₂ : x₃]`. -/
def veronese2K (x : P1112Coord) : Fin 7 → ℚ
  | 0 => x.1.1 ^ 2
  | 1 => x.1.2.1 ^ 2
  | 2 => x.1.2.2.1 ^ 2
  | 3 => x.1.1 * x.1.2.1
  | 4 => x.1.1 * x.1.2.2.1
  | 5 => x.1.2.1 * x.1.2.2.1
  | 6 => x.1.2.2.2

/-- Least common multiple of denominators of a rational `7`-tuple `v : Fin 7 → ℚ`. -/
def projClearDen (v : Fin 7 → ℚ) : ℕ :=
  Finset.univ.lcm fun i : Fin 7 => (v i).den

/-- Absolute value of the `i`-th integer coordinate obtained by clearing denominators of `v` via
`projClearDen v`. -/
def projClearedCoord (v : Fin 7 → ℚ) (i : Fin 7) : ℕ :=
  ((v i).num * ((projClearDen v / (v i).den : ℕ) : ℤ)).natAbs

/-- Standard `ℓ_∞` projective Weil height `H_{ℙ⁶}([v₀ : … : v₆])` on `ℚ⁷`: after clearing
denominators and dividing by the greatest common divisor of all seven coordinates, returns
`max_i |n_i| / gcd_i |n_i|`. -/
def projHeight7 (v : Fin 7 → ℚ) : ℕ :=
  (Finset.univ.sup (projClearedCoord v)) / (Finset.univ.gcd (projClearedCoord v))

lemma finset_sup_mul_left (a : ℕ) (s : Finset (Fin 7)) (f : Fin 7 → ℕ) :
    s.sup (fun i => a * f i) = a * s.sup f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sup_insert, ih]
    exact Nat.mul_max_mul_left a (f j) (s.sup f)

lemma finset_gcd_mul_left (a : ℕ) (s : Finset (Fin 7)) (f : Fin 7 → ℕ) :
    s.gcd (fun i => a * f i) = a * s.gcd f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.gcd_insert, ih]
    exact Nat.gcd_mul_left a (f j) (s.gcd f)

lemma finset_gcd_dvd_sup (s : Finset (Fin 7)) (f : Fin 7 → ℕ) :
    s.gcd f ∣ s.sup f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.gcd_insert, Finset.sup_insert]
    change Nat.gcd (f j) (s.gcd f) ∣ max (f j) (s.sup f)
    rcases max_choice (f j) (s.sup f) with hmax | hmax <;> rw [hmax]
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans ih

lemma projClearDen_pos (v : Fin 7 → ℚ) : 0 < projClearDen v := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [projClearDen, Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨i, _, hi⟩
  exact (v i).den_nz hi

lemma projClearDen_mul_eq (v : Fin 7 → ℚ) (i : Fin 7) :
    (projClearDen v : ℚ) * v i = (((v i).num * ((projClearDen v / (v i).den : ℕ) : ℤ) : ℤ) : ℚ) := by
  set q : ℕ := projClearDen v / (v i).den
  have hdvd : (v i).den ∣ projClearDen v := Finset.dvd_lcm (Finset.mem_univ i)
  have hmul : (projClearDen v : ℚ) = ((v i).den : ℚ) * (q : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hden_ne : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_nz
  calc (projClearDen v : ℚ) * v i
      = ((v i).den : ℚ) * (q : ℚ) * (((v i).num : ℚ) / ((v i).den : ℚ)) := by
          rw [hmul, Rat.num_div_den (v i)]
    _ = ((v i).num : ℚ) * (q : ℚ) := by field_simp [hden_ne]
    _ = (((v i).num * (q : ℤ) : ℤ) : ℚ) := by norm_cast

/-- Projective `ℓ_∞` Weil height on `ℙ⁶(ℚ)` is invariant under uniform scaling by `c ∈ ℚˣ`. -/
theorem projHeight7_smul (c : ℚˣ) (v : Fin 7 → ℚ) :
    projHeight7 (fun i => (c : ℚ) * v i) = projHeight7 v := by
  set v' : Fin 7 → ℚ := fun i => (c : ℚ) * v i
  set D : ℕ := projClearDen v
  set D' : ℕ := projClearDen v'
  have hD_pos : 0 < D := projClearDen_pos v
  have hD'_pos : 0 < D' := projClearDen_pos v'
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hD'_ne : (D' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_pos.ne'
  set r : ℚ := ((D' : ℚ) * (c : ℚ)) / (D : ℚ)
  have hr_ne : r ≠ 0 := div_ne_zero (mul_ne_zero hD'_ne (Units.ne_zero c)) hD_ne
  have hr_num_pos : 0 < r.num.natAbs :=
    Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hr_ne)
  have hr_den_pos : 0 < r.den := r.den_pos
  have hcoord : ∀ i : Fin 7,
      r.den * projClearedCoord v' i = r.num.natAbs * projClearedCoord v i := by
    intro i
    have hq : (((r.den : ℤ) * ((v' i).num * ((D' / (v' i).den : ℕ) : ℤ)) : ℤ) : ℚ) =
        ((r.num * ((v i).num * ((D / (v i).den : ℕ) : ℤ)) : ℤ) : ℚ) := by
      have h1 : ((D' : ℚ) * v' i) = r * ((D : ℚ) * v i) := by
        dsimp [r, v']
        field_simp [hD_ne]
      rw [projClearDen_mul_eq v' i, projClearDen_mul_eq v i, ← Rat.num_div_den r] at h1
      set a' : ℤ := (v' i).num * ((D' / (v' i).den : ℕ) : ℤ)
      set a : ℤ := (v i).num * ((D / (v i).den : ℕ) : ℤ)
      change (a' : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * (a : ℚ) at h1
      have hrden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have h2 : (r.den : ℚ) * (a' : ℚ) = (r.num : ℚ) * (a : ℚ) := by
        field_simp [hrden_ne] at h1
        linarith
      exact_mod_cast h2
    have hint : (r.den : ℤ) * ((v' i).num * ((D' / (v' i).den : ℕ) : ℤ)) =
        r.num * ((v i).num * ((D / (v i).den : ℕ) : ℤ)) := Int.cast_injective hq
    have habs := congrArg Int.natAbs hint
    simpa [projClearedCoord, D, D', Int.natAbs_mul, Int.natAbs_natCast] using habs
  set M : ℕ := Finset.univ.sup (projClearedCoord v)
  set g : ℕ := Finset.univ.gcd (projClearedCoord v)
  set M' : ℕ := Finset.univ.sup (projClearedCoord v')
  set g' : ℕ := Finset.univ.gcd (projClearedCoord v')
  have hM_eq : r.den * M' = r.num.natAbs * M := by
    calc r.den * M'
        = Finset.univ.sup (fun i => r.den * projClearedCoord v' i) :=
          (finset_sup_mul_left r.den Finset.univ (projClearedCoord v')).symm
      _ = Finset.univ.sup (fun i => r.num.natAbs * projClearedCoord v i) := by
          simp only [hcoord]
      _ = r.num.natAbs * M :=
          finset_sup_mul_left r.num.natAbs Finset.univ (projClearedCoord v)
  have hg_eq : r.den * g' = r.num.natAbs * g := by
    calc r.den * g'
        = Finset.univ.gcd (fun i => r.den * projClearedCoord v' i) :=
          (finset_gcd_mul_left r.den Finset.univ (projClearedCoord v')).symm
      _ = Finset.univ.gcd (fun i => r.num.natAbs * projClearedCoord v i) := by
          simp only [hcoord]
      _ = r.num.natAbs * g :=
          finset_gcd_mul_left r.num.natAbs Finset.univ (projClearedCoord v)
  unfold projHeight7
  change M' / g' = M / g
  rcases Nat.eq_zero_or_pos g with hg0 | hg_pos
  · have hg'0 : g' = 0 := by
      rw [hg0, mul_zero] at hg_eq
      exact (Nat.mul_eq_zero.mp hg_eq).resolve_left hr_den_pos.ne'
    simp [hg0, hg'0]
  · have hrg_pos : 0 < r.den * g' := by
      rw [hg_eq]
      exact Nat.mul_pos hr_num_pos hg_pos
    have hdvd : g ∣ M := finset_gcd_dvd_sup Finset.univ (projClearedCoord v)
    have hdvd' : g' ∣ M' := finset_gcd_dvd_sup Finset.univ (projClearedCoord v')
    apply Nat.eq_of_mul_eq_mul_left hrg_pos
    calc (r.den * g') * (M' / g')
        = r.den * (g' * (M' / g')) := by ring
      _ = r.den * M' := by rw [Nat.mul_div_cancel' hdvd']
      _ = r.num.natAbs * M := hM_eq
      _ = r.num.natAbs * (g * (M / g)) := by rw [Nat.mul_div_cancel' hdvd]
      _ = (r.num.natAbs * g) * (M / g) := by ring
      _ = (r.den * g') * (M / g) := by rw [hg_eq]

lemma projHeight7_veronese2K_congr {x y : P1112Coord} (h : P1112Rel x y) :
    projHeight7 (veronese2K x) = projHeight7 (veronese2K y) := by
  rcases h with ⟨c, h0, h1, h2, h3⟩
  have hscale : veronese2K y = fun i => ((c ^ 2 : ℚˣ) : ℚ) * veronese2K x i := by
    funext i
    fin_cases i <;> simp [veronese2K, h0, h1, h2, h3] <;> ring
  rw [hscale]
  exact (projHeight7_smul (c ^ 2) (veronese2K x)).symm

/-- Squared anticanonical Weil height `H_{-2K_{S_d}}(P) = H_{ℙ⁶}(Ψ(P)) ∈ ℕ` on `ℙ_ℚ(1, 1, 1, 2)`. -/
def heightTwoK : P1112 → ℕ :=
  Quotient.lift (fun x => projHeight7 (veronese2K x)) (fun _ _ h => projHeight7_veronese2K_congr h)

/-- Anticanonical Weil height `H_{-K_{S_d}}(P) = H_{ℙ⁶}(Ψ(P))^{1/2}` on `S_d ⊂ ℙ_ℚ(1, 1, 1, 2)`
induced by the very ample Cartier `-2 K_{S_d}` embedding `Ψ : ℙ_ℚ(1, 1, 1, 2) ↪ ℙ⁶_ℚ`. -/
def anticanonicalHeight (P : P1112) : ℝ :=
  Real.sqrt (heightTwoK P : ℝ)

/-- The set of `ℚ`-rational points `P ∈ U_d(ℚ) = (S_d \ ⋃_{i=1}^5 L_i)(ℚ)` of anticanonical
Weil height `H_{-K_{S_d}}(P) ≤ B`. -/
def rationalPointsBoundedHeight (d : ℤ) (B : ℝ) : Set P1112 :=
  { P : P1112 | OnSurface d P ∧ OffExceptionalLines d P ∧ anticanonicalHeight P ≤ B }

/-! ### Batyrev–Tschinkel Leading Constant `c(S_d)` -/

/-- Effective-cone constant `α = 1 / 3` attached to the rigid contraction `ρ : S̃_d → ℙ²_ℚ` of the
adjoint face `H^⊥ ⊂ Eff(S̃_d)` (`𝔞(S_d, -K_{S_d}) = 3 / 2`, `𝔟(ℚ, S_d, -K_{S_d}) = 1`), derived
directly from height rescaling on `Y = ℙ²_ℚ` with projected polarization `D := ρ_* π*(-K_{S_d}) = 2 H`
(`𝔞 D = 3 H = -K_{ℙ²}`, `H_D = H_H² = H_{-K_{ℙ²}}^{2/3}`, so `N_{Y, D}(B) = N_{Y, -K_Y}(B^{3/2})`):
by degree-`-1` homogeneity `𝒳(c L) = c⁻¹ 𝒳(L)` on `Λ_eff(ℙ²) = ℝ_{≥0} H`,
`α = 𝒳(D) / 𝔞 = (1 / 2) / (3 / 2) = 𝒳(𝔞 D) = 𝒳(-K_{ℙ²}) = 1 / 3` (equivalently `(1 / 4) / (3 / 4) = 1 / 3`
for `-2 K_{S_d}` and `4 H`, matching the radial cone factor `∫₀^1 r² dr = 1 / 3` in
`volume_realConePos_eq` and Schanuel's `(1 / 3) · (12 / ζ(3)) B^{3/2} = (4 / ζ(3)) B^{3/2}` on
`(ℙ²_ℚ, 2 H)` itself). Note that Batyrev–Tschinkel (`arXiv:alg-geom/9712002`, Definition 2.3.16
and §3.4 Step 4) define `γ(Y) = 𝒳(-K_Y) = 1 / 3`—which already incorporates `𝔞⁻¹`—and divide by
`𝔞 = 3 / 2` a second time to write `2 / 9`; `alphaBT` and `batyrevTschinkelConstant` incorporate
this explicit height-rescaling correction. -/
def alphaBT : ℝ :=
  1 / 3

/-- Archimedean Batyrev–Tschinkel Tamagawa density `ω_∞(S_d)` on `S_d(ℝ)` with respect to the
`ℓ_∞` `-2 K_{S_d}` anticanonical metric `H_{ℙ⁶}(Ψ(·))^{1/2}`. The real birational chart
`(u₁, u₂) ↦ [1 : u₁ : u₂ : (1 - d u₂²)² / u₁]` maps the open dense full-Lebesgue-measure domain
`{(u₁, u₂) ∈ ℝ² | u₁ ≠ 0 ∧ 1 - d u₂² ≠ 0}` onto `U_d(ℝ)`; because its complement
`{u₁ = 0} ∪ {1 - d u₂² = 0}` has Lebesgue measure zero in `ℝ²`, the Tamagawa integral over `U_d(ℝ)`
equals `∫_{(u₁, u₂) ∈ ℝ²} max(|u₁| max(1, |u₁|, |u₂|)², (1 - d u₂²)²)^{-3/4} du₁ du₂`. -/
def omegaInfty (d : ℤ) : ℝ :=
  ∫ u : ℝ × ℝ,
    (max (|u.1| * (max (1 : ℝ) (max |u.1| |u.2|)) ^ 2)
      ((1 - (d : ℝ) * u.2 ^ 2) ^ 2)) ^ (-(3 : ℝ) / 4)

/-- Joint unimodularity (primitivity) in `(ℤ / mℤ)³`: `(x₀, x₁, x₂)` generates the unit ideal of
`ℤ / mℤ` (equivalently `gcd(m, x₀, x₁, x₂) = 1`). -/
def UnimodularMod3 (m : ℕ) (x : ZMod m × ZMod m × ZMod m) : Prop :=
  ∃ a : ZMod m × ZMod m × ZMod m, a.1 * x.1 + a.2.1 * x.2.1 + a.2.2 * x.2.2 = 1

/-- Finite set of primitive triples in `(ℤ / mℤ)³` (representing the compact `p`-adic shell
`ℤ_p³ \ p ℤ_p³` when `m = p^k`, `k ≥ 1`). -/
def unimodularTriples (m : ℕ) : Finset (ZMod m × ZMod m × ZMod m) :=
  if hm : m = 0 then ∅
  else
    letI : NeZero m := ⟨hm⟩
    Finset.univ.filter (UnimodularMod3 m)

/-- Truncated local anticanonical gcd factor `gcd(m, x₀ x₁, (x₀² - d x₂²)²)` on `(ℤ / mℤ)³`,
recording `max(|x₀ x₁|_p, |(x₀² - d x₂²)²|_p)⁻¹` modulo `m = p^k` on `ℤ_p³ \ p ℤ_p³`. -/
def localAnticanonicalGcd (d : ℤ) (m : ℕ) (x : ZMod m × ZMod m × ZMod m) : ℕ :=
  Nat.gcd m (Nat.gcd (x.1 * x.2.1).val ((x.1 ^ 2 - (d : ZMod m) * x.2.2 ^ 2) ^ 2).val)

/-- Non-archimedean Batyrev–Tschinkel Tamagawa density `ω_p(S_d)` on `S_d(ℚ_p)`, defined via
radial integration over the compact primitive shell `ℤ_p³ \ p ℤ_p³`:
`(1 - p⁻¹) ω_p(S_d) = ∫_{ℤ_p³ \ p ℤ_p³} max(|x₀ x₁|_p, |(x₀² - d x₂²)²|_p)^{-3/4} dx`,
evaluated as the `k → ∞` limit over primitive `(ℤ / p^k ℤ)³`-classes uniformly for all primes `p`
(including `p = 2` and all ramified primes `p ∣ d`). -/
def omegaAdic (d : ℤ) (p : ℕ) : ℝ :=
  limUnder atTop fun k : ℕ =>
    (1 - (p : ℝ)⁻¹)⁻¹ *
      ((∑ x ∈ unimodularTriples (p ^ k),
          (localAnticanonicalGcd d (p ^ k) x : ℝ) ^ ((3 : ℝ) / 4)) /
        (((p ^ k : ℕ) : ℝ) ^ 3))

/-- Global non-archimedean Tamagawa Euler product
`∏_p (1 - p⁻¹) ω_p(S_d) = lim_{N → ∞} ∏_{p ≤ N, p prime} (1 - p⁻¹) ω_p(S_d)`
with local `Pic(ℙ²_ℚ)` convergence factors `λ_p = 1 - p⁻¹` (`|(1 - p⁻¹) ω_p(S_d) - 1| ≤ 16 p^{-5/4}`
for all primes `p > 2 |d| + 2`, so the product converges absolutely). -/
def eulerProductAdic (d : ℤ) : ℝ :=
  limUnder atTop fun N : ℕ =>
    ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) * omegaAdic d p

/-- The Batyrev–Tschinkel leading constant
`c(S_d) = α · ω_∞(S_d) · ∏_p (1 - p⁻¹) ω_p(S_d)` (`α = 1 / 3`) for `U_d ⊂ S_d` with respect to
`anticanonicalHeight`. -/
def batyrevTschinkelConstant (d : ℤ) : ℝ :=
  alphaBT * omegaInfty d * eulerProductAdic d

/-- **Strict positivity of the Batyrev–Tschinkel Tamagawa constant** for every non-square
integer `d`. -/
def Claim.batyrevTschinkelConstant_pos : Prop :=
  ∀ {d : ℤ}, ¬ IsSquare d → 0 < batyrevTschinkelConstant d

/-- **Quantitative Manin–Batyrev–Tschinkel asymptotic with power-saving error `O_d(B^{3/2 - 1/800})`**. -/
def Claim.manin_batyrev_tschinkel_error : Prop :=
  ∀ {d : ℤ}, ¬ IsSquare d →
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      |((rationalPointsBoundedHeight d B).ncard : ℝ) -
          batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)| ≤
        C * B ^ ((3 : ℝ) / 2 - 1 / 800)

/-- **Batyrev–Manin–Tschinkel Conjecture for the non-split `K₂ + A₃ + 2 A₁` family `S_d ⊂ ℙ(1, 1, 1, 2)`**:
`#(U_d(ℚ)_{H ≤ B}) / B^{3/2} → batyrevTschinkelConstant d` as `B → ∞`. -/
def Claim.manin_batyrev_tschinkel_asymptotic : Prop :=
  ∀ {d : ℤ}, ¬ IsSquare d →
    Tendsto
      (fun B : ℝ =>
        ((rationalPointsBoundedHeight d B).ncard : ℝ) / B ^ ((3 : ℝ) / 2))
      atTop (𝓝 (batyrevTschinkelConstant d))

end TruthMines.Results.DegreeTwoIndexTwoManin
