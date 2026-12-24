module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Prime

/-!
# Strict Bidegree Positivity and Boundary Families for Smooth Fourfolds in `ℙ³_k × ℙ³_k`

In *On the Picard group of low-codimension subvarieties*, *Indiana University Mathematics Journal*
**58** (2009), no. 3, 1023–1050 (`arXiv:math/0511267v2`, Section 3, Theorem 3.1 and Remark 3.6),
Enrique Arrondo and Jorge Caravantes studied smooth `n`-dimensional closed subvarieties
`X ⊂ ℙ^{n-1} × ℙ^{n-1}` (`n ≥ 4`) whose natural projections `π₁, π₂ : X → ℙ^{n-1}` are both
surjective. Writing `a_i = (H₁^{n-i} H₂^i · X)` (`1 ≤ i ≤ n - 1`), the surface Hodge index /
Khovanskii–Teissier inequalities give

`a₁ / a₂ ≤ a₂ / a₃ ≤ … ≤ a_{n-2} / a_{n-1}` (`a_{i-1} a_{i+1} ≤ a_i²`),

and Arrondo and Caravantes conjectured in Remark 3.6 (p. 1037) that these inequalities are never
equalities (`a_{i-1} a_{i+1} < a_i²`).

Over an arbitrary field `k`, Steven Dale Cutkosky (*Teissier's problem on inequalities of nef
divisors over an arbitrary field*, `arXiv:1304.1218`, Theorem 6.13 and Remark 6.14, extending
Boucksom–Favre–Jonsson, *J. Algebraic Geom.* **18** (2009), Theorem D) proved that equality in the
Khovanskii–Teissier inequalities characterizes numerical proportionality *only* when both nef
divisors are big (`(H₁^d) > 0` and `(H₂^d) > 0`). On a fourfold `X ⊂ ℙ³_k × ℙ³_k`, both hyperplane
pullbacks satisfy `(H₁⁴)_X = (H₂⁴)_X = 0` (neither is big), and in positive characteristic `p > 0`
Hodge–Riemann positivity in codimension `2` is open (Grothendieck's Standard Conjecture `I²_num(X)`).

This module specifies four unconditional, characteristic-free geometric claims for `n = 4`
(`X ⊂ ℙ³_k × ℙ³_k` over any algebraically closed field `k` of arbitrary characteristic `p ≥ 0`):

1. **Absence of `3`-dimensional fibers (`Claim.smooth_fourfold_no_three_dimensional_fiber`)**:
   No smooth fourfold `X ⊂ ℙ³_k × ℙ³_k` with surjective projections onto both `ℙ³_k` factors
   contains a full `3`-dimensional vertical or horizontal fiber `{x} × ℙ³_k` or `ℙ³_k × {y}`.
2. **Strict Arrondo–Caravantes Bidegree Inequality in All Characteristics
   (`Claim.arrondo_caravantes_fourfold_strict_inequality`)**: Every smooth fourfold
   `X ⊂ ℙ³_k × ℙ³_k` over an algebraically closed field `k` (of arbitrary characteristic `p ≥ 0`)
   with surjective projections admits unique positive Snapper–Kleiman multidegrees
   `(α, β, γ) = (a₁, a₂, a₃)` governing its bigraded Hilbert polynomial
   `(α / 6) m³ n + (β / 4) m² n² + (γ / 6) m n³ + O((m + n)³)`, and satisfies `α * γ < β²`.
3. **Necessity of Smoothness (`Claim.singular_determinantal_fourfold_equality`)**: Over every
   algebraically closed field `k`, there exists an irreducible fourfold `Σ_{4,1} ⊂ ℙ³_k × ℙ³_k`
   with surjective projections that is smooth outside a single isolated singular point and has
   multidegrees `(α, β, γ) = (1, 1, 1)` attaining equality `α * γ = β² = 1`.
4. **Positive-Characteristic Frobenius Null-Correlation Boundary Family
   (`Claim.frobenius_null_correlation_boundary_family`)**: Over every algebraically closed field `k`
   of prime characteristic `p > 0` and for every `e : ℕ` (`q = p^e`), there exists a smooth
   fourfold `W_{4,q} ⊂ ℙ³_k × ℙ³_k` with surjective projections and multidegrees
   `(α, β, γ) = (2 q², 2 q, 1)`, attaining the codimension-`2` Hodge–Riemann boundary
   `β² = 2 α γ` across arbitrarily high Frobenius degrees.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SmoothFourfoldBidegreePositivity

open scoped Classical BigOperators

/-! ### Biprojective Coordinate Ring `k[x₀..x₃, y₀..y₃]` and Bihomogeneous Ideals -/

/-- Variable index type `Fin 4 ⊕ Fin 4` for `ℙ³_k × ℙ³_k`: `Sum.inl i` denotes `x_i` on the first
`ℙ³_k` factor and `Sum.inr j` denotes `y_j` on the second `ℙ³_k` factor. -/
abbrev BiprojVar : Type :=
  Fin 4 ⊕ Fin 4

/-- Polynomial ring `k[x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃]` of the affine bicone `𝔸⁴_k × 𝔸⁴_k`. -/
abbrev BiprojPoly (k : Type) [CommSemiring k] : Type :=
  MvPolynomial BiprojVar k

/-- Bidegree `(deg_x(s), deg_y(s)) : ℕ × ℕ` of a monomial exponent `s : BiprojVar →₀ ℕ`. -/
def bidegreeOf (s : BiprojVar →₀ ℕ) : ℕ × ℕ :=
  (∑ i : Fin 4, s (Sum.inl i), ∑ j : Fin 4, s (Sum.inr j))

/-- A polynomial `F ∈ k[x, y]` is bihomogeneous of bidegree `(d₁, d₂)` if every monomial with
nonzero coefficient in `F` has `x`-degree `d₁` and `y`-degree `d₂`. -/
def IsBihomogeneous {k : Type} [CommSemiring k] (d₁ d₂ : ℕ) (F : BiprojPoly k) : Prop :=
  ∀ s : BiprojVar →₀ ℕ, F.coeff s ≠ 0 → bidegreeOf s = (d₁, d₂)

/-- The `(d₁, d₂)`-bihomogeneous component of `F ∈ k[x, y]`. -/
def bihomogeneousComponent {k : Type} [CommSemiring k]
    (d₁ d₂ : ℕ) (F : BiprojPoly k) : BiprojPoly k :=
  ∑ s ∈ F.support.filter (fun s => bidegreeOf s = (d₁, d₂)),
    MvPolynomial.monomial s (F.coeff s)

/-- An ideal `I ◁ k[x, y]` is bihomogeneous if it is closed under extracting `(d₁, d₂)`-bihomogeneous
components for all `(d₁, d₂) ∈ ℕ × ℕ`. -/
def IsBihomogeneousIdeal {k : Type} [CommSemiring k] (I : Ideal (BiprojPoly k)) : Prop :=
  ∀ F ∈ I, ∀ d₁ d₂ : ℕ, bihomogeneousComponent d₁ d₂ F ∈ I

/-- First-factor irrelevant ideal `(x₀, x₁, x₂, x₃) ◁ k[x, y]`. -/
def irrelevantLeft (k : Type) [CommSemiring k] : Ideal (BiprojPoly k) :=
  Ideal.span (Set.range fun i : Fin 4 => (MvPolynomial.X (Sum.inl i) : BiprojPoly k))

/-- Second-factor irrelevant ideal `(y₀, y₁, y₂, y₃) ◁ k[x, y]`. -/
def irrelevantRight (k : Type) [CommSemiring k] : Ideal (BiprojPoly k) :=
  Ideal.span (Set.range fun j : Fin 4 => (MvPolynomial.X (Sum.inr j) : BiprojPoly k))

/-- Defining ideal of an integral (irreducible and reduced) closed subvariety `X ⊂ ℙ³_k × ℙ³_k`:
a bihomogeneous prime ideal containing neither factor's irrelevant ideal (hence automatically
saturated with respect to the biprojective irrelevant ideal). -/
def IsIntegralBiprojSubvarietyIdeal {k : Type} [CommRing k] (I : Ideal (BiprojPoly k)) : Prop :=
  IsBihomogeneousIdeal I ∧ I.IsPrime ∧ ¬ (irrelevantLeft k ≤ I) ∧ ¬ (irrelevantRight k ≤ I)

/-! ### Projective `3`-Space `ℙ³(k)`, Zero Loci, and Zariski Tangent Smoothness -/

/-- Nonzero `4`-tuples `v ∈ k⁴ \ {0}` representing homogeneous coordinates on `ℙ³(k)`. -/
abbrev HomogPoint4 (k : Type) [Zero k] : Type :=
  { v : Fin 4 → k // v ≠ 0 }

/-- Projective `kˣ`-scaling equivalence on `k⁴ \ {0}`. -/
def P3Rel {k : Type} [Field k] (u v : HomogPoint4 k) : Prop :=
  ∃ c : kˣ, ∀ i : Fin 4, v.1 i = (c : k) * u.1 i

/-- Setoid of projective `kˣ`-orbits on `k⁴ \ {0}`. -/
def p3Setoid (k : Type) [Field k] : Setoid (HomogPoint4 k) where
  r := P3Rel
  iseqv :=
    { refl := fun u => ⟨1, fun _ => by simp⟩
      symm := fun {u v} h => by
        rcases h with ⟨c, hc⟩
        refine ⟨c⁻¹, fun i => ?_⟩
        rw [hc i, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ (Units.ne_zero c)]
      trans := fun {u v w} huv hvw => by
        rcases huv with ⟨c₁, h₁⟩
        rcases hvw with ⟨c₂, h₂⟩
        refine ⟨c₂ * c₁, fun i => ?_⟩
        rw [h₂ i, h₁ i, Units.val_mul, mul_assoc] }

/-- Geometric points `ℙ³(k) = (k⁴ \ {0}) / kˣ`. -/
abbrev P3Point (k : Type) [Field k] : Type :=
  Quotient (p3Setoid k)

/-- Coordinate-level vanishing of all polynomials in `I` at `(x, y) ∈ (k⁴ \ {0}) × (k⁴ \ {0})`. -/
def InZeroLocusCoord {k : Type} [Field k]
    (I : Ideal (BiprojPoly k)) (x y : HomogPoint4 k) : Prop :=
  ∀ F ∈ I, MvPolynomial.eval (Sum.elim x.1 y.1) F = 0

/-- Projective-point membership `([x], [y]) ∈ V_+(I)(k) ⊆ ℙ³(k) × ℙ³(k)`. For a bihomogeneous ideal
`I`, coordinate vanishing is invariant under independent `kˣ × kˣ` rescaling; `InZeroLocus` states
that every homogeneous coordinate lift `(x, y)` of `(P, Q)` satisfies `InZeroLocusCoord I x y`. -/
def InZeroLocus {k : Type} [Field k]
    (I : Ideal (BiprojPoly k)) (P Q : P3Point k) : Prop :=
  ∀ x y : HomogPoint4 k,
    Quotient.mk (p3Setoid k) x = P →
    Quotient.mk (p3Setoid k) y = Q →
    InZeroLocusCoord I x y

/-- Surjectivity of both natural projections `π₁, π₂ : V_+(I)(k) → ℙ³(k)`. -/
def SurjectiveProjections {k : Type} [Field k] (I : Ideal (BiprojPoly k)) : Prop :=
  (∀ P : P3Point k, ∃ Q : P3Point k, InZeroLocus I P Q) ∧
  (∀ Q : P3Point k, ∃ P : P3Point k, InZeroLocus I P Q)

/-- Affine bicone Zariski tangent subspace `T^{cone}_{(x, y)}(I) ⊆ k⁸` cut out by the evaluated
Jacobian differentials of all `F ∈ I` at `(x, y)`. At any zero `(x, y)` of a bihomogeneous ideal
`I`, `T^{cone}_{(x, y)}(I)` contains the `2`-dimensional Euler radial span `k · (x, 0) ⊕ k · (0, y)`,
so a projective Zariski tangent space of dimension `4` corresponds to `finrank = 4 + 2 = 6`. -/
noncomputable def zariskiConeTangent {k : Type} [Field k]
    (I : Ideal (BiprojPoly k)) (x y : HomogPoint4 k) : Submodule k (BiprojVar → k) where
  carrier :=
    { w : BiprojVar → k |
      ∀ F ∈ I,
        ∑ v : BiprojVar,
          w v * MvPolynomial.eval (Sum.elim x.1 y.1) (MvPolynomial.pderiv v F) = 0 }
  zero_mem' := by
    intro F _
    simp
  add_mem' := by
    intro w₁ w₂ hw₁ hw₂ F hF
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hw₁ F hF, hw₂ F hF, add_zero]
  smul_mem' := by
    intro c w hw F hF
    have hsum :
        (∑ v : BiprojVar,
          (c • w) v * MvPolynomial.eval (Sum.elim x.1 y.1) (MvPolynomial.pderiv v F)) =
        c * ∑ v : BiprojVar,
          w v * MvPolynomial.eval (Sum.elim x.1 y.1) (MvPolynomial.pderiv v F) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hsum, hw F hF, mul_zero]

/-- Smoothness of `V_+(I) ⊂ ℙ³_k × ℙ³_k` of dimension `4` at a projective point `(P, Q)`: `(P, Q)`
lies on `V_+(I)` and every coordinate representative `(x, y)` of `(P, Q)` has `6`-dimensional
bicone Zariski tangent space (`4` projective tangent directions plus `2` Euler radial directions). -/
def IsSmoothFourfoldAt {k : Type} [Field k]
    (I : Ideal (BiprojPoly k)) (P Q : P3Point k) : Prop :=
  InZeroLocus I P Q ∧
  ∀ x y : HomogPoint4 k,
    Quotient.mk (p3Setoid k) x = P →
    Quotient.mk (p3Setoid k) y = Q →
    Module.finrank k (zariskiConeTangent I x y) = 6

/-- A smooth `4`-dimensional integral closed subvariety `X = V_+(I) ⊂ ℙ³_k × ℙ³_k`. -/
def IsSmoothBiprojFourfold {k : Type} [Field k] (I : Ideal (BiprojPoly k)) : Prop :=
  IsIntegralBiprojSubvarietyIdeal I ∧
  ∀ P Q : P3Point k, InZeroLocus I P Q → IsSmoothFourfoldAt I P Q

/-! ### Bigraded Hilbert Function and Snapper–Kleiman Multidegrees `(α, β, γ)` -/

/-- The `k`-vector space `k[x, y]_{(m, n)}` of bihomogeneous polynomials of bidegree `(m, n)`. -/
def bihomogeneousSubmodule (k : Type) [CommRing k] (m n : ℕ) : Submodule k (BiprojPoly k) where
  carrier := { F : BiprojPoly k | IsBihomogeneous m n F }
  zero_mem' := by
    intro s hs
    exact False.elim (hs (by simp))
  add_mem' := by
    intro F G hF hG s hs
    have hadd : (F + G).coeff s = F.coeff s + G.coeff s := by
      simp
    rw [hadd] at hs
    by_cases hFs : F.coeff s = 0
    · rw [hFs, zero_add] at hs
      exact hG s hs
    · exact hF s hFs
  smul_mem' := by
    intro c F hF s hs
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul] at hs
    exact hF s (right_ne_zero_of_mul hs)

/-- Bigraded Hilbert function `H_I(m, n) = dim_k (k[x, y] ⧸ I)_{(m, n)}` of `I ◁ k[x, y]`. -/
def hilbertBiproj {k : Type} [Field k]
    (I : Ideal (BiprojPoly k)) (m n : ℕ) : ℕ :=
  Module.finrank k ((bihomogeneousSubmodule k m n).map (Submodule.mkQ (I.restrictScalars k)))

/-- Snapper–Kleiman bigraded Hilbert-polynomial specification of the multidegrees
`(α, β, γ) = ((H₁³ H₂)_X, (H₁² H₂²)_X, (H₁ H₂³)_X)` of a `4`-dimensional subscheme
`X = V_+(I) ⊂ ℙ³_k × ℙ³_k`: for all sufficiently large `m, n`,
`H_I(m, n) = (α / 6) m³ n + (β / 4) m² n² + (γ / 6) m n³ + R(m, n)` with `deg R ≤ 3`. -/
def HasFourfoldBidegrees {k : Type} [Field k]
    (I : Ideal (BiprojPoly k)) (α β γ : ℕ) : Prop :=
  ∃ (R : MvPolynomial (Fin 2) ℚ) (M₀ N₀ : ℕ),
    R.totalDegree ≤ 3 ∧
    ∀ m n : ℕ, M₀ ≤ m → N₀ ≤ n →
      (hilbertBiproj I m n : ℚ) =
        ((α : ℚ) / 6) * (m : ℚ) ^ 3 * (n : ℚ) +
        ((β : ℚ) / 4) * (m : ℚ) ^ 2 * (n : ℚ) ^ 2 +
        ((γ : ℚ) / 6) * (m : ℚ) * (n : ℚ) ^ 3 +
        MvPolynomial.eval ![(m : ℚ), (n : ℚ)] R

/-! ### Main Claim Specifications (`Claim.*`) -/

/-- No smooth `4`-dimensional closed subvariety `X = V_+(I) ⊂ ℙ³_k × ℙ³_k` over an algebraically
closed field `k` (of arbitrary characteristic `p ≥ 0`) with surjective projections onto both
`ℙ³_k` factors admits a `3`-dimensional vertical fiber `{P} × ℙ³(k)` or horizontal fiber
`ℙ³(k) × {Q}`. -/
def Claim.smooth_fourfold_no_three_dimensional_fiber : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (I : Ideal (BiprojPoly k)),
    IsSmoothBiprojFourfold I →
    SurjectiveProjections I →
      (∀ P : P3Point k, ¬ ∀ Q : P3Point k, InZeroLocus I P Q) ∧
      (∀ Q : P3Point k, ¬ ∀ P : P3Point k, InZeroLocus I P Q)

/-- Unconditional affirmative resolution in all characteristics `p ≥ 0` of the `n = 4` case of
Arrondo and Caravantes's strict bidegree problem (*Indiana Univ. Math. J.* **58** (2009), no. 3,
Remark 3.6, p. 1037): every smooth `4`-dimensional subvariety `X = V_+(I) ⊂ ℙ³_k × ℙ³_k` over an
algebraically closed field `k` with surjective projections admits unique Snapper–Kleiman
multidegrees `(α, β, γ)` with `α, β, γ > 0` and strict inequality `α * γ < β²`. -/
def Claim.arrondo_caravantes_fourfold_strict_inequality : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (I : Ideal (BiprojPoly k)),
    IsSmoothBiprojFourfold I →
    SurjectiveProjections I →
      ∃ α β γ : ℕ,
        0 < α ∧ 0 < β ∧ 0 < γ ∧
        HasFourfoldBidegrees I α β γ ∧
        (∀ α' β' γ' : ℕ, HasFourfoldBidegrees I α' β' γ' → α' = α ∧ β' = β ∧ γ' = γ) ∧
        α * γ < β ^ 2

/-- Necessity of smoothness: over every algebraically closed field `k`, there exists an integral
fourfold `Σ_{4,1} = V_+(I) ⊂ ℙ³_k × ℙ³_k` with surjective projections that is smooth outside a
single isolated singular point `P₀ ∈ ℙ³(k) × ℙ³(k)` and has multidegrees `(α, β, γ) = (1, 1, 1)`,
attaining Khovanskii–Teissier equality `α * γ = β² = 1` despite non-proportionality of `H₁, H₂`. -/
def Claim.singular_determinantal_fourfold_equality : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k],
    ∃ (I : Ideal (BiprojPoly k)) (P₀ : P3Point k × P3Point k),
      IsIntegralBiprojSubvarietyIdeal I ∧
      SurjectiveProjections I ∧
      InZeroLocus I P₀.1 P₀.2 ∧
      ¬ IsSmoothFourfoldAt I P₀.1 P₀.2 ∧
      (∀ P : P3Point k × P3Point k, InZeroLocus I P.1 P.2 → P ≠ P₀ → IsSmoothFourfoldAt I P.1 P.2) ∧
      HasFourfoldBidegrees I 1 1 1

/-- Positive-characteristic Frobenius null-correlation boundary family: over every algebraically
closed field `k` of prime characteristic `p > 0` and for every `e : ℕ` (`q = p^e`), there exists a
smooth fourfold `W_{4,q} = V_+(I) ⊂ ℙ³_k × ℙ³_k` with surjective projections and multidegrees
`(α, β, γ) = (2 q², 2 q, 1)`, attaining the codimension-`2` Hodge–Riemann boundary `β² = 2 α γ`
across all Frobenius powers `q = p^e`. -/
def Claim.frobenius_null_correlation_boundary_family : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ),
    Nat.Prime p →
    ∀ [CharP k p] (e : ℕ),
      ∃ I : Ideal (BiprojPoly k),
        IsSmoothBiprojFourfold I ∧
        SurjectiveProjections I ∧
        HasFourfoldBidegrees I (2 * (p ^ e) ^ 2) (2 * (p ^ e)) 1

end TruthMines.Results.SmoothFourfoldBidegreePositivity

end

