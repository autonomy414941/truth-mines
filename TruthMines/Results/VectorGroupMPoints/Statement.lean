module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TruthMines.Core.NumberTheory.Arith.Place.Unramified
public import TruthMines.Core.NumberTheory.Arith.Place.Value
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Results.NormFormCampanaManin.Statement.SphericalGrossenchar

/-!
# Moerman's Conjecture 1.4 and Explicit §8 Tamagawa Constants on Galois-Twisted Multi-Projective Vector Group Compactifications

Let `E / F` be a finite Galois extension of number fields with Galois group `Γ = Gal(E/F)`, and let
`R` be a nonempty finite index set equipped with a left `Γ`-action `rayAct : Gal(E/F) →* Equiv.Perm R`
and `Γ`-invariant positive projective dimensions `dim : R → ℕ` (`dim_i ≥ 1`). Over `E`, consider the
multi-projective space `X_E = ∏_{i ∈ R} ℙ_E^{dim_i}` with geometric prime boundary hyperplanes
`D_i = {X_{i, 0} = 0} × ∏_{j ≠ i} ℙ_E^{dim_j}` (`i ∈ R`) and open dense vector group
`G_E = X_E \ ⋃_{i ∈ R} D_i = ∏_{i ∈ R} 𝔸_E^{dim_i} ≅ 𝔾_{a, E}^N` (`N = ∑_{i ∈ R} dim_i ≥ 1`).
Because every factor `ℙ_E^{dim_i}` is projective, `X_E` descends unconditionally over `F` to the
smooth projective equivariant vector-group compactification

`X = (∏_{i ∈ R} ℙ_E^{dim_i})^Γ ≅ ∏_{θ ∈ R / Γ} Res_{E_θ / F} ℙ_{E_θ}^{dim_θ}`

(`E_θ = E^{Stab_Γ(i)}`), containing the `N`-dimensional `F`-vector group
`G(F) = (∏_{i ∈ R} E^{dim_i})^Γ ≅ ∏_{θ ∈ R / Γ} (E_θ)^{dim_θ} ≅ 𝔾_{a, F}^N(F)` as an open dense
equivariant orbit, with canonical smooth projective `𝒪_{F, S}`-scheme model
`𝒳 = ∏_{θ ∈ R / Γ} Res_{𝒪_{E_θ, S} / 𝒪_{F, S}} ℙ_{𝒪_{E_θ, S}}^{dim_θ}` outside any finite set of
places `S` containing all archimedean places of `F` and all finite places ramified in `E / F`.

Previously:
* Marta Pieropan, Arne Smeets, Sho Tanimoto, and Anthony Várilly-Alvarado (*Campana points of
  bounded height on vector group compactifications*, *Proc. London Math. Soc. (3)* **123** (2021),
  57–101, `arXiv:1908.10263`) proved klt **ordinary Campana** asymptotics on smooth equivariant
  compactifications of `𝔾_{a, F}^N` whose boundary `D = X \ 𝔾_{a, F}^N` is a **strict normal
  crossings divisor over `F`**, and in §1.1 (pp. 2–3) and §3.2.1 (pp. 11–13, Proposition 3.6)
  described the analytic obstacle for **weak Campana points** and reported that no asymptotic
  formula was then known in any example where ordinary and weak Campana points differ (such as `ℙ²_ℚ`
  with three coordinate lines of weight `2`).
* Haruki Ito (*Semi-integral points of bounded height on vector group compactifications*,
  `arXiv:2505.02204v3`, Theorem 1.1 & Definitions 3.4–3.5; `v1`, Theorem 1.2 & Definition 3.4)
  proved **ordinary Darmon** asymptotics under the same assumption that `D` is a strict normal
  crossings divisor over `F` (where `ℬ' = ∅` and no logarithmic exponent jump occurs).
* Boaz Moerman (*`𝓜`-points of bounded height on toric varieties*, `arXiv:2512.16746v2`, Feb 2026,
  Theorem 1.1 & Example 3.5) established power-saving weak Campana (and general `𝓜`-point)
  asymptotics on **split** toric varieties **over `ℚ`** with respect to the polyhedral toric height
  on `T(ℚ)`—settling the existence of weak Campana asymptotics in split toric examples over `ℚ`
  (including Pieropan–Smeets–Tanimoto–Várilly-Alvarado's `ℙ²_ℚ` example)—and subsequently formulated
  the general Manin conjecture for `𝓜`-points (*Manin's conjecture for `𝓜`-points*,
  `arXiv:2512.07654v3`, Feb 2026, Conjecture 1.4, Theorem 1.7, Proposition 6.10, and §8 Definitions
  8.2–8.5), including a Tamagawa-measure leading constant formula in §8 when `L` is adjoint-rigid
  and `π₁(X_{F̄}, 𝓜)` is abelian.

Because `π₁^{ét}(𝔸_{F̄}^N) = {1}` and `Br₁(𝔸_F^N) / Br F = {0}` in characteristic `0`, this module
establishes new Galois-twisted multi-projective vector-group cases of **Moerman's Conjecture 1.4—
including the formalized §8 Tamagawa-measure leading constant
`c(F, S, (𝒳, 𝓜), 𝓛_λ) = α((X, 𝓜), L_λ) · τ(F, S, (𝒳, 𝓜), 𝓛_λ) / (a · (b - 1)!) > 0`,
strengthened to a full log-polynomial main term `B^a P(log B)` and power-saving error
`O(B^{a - δ})`**—across all Galois-twisted multi-projective equivariant vector-group
compactifications `X` over arbitrary number fields `F`, all adjoint-rigid big polarizations
`L_λ = ∑_{i ∈ R} λ_i D_i` equipped with the Fubini–Study / projective Weil adelic height `H_λ`, and
all quasi-Campana multiplicity sets `M_mult ⊆ ℕ^R` (counting across the full additive orbit `G(F)`,
addressing the non-SNC Galois-twisted exponent jump `ℬ' ≠ ∅` for ordinary Campana and ordinary
Darmon points, and extending weak Campana asymptotics to non-split Galois-twisted products, general
number fields `F`, and Fubini–Study heights).
-/

open Filter Finset Topology
open scoped Classical BigOperators NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Results.NormFormCampanaManin

@[expose] public noncomputable section

namespace TruthMines.Results.VectorGroupMPoints

/-! ## 1. Galois-Twisted Multi-Projective Vector Group Compactifications and `F`-Points -/

/-- Combinatorial-algebraic datum specifying the smooth projective equivariant vector-group
compactification `X = (∏_{i ∈ R} ℙ_E^{dim_i})^{Gal(E/F)} ≅ ∏_{θ ∈ R / Gal(E/F)} Res_{E_θ / F} ℙ_{E_θ}^{dim_θ}`
of the `F`-vector group `G = (∏_{i ∈ R} 𝔾_{a, E}^{dim_i})^{Gal(E/F)} ≅ 𝔾_{a, F}^{∑_i dim_i}` split by
a Galois extension `E / F`. Because every factor `ℙ_E^{dim_i}` is projective over `E`, effective
Galois scheme descent over `F` and smooth projective `𝒪_{F, S}`-model existence outside ramified
places of `E / F` hold unconditionally for every datum `V`. -/
structure EquivariantVectorCompactification (F E R : Type*)
    [Field F] [Field E] [Algebra F E] [Fintype R] [DecidableEq R] where
  /-- Left permutation action of `Gal(E/F)` on the geometric boundary hyperplanes `(D_i)_{i ∈ R}`. -/
  rayAct : Gal(E/F) →* Equiv.Perm R
  /-- Projective dimension `n_i = dim ℙ_E^{n_i} ≥ 1` of the `i`-th factor. -/
  dim : R → ℕ
  /-- Every projective factor has positive dimension `dim_i ≥ 1`, so `⋂_{i ∈ J} D_i ≠ ∅` is a
  nonempty smooth irreducible codimension-`|J|` stratum for every subset `J ⊆ R`. -/
  dim_pos : ∀ i : R, 1 ≤ dim i
  /-- `Gal(E/F)`-invariance of the factor dimensions. -/
  dim_gal : ∀ (σ : Gal(E/F)) (i : R), dim (rayAct σ i) = dim i

/-- Total dimension `N = ∑_{i ∈ R} dim_i = dim_F G` of the open dense vector group `G ≅ 𝔾_{a, F}^N`. -/
def totalVectorDim {F E R : Type*} [Field F] [Field E] [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) : ℕ :=
  ∑ i : R, V.dim i

/-- An `F`-rational point `x ∈ G(F) = (X \ D)(F) = (∏_{i ∈ R} E^{dim_i})^{Gal(E/F)}`, where each
tuple `coord i : Fin (V.dim i) → E` represents the affine point
`[1 : x_{i, 0} : … : x_{i, dim_i - 1}] ∈ ℙ^{dim_i}(E) \ D_i(E)` outside `D_i = {X_{i, 0} = 0}`. -/
@[ext]
structure VectorGroupPoint {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) where
  /-- Affine coordinate tuple in `∏_{i ∈ R} E^{dim_i}`. -/
  coord : ∀ i : R, Fin (V.dim i) → E
  /-- Galois descent relation `x_{σ · i, j} = σ(x_{i, j})` cutting out `G(F) = G(E)^{Gal(E/F)}`. -/
  galois_equivariant : ∀ (σ : Gal(E/F)) (i : R) (j : Fin (V.dim i)),
    coord (V.rayAct σ i) (j.cast (V.dim_gal σ i).symm) = σ (coord i j)

instance instZeroVectorGroupPoint {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    Zero (VectorGroupPoint V) where
  zero :=
    { coord := 0
      galois_equivariant := fun σ _ _ => (map_zero σ).symm }

instance instAddVectorGroupPoint {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    Add (VectorGroupPoint V) where
  add x y :=
    { coord := x.coord + y.coord
      galois_equivariant := fun σ i j => by
        change x.coord _ _ + y.coord _ _ = σ (x.coord i j + y.coord i j)
        rw [map_add, x.galois_equivariant, y.galois_equivariant] }

instance instNegVectorGroupPoint {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    Neg (VectorGroupPoint V) where
  neg x :=
    { coord := -x.coord
      galois_equivariant := fun σ i j => by
        change -(x.coord _ _) = σ (-(x.coord i j))
        rw [map_neg, x.galois_equivariant] }

instance instSubVectorGroupPoint {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    Sub (VectorGroupPoint V) where
  sub x y :=
    { coord := x.coord - y.coord
      galois_equivariant := fun σ i j => by
        change x.coord _ _ - y.coord _ _ = σ (x.coord i j - y.coord i j)
        rw [map_sub, x.galois_equivariant, y.galois_equivariant] }

instance instNSMulVectorGroupPoint {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    SMul ℕ (VectorGroupPoint V) where
  smul n x :=
    { coord := n • x.coord
      galois_equivariant := fun σ i j => by
        change n • x.coord _ _ = σ (n • x.coord i j)
        rw [map_nsmul, x.galois_equivariant] }

instance instZSMulVectorGroupPoint {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    SMul ℤ (VectorGroupPoint V) where
  smul z x :=
    { coord := z • x.coord
      galois_equivariant := fun σ i j => by
        change z • x.coord _ _ = σ (z • x.coord i j)
        rw [map_zsmul, x.galois_equivariant] }

instance instAddCommGroupVectorGroupPoint {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    AddCommGroup (VectorGroupPoint V) :=
  Function.Injective.addCommGroup VectorGroupPoint.coord
    (fun _ _ h => VectorGroupPoint.ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instSMulFieldVectorGroupPoint {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    SMul F (VectorGroupPoint V) where
  smul c x :=
    { coord := fun i j => algebraMap F E c * x.coord i j
      galois_equivariant := fun σ i j => by
        rw [map_mul, AlgEquiv.commutes, x.galois_equivariant] }

instance instModuleFieldVectorGroupPoint {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    Module F (VectorGroupPoint V) where
  one_smul x := by
    ext i j
    change algebraMap F E 1 * x.coord i j = x.coord i j
    rw [map_one, one_mul]
  mul_smul a b x := by
    ext i j
    change algebraMap F E (a * b) * x.coord i j =
      algebraMap F E a * (algebraMap F E b * x.coord i j)
    rw [map_mul, mul_assoc]
  smul_zero a := by
    ext i j
    change algebraMap F E a * 0 = 0
    exact mul_zero _
  smul_add a x y := by
    ext i j
    change algebraMap F E a * (x.coord i j + y.coord i j) =
      algebraMap F E a * x.coord i j + algebraMap F E a * y.coord i j
    exact mul_add _ _ _
  add_smul a b x := by
    ext i j
    change algebraMap F E (a + b) * x.coord i j =
      algebraMap F E a * x.coord i j + algebraMap F E b * x.coord i j
    rw [map_add, add_mul]
  zero_smul x := by
    ext i j
    change algebraMap F E 0 * x.coord i j = 0
    rw [map_zero, zero_mul]

/-- Left `Gal(E/F)`-action on `R` induced by `V.rayAct`. -/
@[instance_reducible]
def vectorRayMulAction {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    MulAction Gal(E/F) R where
  smul σ i := V.rayAct σ i
  one_smul i := by
    change V.rayAct 1 i = i
    rw [map_one]; rfl
  mul_smul σ₁ σ₂ i := by
    change V.rayAct (σ₁ * σ₂) i = V.rayAct σ₁ (V.rayAct σ₂ i)
    rw [map_mul]; rfl

/-- Orbit type `R / Gal(E/F)` indexing the `F`-irreducible components `D_θ` of `D = X \ G`. -/
def BoundaryRayOrbit {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) : Type _ :=
  letI : MulAction Gal(E/F) R := vectorRayMulAction V
  Quotient (MulAction.orbitRel Gal(E/F) R)

/-- Number of `Gal(E/F)`-orbits `#(R / Gal(E/F))` of geometric boundary hyperplanes, i.e., the
number of `F`-irreducible components of `D = X \ G`. -/
def boundaryOrbitCount {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) : ℕ :=
  Nat.card (BoundaryRayOrbit V)

/-- `Gal(E/F)`-invariant `ℚ`-divisor space `Pic(X)_ℚ ≅ (⊕_{i ∈ R} ℚ[D_i])^{Gal(E/F)}`
(since `𝒪(𝔸_{F̄}^N)ˣ = F̄ˣ` has no nonconstant units and `X(F) ⊃ G(F) ≠ ∅`, there are no nontrivial
principal boundary divisors or Brauer obstructions to line-bundle descent). -/
def gInvariantBoundaryDiv {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    Submodule ℚ (R → ℚ) where
  carrier := {d : R → ℚ | ∀ (σ : Gal(E/F)) (i : R), d (V.rayAct σ i) = d i}
  add_mem' {d₁ d₂} h₁ h₂ σ i := by
    change d₁ (V.rayAct σ i) + d₂ (V.rayAct σ i) = d₁ i + d₂ i
    rw [h₁ σ i, h₂ σ i]
  zero_mem' _ _ := rfl
  smul_mem' c {d} hd σ i := by
    change c * d (V.rayAct σ i) = c * d i
    rw [hd σ i]

/-- Picard rank `rank Pic(X) = dim_ℚ Pic(X)_ℚ` of `X` over `F`. -/
def vectorPicardRank {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) : ℕ :=
  Module.finrank ℚ (gInvariantBoundaryDiv V)

/-! ## 2. Adjoint-Rigid Polarizations, Fubini–Study / Weil Heights, and Boundary Multiplicities -/

/-- Canonical log-anticanonical divisor coefficients `λ_i = dim_i + 1 / m_i` representing
`-K_X - D_m = ∑_{i ∈ R} (dim_i + 1 / m_i) D_i` (since `-K_{ℙ^{n_i}} = (n_i + 1) D_i` and
`D_{i, m_i} = (1 - 1 / m_i) D_i`). -/
def logAnticanonicalWeights {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (m : R → ℕ) (i : R) : ℝ :=
  (V.dim i : ℝ) + (m i : ℝ)⁻¹

/-- A `Gal(E/F)`-invariant positive polarization `L_λ = ∑_{i ∈ R} λ_i D_i` (`λ_i > 0`) is
**adjoint-rigid** with Fujita invariant `a > 0` on `(X, D_m)` when `a L_λ + K_X + D_m = 0` in
`Pic(X)_ℝ`, i.e., `a · λ_i = dim_i + 1 / m_i` for all `i ∈ R` (Pieropan–Smeets–Tanimoto–Várilly-Alvarado,
*Proc. London Math. Soc.* **123** (2021), §3.1 & §8.1; Moerman, `arXiv:2512.07654v3`, Definition
4.44 & Proposition 6.7; because `h⁰(ℙ^{n_i}, 𝒪(D_i)) = n_i + 1 ≥ 2`, every boundary divisor `D_θ` is
movable, so `a L_λ + K_X + D_m ∈ Eff¹(X)` has Iitaka dimension `0` if and only if all coefficients
`a λ_i - (dim_i + 1 / m_i)` vanish). -/
def IsAdjointRigidPolarization {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (m : R → ℕ) (lam : R → ℝ) (a : ℝ) : Prop :=
  0 < a ∧
  (∀ i : R, 0 < lam i) ∧
  (∀ (σ : Gal(E/F)) (i : R), lam (V.rayAct σ i) = lam i) ∧
  ∀ i : R, a * lam i = logAnticanonicalWeights V m i

/-- Normalized local logarithmic height of `[1 : x_{i, 0} : … : x_{i, dim_i - 1}] ∈ ℙ^{dim_i}(E_w)`
with respect to `𝒪_{ℙ^{dim_i}}(1) = 𝒪(D_i)` equipped with the unitary Fubini–Study metric
`(1 + ∑_j |x_{i, j}|^2)^{deg(w) / 2}` at archimedean places `w` and the projective Weil metric
`max(1, max_j |x_{i, j}|_w)` at non-archimedean places `w` (Chambert-Loir–Tschinkel, *Invent. Math.*
**148** (2002), §2.2; Pieropan–Smeets–Tanimoto–Várilly-Alvarado, *Proc. London Math. Soc.* **123**
(2021), §5.1 & Interlude I). -/
def factorLocalLogHeight {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] {V : EquivariantVectorCompactification F E R}
    (x : VectorGroupPoint V) (i : R) (w : Place E) : ℝ :=
  match w with
  | .inf z =>
    ((z.mult : ℝ) / 2) * Real.log (1 + ∑ j : Fin (V.dim i), (z.val (x.coord i j)) ^ 2)
  | .fin z =>
    (z.deg : ℝ) *
      Real.log (Finset.univ.fold max (1 : ℝ) (fun j : Fin (V.dim i) => z.abv (x.coord i j)))

/-- Global `F`-relative adelic height `H_λ : G(F) → ℝ` associated to `L_λ = ∑_{i ∈ R} λ_i D_i`:
`H_λ(x) = exp((1 / [E : F]) ∑_{w ∈ Ω_E} ∑_{i ∈ R} λ_i · factorLocalLogHeight(x, i, w))`. -/
def vectorAdelicHeight {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (lam : R → ℝ) (x : VectorGroupPoint V) : ℝ :=
  Real.exp ((1 / (Module.finrank F E : ℝ)) *
    ∑ᶠ w : Place E, ∑ i : R, lam i * factorLocalLogHeight x i w)

/-- Scheme-theoretic local intersection multiplicity `n_z(𝒟_i, x) ∈ ℕ` of
`[1 : x_{i, 0} : … : x_{i, dim_i - 1}] ∈ ℙ^{dim_i}(E)` with the geometric hyperplane at infinity
`𝒟_i = {X_{i, 0} = 0} ⊂ ℙ_{𝒪_{E, z}}^{dim_i}` at a finite place `z : FinPlace E`, equal to
`max(0, max_j (-ord_z(x_{i, j})))` (where `WithZero.log (z.valuation E y) = -ord_z(y)` for `y ≠ 0`). -/
def boundaryMult {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (z : FinPlace E) (x : VectorGroupPoint V) (i : R) : ℕ :=
  Finset.univ.fold max 0 (fun j : Fin (V.dim i) =>
    if x.coord i j = 0 then 0 else (WithZero.log (z.valuation E (x.coord i j))).toNat)

/-! ## 3. Quasi-Campana Multiplicity Sets, `𝓜`-Points, and Moerman's Invariant `b` -/

/-- Standard basis multiplicity vector `a · e_i ∈ ℕ^R` supported on a single boundary divisor `i ∈ R`. -/
def singleRayVec {R : Type*} [DecidableEq R] (i : R) (a : ℕ) : R → ℕ :=
  fun j => if j = i then a else 0

/-- A `Gal(E/F)`-invariant multiplicity set `M_mult ⊆ ℕ^R` defining a smooth proper **quasi-Campana**
pair `(X, 𝓜)` on `X = (∏_{i ∈ R} ℙ_E^{dim_i})^{Gal(E/F)}` for the Campana boundary
`D_m = ∑_{i ∈ R} (1 - 1 / m_i) D_i` with finite orbifold weights `m : R → ℕ` (`m_i ≥ 1`)
(Moerman, `arXiv:2512.07654v3`, Definition 6.1; `M_mult` is not required to be a monoid). -/
structure QuasiCampanaVectorSet {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (m : R → ℕ) (M_mult : Set (R → ℕ)) : Prop where
  /-- Interior multiplicity `0` belongs to `M_mult`. -/
  zero_mem : (0 : R → ℕ) ∈ M_mult
  /-- `Gal(E/F)`-invariance of `M_mult`. -/
  galois_invariant : ∀ (σ : Gal(E/F)) {k : R → ℕ},
    k ∈ M_mult → (fun i => k (V.rayAct σ⁻¹ i)) ∈ M_mult
  /-- Single-divisor weight-`1` generators `m_i e_i` belong to `M_mult` for every `i ∈ R`. -/
  single_ray_mem : ∀ i : R, singleRayVec i (m i) ∈ M_mult
  /-- Every nonzero multiplicity vector in `M_mult` has weighted boundary sum at least `1`. -/
  weight_ge_one : ∀ {k : R → ℕ}, k ∈ M_mult → k ≠ 0 →
    (1 : ℚ) ≤ ∑ i : R, (k i : ℚ) / (m i : ℚ)

/-- Multiplicity set for **ordinary Campana points** on `(X, D_m)`: at each unramified finite place
`v ∉ S`, the scheme-theoretic intersection multiplicity `n_v(𝒟_θ, x) = ∑_{j ∈ θ} n_w(𝒟_j, x)` with
every `F`-irreducible boundary component `D_θ` (`θ ∈ R / Gal(E/F)`) is either `0` or at least `m_θ`
(Pieropan–Smeets–Tanimoto–Várilly-Alvarado, *Proc. London Math. Soc.* **123** (2021), Definition
3.4; Moerman, `arXiv:2512.07654v3`, Definition 3.24 & Proposition 3.22). -/
def campanaVectorSet {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (m : R → ℕ) : Set (R → ℕ) :=
  {k : R → ℕ | ∀ i : R,
    (∑ j ∈ univ.filter (fun j => ∃ σ : Gal(E/F), V.rayAct σ i = j), k j) = 0 ∨
      m i ≤ ∑ j ∈ univ.filter (fun j => ∃ σ : Gal(E/F), V.rayAct σ i = j), k j}

/-- Multiplicity set for **ordinary Darmon points** on `(X, D_m)` (integral points on the non-split
root stack `(X, ᵐ√D)`): at each unramified finite place `v ∉ S`, `m_θ` divides
`n_v(𝒟_θ, x) = ∑_{j ∈ θ} n_w(𝒟_j, x)` for every `Gal(E/F)`-orbit `θ ∈ R / Gal(E/F)`
(Ito, `arXiv:2505.02204`, Definitions 3.4–3.5; Moerman, `arXiv:2512.07654v3`, Definition 3.24 &
Remark 3.26). -/
def darmonVectorSet {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (m : R → ℕ) : Set (R → ℕ) :=
  {k : R → ℕ | ∀ i : R,
    m i ∣ ∑ j ∈ univ.filter (fun j => ∃ σ : Gal(E/F), V.rayAct σ i = j), k j}

/-- Multiplicity set for **weak Campana points** on `(X, D_m)`: at each unramified finite place
`v ∉ S`, either `k_i = 0` for all `i ∈ R` with `m_i ≠ 1`, or `∑_{m_i ≠ 1} k_i / m_i ≥ 1`
(Pieropan–Smeets–Tanimoto–Várilly-Alvarado, *Proc. London Math. Soc.* **123** (2021), Definition
3.3(i); Shute–Streeter, `arXiv:2410.02039`, Definition 2.9(i), leaving zero-coefficient `m_i = 1`
divisors unconstrained so that `singleRayVec j 1 ∈ weakCampanaVectorSet m` satisfies Moerman's
Definition 6.1(2), and coinciding verbatim with Moerman's literal Definition 3.24 whenever
`m_i ≥ 2` for all `i ∈ R`). -/
def weakCampanaVectorSet {R : Type*} [Fintype R] [DecidableEq R]
    (m : R → ℕ) : Set (R → ℕ) :=
  {k : R → ℕ | (∀ i : R, m i ≠ 1 → k i = 0) ∨
    (1 : ℚ) ≤ ∑ i ∈ univ.filter (fun i => m i ≠ 1), (k i : ℚ) / (m i : ℚ)}

/-- Minimal exceptional set of places of `F` for `(X, 𝓜)` split by `E / F`: all archimedean places
of `F` together with all finite places of `F` that ramify in `E / F`
(Moerman, `arXiv:2512.07654v3`, §1.3 & Definition 3.20). -/
def vectorBadPlaces (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : Set (Place F) :=
  {v : Place F | v.IsInf ∨
    ∃ w : FinPlace E, Place.comap (algebraMap F E) (.fin w) = v ∧
      w.relE (algebraMap F E) ≠ 1}

/-- An `F`-rational point `x ∈ G(F) = (X \ D)(F)` is an `𝒪_{F, S}`-integral `𝓜`-point on the
canonical smooth projective model `(𝒳, 𝓜)` when at every finite place `z` of `E` lying above a
place `v ∉ S` of `F`, its local boundary intersection multiplicity vector `boundaryMult V z x ∈ ℕ^R`
belongs to `M_mult` (Moerman, `arXiv:2512.07654v3`, Definitions 3.12, 3.15, & 3.20). -/
def IsVectorMPoint {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) (x : VectorGroupPoint V) : Prop :=
  ∀ z : FinPlace E, Place.comap (algebraMap F E) (.fin z) ∉ S →
    boundaryMult V z x ∈ M_mult

/-- Counting function `N((𝒳, 𝓜)(𝒪_{F, S}) ∩ G(F), H_λ, B)` of `𝒪_{F, S}`-integral `𝓜`-points on
the open dense vector group `G(F) = (X \ D)(F)` of adelic height `H_λ(x) ≤ B`
(Moerman, `arXiv:2512.07654v3`, Conjecture 1.4, with boundary thin subset `Z = D(F)`). -/
def vectorMPointCount {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (lam : R → ℝ) (M_mult : Set (R → ℕ)) (S : Set (Place F)) (B : ℝ) : ℕ :=
  {x : VectorGroupPoint V | IsVectorMPoint V M_mult S x ∧
    vectorAdelicHeight V lam x ≤ B}.ncard

/-- Left `Gal(E/F)`-action on multiplicity vectors `R → ℕ` given by `(σ • k)_i = k_{σ⁻¹ · i}`. -/
@[instance_reducible]
def vectorMultMulAction {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    MulAction Gal(E/F) (R → ℕ) where
  smul σ k i := k (V.rayAct σ⁻¹ i)
  one_smul k := by
    ext i
    change k (V.rayAct (1 : Gal(E/F))⁻¹ i) = k i
    rw [inv_one, map_one]; rfl
  mul_smul σ₁ σ₂ k := by
    ext i
    change k (V.rayAct (σ₁ * σ₂)⁻¹ i) = k (V.rayAct σ₂⁻¹ (V.rayAct σ₁⁻¹ i))
    rw [mul_inv_rev, map_mul]; rfl

/-- Critical weight-`1` boundary vectors `W₁ = Γ_{𝓜°, 𝒞} = {w ∈ M_mult : ∑_{i ∈ R} w_i / m_i = 1}`
(because `dim_i ≥ 1` for all `i ∈ R`, every subset `J ⊆ R` has a unique nonempty smooth irreducible
boundary stratum `⋂_{i ∈ J} D_i ⊂ X_E`, so strata correspond bijectively to multiplicity vectors). -/
def IsCriticalWeightOneVec {R : Type*} [Fintype R] (m : R → ℕ) (M_mult : Set (R → ℕ))
    (w : R → ℕ) : Prop :=
  w ∈ M_mult ∧ ∑ i : R, (w i : ℚ) / (m i : ℚ) = 1

/-- Multi-divisor critical weight-`1` boundary vectors `𝓘_𝓜 ⊂ W₁` (`w ≠ m_i e_i` for all `i ∈ R`;
Moerman, `arXiv:2512.07654v3`, Proposition 6.10). -/
def IsCriticalMultiRayVec {R : Type*} [Fintype R] [DecidableEq R] (m : R → ℕ)
    (M_mult : Set (R → ℕ)) (w : R → ℕ) : Prop :=
  IsCriticalWeightOneVec m M_mult w ∧ ∀ i : R, w ≠ singleRayVec i (m i)

/-- Number of `Gal(E/F)`-orbits `#(𝓘_𝓜 / Gal(E/F))` of multi-divisor weight-`1` boundary vectors. -/
def criticalMultiRayOrbitCount {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (m : R → ℕ) (M_mult : Set (R → ℕ)) : ℕ :=
  letI : MulAction Gal(E/F) (R → ℕ) := vectorMultMulAction V
  Nat.card (Quotient.mk (MulAction.orbitRel Gal(E/F) (R → ℕ)) ''
    {w : R → ℕ | IsCriticalMultiRayVec m M_mult w})

/-- Moerman's predicted logarithmic Manin exponent
`b(F, (X, 𝓜), L_λ) = rank Pic(X) + #(𝓘_𝓜 / Gal(E/F))` for an adjoint-rigid polarization `L_λ` on a
quasi-Campana vector-group compactification `(X, 𝓜)`
(Moerman, `arXiv:2512.07654v3`, Conjecture 1.4 & Proposition 6.10). -/
def moermanVectorLogExponent {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (m : R → ℕ) (M_mult : Set (R → ℕ)) : ℕ :=
  vectorPicardRank V + criticalMultiRayOrbitCount V m M_mult

/-- Single-orbit multi-divisor weight-`1` vectors `ℬ' ⊂ ℕ^R` whose support `{i ∈ R : w_i ≠ 0}` lies
within a single `Gal(E/F)`-orbit of boundary hyperplanes (corresponding to self-intersections of
geometrically reducible `F`-boundary divisors `D_θ`; Moerman, `arXiv:2512.07654v3`, Theorem 1.7). -/
def IsSingleOrbitCriticalVec {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (m : R → ℕ) (w : R → ℕ) : Prop :=
  (∑ i : R, (w i : ℚ) / (m i : ℚ) = 1) ∧
  (∀ i : R, w ≠ singleRayVec i (m i)) ∧
  ∃ i₀ : R, ∀ j : R, w j ≠ 0 → ∃ σ : Gal(E/F), V.rayAct σ i₀ = j

/-- Number of `Gal(E/F)`-orbits `#(ℬ' / Gal(E/F))` governing the logarithmic exponent jump above
`rank Pic(X)` for ordinary Campana and ordinary Darmon points on `(X, D_m)`
(Moerman, `arXiv:2512.07654v3`, Theorem 1.7). -/
def singleOrbitCriticalOrbitCount {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (m : R → ℕ) : ℕ :=
  letI : MulAction Gal(E/F) (R → ℕ) := vectorMultMulAction V
  Nat.card (Quotient.mk (MulAction.orbitRel Gal(E/F) (R → ℕ)) ''
    {w : R → ℕ | IsSingleOrbitCriticalVec V m w})

/-- All multi-divisor weight-`1` boundary vectors `ℬ ⊂ ℕ^R` on `(X, D_m)`
(Moerman, `arXiv:2512.07654v3`, Theorem 1.7). -/
def IsAllCriticalVec {R : Type*} [Fintype R] [DecidableEq R]
    (m : R → ℕ) (w : R → ℕ) : Prop :=
  (∑ i : R, (w i : ℚ) / (m i : ℚ) = 1) ∧
  ∀ i : R, w ≠ singleRayVec i (m i)

/-- Number of `Gal(E/F)`-orbits `#(ℬ / Gal(E/F))` governing the logarithmic exponent jump above
`rank Pic(X)` for weak Campana points on `(X, D_m)` (Moerman, `arXiv:2512.07654v3`, Theorem 1.7). -/
def allCriticalOrbitCount {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (m : R → ℕ) : ℕ :=
  letI : MulAction Gal(E/F) (R → ℕ) := vectorMultMulAction V
  Nat.card (Quotient.mk (MulAction.orbitRel Gal(E/F) (R → ℕ)) ''
    {w : R → ℕ | IsAllCriticalVec m w})

/-! ## 4. Moerman's §8 Explicit Tamagawa-Measure Leading Constant `c(F, S, (𝒳, 𝓜), 𝓛_λ)` -/

/-- Stabilizer subgroup `Stab_{Gal(E/F)}(i) ≤ Gal(E/F)` of a boundary index `i ∈ R`. -/
def rayStabilizer {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) (i : R) :
    Subgroup Gal(E/F) :=
  letI : MulAction Gal(E/F) R := vectorRayMulAction V
  MulAction.stabilizer Gal(E/F) i

/-- Field of definition `E_θ = E^{Stab(i)}` of the `i`-th projective factor `ℙ_{E_θ}^{dim_i}`. -/
abbrev rayOrbitField {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) (i : R) :
    IntermediateField F E :=
  IntermediateField.fixedField (rayStabilizer V i)

/-- Stabilizer subgroup `Stab_{Gal(E/F)}(w) ≤ Gal(E/F)` of a multiplicity vector `w : R → ℕ`. -/
def vecStabilizer {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) (w : R → ℕ) :
    Subgroup Gal(E/F) :=
  letI : MulAction Gal(E/F) (R → ℕ) := vectorMultMulAction V
  MulAction.stabilizer Gal(E/F) w

/-- Field of definition `F_𝒪 = E^{Stab(w)}` of the critical boundary divisor `D̃_w`. -/
abbrev vecOrbitField {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) (w : R → ℕ) :
    IntermediateField F E :=
  IntermediateField.fixedField (vecStabilizer V w)

/-- Subtype of critical weight-`1` boundary vectors `W₁ = {w ∈ M_mult : ∑_i w_i / m_i = 1}`
equipped with the induced `Gal(E/F)`-action. -/
abbrev CriticalWeightOneSubtype {R : Type*} [Fintype R] (m : R → ℕ) (M_mult : Set (R → ℕ)) :
    Type _ :=
  {w : R → ℕ // IsCriticalWeightOneVec m M_mult w}

@[instance_reducible]
def criticalWeightOneMulAction {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult) :
    MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) where
  smul σ w :=
    ⟨fun i => w.1 (V.rayAct σ⁻¹ i),
      ⟨hM.galois_invariant σ w.2.1, by
        have hsum :
            ∑ i : R, (w.1 (V.rayAct σ⁻¹ i) : ℚ) / (m i : ℚ) =
              ∑ i : R, (w.1 (V.rayAct σ⁻¹ i) : ℚ) / (m (V.rayAct σ⁻¹ i) : ℚ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hm_gal σ⁻¹ i]
        rw [hsum, Equiv.sum_comp (V.rayAct σ⁻¹) (fun i => (w.1 i : ℚ) / (m i : ℚ)), w.2.2]⟩⟩
  one_smul w := by
    apply Subtype.ext
    ext i
    change w.1 (V.rayAct (1 : Gal(E/F))⁻¹ i) = w.1 i
    rw [inv_one, map_one]; rfl
  mul_smul σ₁ σ₂ w := by
    apply Subtype.ext
    ext i
    change w.1 (V.rayAct (σ₁ * σ₂)⁻¹ i) = w.1 (V.rayAct σ₂⁻¹ (V.rayAct σ₁⁻¹ i))
    rw [mul_inv_rev, map_mul]; rfl

/-- Orbit quotient `W₁ / Gal(E/F)` of critical weight-`1` boundary generators. -/
def CriticalWeightOneOrbit {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult) : Type _ :=
  letI : MulAction Gal(E/F) (CriticalWeightOneSubtype m M_mult) :=
    criticalWeightOneMulAction V hm_gal hM
  Quotient (MulAction.orbitRel Gal(E/F) (CriticalWeightOneSubtype m M_mult))

/-- Moerman's effective-cone `α`-constant `α((X, 𝓜), L_λ) = ∏_{𝒪 ∈ W₁ / Γ} (∑_{i ∈ R} λ_i w_{𝒪, i})⁻¹`
(Moerman, `arXiv:2512.07654v3`, §8 Definition 8.2; since `𝒪(𝔸_{F̄}^N)ˣ = F̄ˣ`, `Pic(X, 𝓜°)` is the
free abelian group on `W₁ / Γ` with trivial torsion and simplicial orthant `Eff¹(X, 𝓜°) = ℝ_{≥ 0}^{W₁ / Γ}`). -/
def moermanAlphaConstant {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult) : ℝ :=
  ∏ᶠ O : CriticalWeightOneOrbit V hm_gal hM,
    (∑ i : R, lam i * (O.out.1 i : ℝ))⁻¹

/-- Artin `L`-function leading value `L*(Pic(X_{F̄}, 𝓜°), 1) = ∏_{𝒪 ∈ W₁ / Γ} Res_{s = 1} ζ_{F_𝒪}(s)`
(Moerman, `arXiv:2512.07654v3`, §8 eq. (14), via Shapiro's lemma on the permutation `Γ`-module
`Pic(X_{F̄}, 𝓜°) = ⊕_{w ∈ W₁} ℤ[D̃_w]`). -/
def moermanPicardLStar {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult) : ℝ :=
  ∏ᶠ O : CriticalWeightOneOrbit V hm_gal hM,
    SphericalGrossenchar.residueL1 (vecOrbitField V O.out.1)

/-- Self-dual Tamagawa Haar discriminant normalization `∏_{θ ∈ R / Γ} |Δ_{E_θ}|^{-dim_θ / 2}`
(Pieropan–Smeets–Tanimoto–Várilly-Alvarado, *Proc. London Math. Soc.* **123** (2021), §2.1). -/
def tamagawaDiscrFactor {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) : ℝ :=
  ∏ᶠ θ : BoundaryRayOrbit V,
    |(NumberField.discr (rayOrbitField V θ.out) : ℝ)| ^ (-(V.dim θ.out : ℝ) / 2)

/-- Product of archimedean local Tamagawa height integrals
`∏_{θ ∈ R / Γ} ∏_{u ∈ Ω_{E_θ}^∞} ∫_{(E_{θ, u})^{dim_θ}} (1 + ‖x_u‖_u^2)^{-a λ_θ deg(u) / 2} d^{Tam} x_u`
evaluated in closed Euler–Beta form at `a λ_θ = dim_θ + 1 / m_θ`:
`2^{(deg(u) - 1) dim_θ} · π^{deg(u) dim_θ / 2} · Γ(deg(u) / (2 m_θ)) / Γ((deg(u) / 2)(dim_θ + 1 / m_θ))`. -/
def archTamagawaFactor {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (m : R → ℕ) : ℝ :=
  ∏ᶠ θ : BoundaryRayOrbit V,
    ∏ u : NumberField.InfinitePlace (rayOrbitField V θ.out),
      ((2 : ℝ) ^ ((u.mult - 1) * V.dim θ.out)) *
        (Real.pi ^ (((u.mult : ℝ) * (V.dim θ.out : ℝ)) / 2)) *
        Real.Gamma ((u.mult : ℝ) / (2 * (m θ.out : ℝ))) /
        Real.Gamma (((u.mult : ℝ) / 2) * ((V.dim θ.out : ℝ) + (m θ.out : ℝ)⁻¹))

/-- Inverse local Artin `L`-factor `λ_v⁻¹ = ∏_{𝒪 ∈ W₁ / Γ} ∏_{u | v in F_𝒪} (1 - N(𝔭_u)⁻¹)`
at a finite place `v : FinPlace F` (Moerman, `arXiv:2512.07654v3`, §8 Definition 8.3). -/
def invLocalPicardLFactor {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult) (v : FinPlace F) : ℝ :=
  ∏ᶠ O : CriticalWeightOneOrbit V hm_gal hM,
    ∏ᶠ u : FinPlace (vecOrbitField V O.out.1),
      if FinPlace.comap (algebraMap F (vecOrbitField V O.out.1)) u = v then
        1 - (Ideal.absNorm u.asIdeal : ℝ)⁻¹
      else 1

/-- Chosen finite place `w` of `E` lying above `v : FinPlace F`. -/
def chosenPlaceAbove (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (v : FinPlace F) : FinPlace E :=
  (Classical.arbitrary (FinPlace.Above (algebraMap F E) v)).1

/-- Decomposition subgroup `D_w = {σ ∈ Gal(E/F) : σ • w = w} ≤ Gal(E/F)` of `w : FinPlace E`. -/
def decompSubgroup (F : Type*) {E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (w : FinPlace E) : Subgroup Gal(E/F) :=
  MulAction.stabilizer Gal(E/F) w

/-- Local non-archimedean height integral `∫_{(𝒳, 𝓜)(𝒪_v)} H_v(x_v)^{-a L_λ} d^{𝒪-unit} x_v`
at `v : FinPlace F` under `a λ_i = dim_i + 1 / m_i`:
* For `v ∈ S`, no `𝓜`-point restriction is imposed at `v`, giving the exact product over places
  `u | v` of `E_θ` of `1 + (1 - q_u^{-dim_θ}) q_u^{-1 / m_θ} / (1 - q_u^{-1 / m_θ})`.
* For `v ∉ S` (unramified in `E / F`), summing over `D_w`-invariant shells `k ∈ (M_mult)^{D_w}`
  with `q_v = N(𝔭_v)` gives `∑_{k ∈ (M_mult)^{D_w}} (∏_{η ∈ R / D_w, k_η ≥ 1} (1 - q_v^{-|η| dim_η})) q_v^{-∑_i k_i / m_i}`. -/
def finLocalHeightIntegral {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R) (m : R → ℕ)
    (M_mult : Set (R → ℕ)) (S : Set (Place F)) (v : FinPlace F) : ℝ :=
  if (.fin v : Place F) ∈ S then
    ∏ᶠ θ : BoundaryRayOrbit V,
      ∏ᶠ u : FinPlace (rayOrbitField V θ.out),
        if FinPlace.comap (algebraMap F (rayOrbitField V θ.out)) u = v then
          let q_u : ℝ := (Ideal.absNorm u.asIdeal : ℝ)
          1 + (1 - q_u ^ (-(V.dim θ.out : ℝ))) * (q_u ^ (-(m θ.out : ℝ)⁻¹)) /
            (1 - q_u ^ (-(m θ.out : ℝ)⁻¹))
        else 1
  else
    let w := chosenPlaceAbove F E v
    let q_v : ℝ := (Ideal.absNorm v.asIdeal : ℝ)
    letI : MulAction Gal(E/F) R := vectorRayMulAction V
    letI : MulAction ↥(decompSubgroup F w) R := MulAction.compHom R (decompSubgroup F w).subtype
    ∑' k : {k : R → ℕ // k ∈ M_mult ∧
        ∀ σ ∈ decompSubgroup F w, ∀ i : R, k (V.rayAct σ i) = k i},
      (∏ᶠ η : Quotient (MulAction.orbitRel ↥(decompSubgroup F w) R),
        if 1 ≤ k.1 η.out then
          let orbCard : ℕ :=
            (Finset.univ.filter
              (fun j : R => Quotient.mk (MulAction.orbitRel ↥(decompSubgroup F w) R) j = η)).card
          1 - q_v ^ (-((orbCard * V.dim η.out : ℕ) : ℝ))
        else 1) *
      q_v ^ (-∑ i : R, (k.1 i : ℝ) / (m i : ℝ))

/-- Regularized local Tamagawa density `λ_v⁻¹ · ∫_{(𝒳, 𝓜)(𝒪_v)} H_v(x_v)^{-a L_λ} d^{𝒪-unit} x_v`
at a finite place `v : FinPlace F` (Moerman, `arXiv:2512.07654v3`, §8 Definition 8.3). -/
def finTamagawaLocalFactor {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (S : Set (Place F)) (v : FinPlace F) : ℝ :=
  invLocalPicardLFactor V hm_gal hM v * finLocalHeightIntegral V m M_mult S v

/-- Moerman's §8 Tamagawa constant `τ(F, S, (𝒳, 𝓜), 𝓛_λ)` (Moerman, `arXiv:2512.07654v3`,
Definition 8.3; since `Br₁(𝔸_F^N) / Br F = {0}`, the Brauer–Manin sum has only the trivial class
`b = 0`, reducing `τ` to the single Euler-product Tamagawa volume `τ̂(0)`). -/
def moermanTamagawaConstant {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (S : Set (Place F)) : ℝ :=
  moermanPicardLStar V hm_gal hM *
    tamagawaDiscrFactor V *
    archTamagawaFactor V m *
    ∏' v : FinPlace F, finTamagawaLocalFactor V hm_gal hM S v

/-- Formalized §8 Tamagawa-measure leading constant
`c(F, S, (𝒳, 𝓜), 𝓛_λ) = α((X, 𝓜), L_λ) · τ(F, S, (𝒳, 𝓜), 𝓛_λ) / (a · (b(F, (X, 𝓜), L_λ) - 1)!)`
in Moerman's Conjecture 1.4 (`arXiv:2512.07654v3`, §8 Definitions 8.2–8.5, eq. (8.3); cf.
Pieropan–Smeets–Tanimoto–Várilly-Alvarado §3.1 / Lemma 9.3 and Chow–Loughran–Takloo-Bighash–Tanimoto
§8 / Conjecture 8.3 in the strict-normal-crossings setting). -/
def moermanVectorLeadingConstant {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (lam : R → ℝ) (a : ℝ)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    (S : Set (Place F)) : ℝ :=
  (moermanAlphaConstant V hm_gal lam hM * moermanTamagawaConstant V hm_gal hM S) /
    (a * ((moermanVectorLogExponent V m M_mult - 1).factorial : ℝ))

end TruthMines.Results.VectorGroupMPoints

namespace TruthMines.Results.VectorGroupMPoints

/-- Canonical projection `R → R / Gal(E/F)` onto boundary hyperplane orbits. -/
def rayOrbMk {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) (i : R) :
    BoundaryRayOrbit V :=
  letI : MulAction Gal(E/F) R := vectorRayMulAction V
  Quotient.mk (MulAction.orbitRel Gal(E/F) R) i

instance instFintypeBoundaryRayOrbit {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) :
    Fintype (BoundaryRayOrbit V) := by
  letI : MulAction Gal(E/F) R := vectorRayMulAction V
  exact Fintype.ofSurjective (Quotient.mk (MulAction.orbitRel Gal(E/F) R)) Quotient.mk_surjective

private lemma rayOrbMk_rayAct {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (σ : Gal(E/F)) (i : R) :
    rayOrbMk V (V.rayAct σ i) = rayOrbMk V i := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  exact Quotient.sound ⟨σ, rfl⟩

lemma exists_rayAct_out_eq {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {θ : BoundaryRayOrbit V} {i : R} (hi : rayOrbMk V i = θ) :
    ∃ σ : Gal(E/F), V.rayAct σ θ.out = i := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  have hrel : MulAction.orbitRel Gal(E/F) R i θ.out :=
    Quotient.exact (hi.trans (Quotient.out_eq θ).symm)
  obtain ⟨τ, hτ⟩ := hrel
  exact ⟨τ, hτ⟩


def rayOrbitFilter {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) (i : R) :
    Finset R :=
  univ.filter (fun j : R => ∃ σ : Gal(E/F), V.rayAct σ i = j)

lemma mem_rayOrbitFilter_iff {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R) (i j : R) :
    j ∈ rayOrbitFilter V i ↔ rayOrbMk V j = rayOrbMk V i := by
  let _ : MulAction Gal(E/F) R := vectorRayMulAction V
  simp only [rayOrbitFilter, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩
    exact rayOrbMk_rayAct V σ i
  · intro h
    have hrel : MulAction.orbitRel Gal(E/F) R j i := Quotient.exact h
    obtain ⟨σ, hσ⟩ := hrel
    exact ⟨σ, hσ⟩

lemma rayOrbitFilter_eq_filter_rayOrbMk {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (θ : BoundaryRayOrbit V) :
    rayOrbitFilter V θ.out = univ.filter (fun j : R => rayOrbMk V j = θ) := by
  have hout : rayOrbMk V θ.out = θ := by
    let _ : MulAction Gal(E/F) R := vectorRayMulAction V
    exact Quotient.out_eq θ
  ext j
  rw [mem_rayOrbitFilter_iff, hout, mem_filter]
  simp

lemma weighted_sum_eq_sum_orbits {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (k : R → ℕ) :
    (∑ i : R, (k i : ℚ) / (m i : ℚ)) =
      ∑ θ : BoundaryRayOrbit V,
        ((∑ j ∈ rayOrbitFilter V θ.out, k j : ℕ) : ℚ) / (m θ.out : ℚ) := by
  rw [← Finset.sum_fiberwise univ (rayOrbMk V)]
  refine sum_congr rfl fun θ _ => ?_
  rw [rayOrbitFilter_eq_filter_rayOrbMk, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_filter] at hj
  obtain ⟨σ, rfl⟩ := exists_rayAct_out_eq V hj.2
  rw [hm_gal σ θ.out]

lemma orbitSum_galois_shift {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    (σ : Gal(E/F)) (k : R → ℕ) (i : R) :
    (∑ j ∈ rayOrbitFilter V i, k (V.rayAct σ⁻¹ j)) =
      ∑ j ∈ rayOrbitFilter V (V.rayAct σ⁻¹ i), k j := by
  refine sum_bij (fun j _ => V.rayAct σ⁻¹ j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_rayOrbitFilter_iff] at hj ⊢
    rw [rayOrbMk_rayAct, rayOrbMk_rayAct]
    exact hj
  · intro j₁ _ j₂ _ h
    exact (V.rayAct σ⁻¹).injective h
  · intro j hj
    refine ⟨V.rayAct σ j, ?_, ?_⟩
    · rw [mem_rayOrbitFilter_iff] at hj ⊢
      rw [rayOrbMk_rayAct] at hj ⊢
      exact hj
    · rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  · intros; rfl

lemma orbitSum_singleRayVec {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    (i₀ i : R) :
    (∑ j ∈ rayOrbitFilter V i, singleRayVec i₀ (m i₀) j) =
      if i₀ ∈ rayOrbitFilter V i then m i else 0 := by
  unfold singleRayVec
  rw [Finset.sum_ite_eq' (rayOrbitFilter V i) i₀ (fun _ => m i₀)]
  split_ifs with h
  · rw [rayOrbitFilter, mem_filter] at h
    obtain ⟨_, σ, rfl⟩ := h
    exact hm_gal σ i
  · rfl

/-- `campanaVectorSet V m` satisfies Moerman's quasi-Campana axioms (`Definition 6.1`). -/
theorem quasiCampana_campanaVectorSet {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i) :
    QuasiCampanaVectorSet V m (campanaVectorSet V m) where
  zero_mem _ := Or.inl (by simp)
  galois_invariant σ {k} hk i := by
    change (∑ j ∈ rayOrbitFilter V i, k (V.rayAct σ⁻¹ j)) = 0 ∨
      m i ≤ ∑ j ∈ rayOrbitFilter V i, k (V.rayAct σ⁻¹ j)
    rw [orbitSum_galois_shift, ← hm_gal σ⁻¹ i]
    exact hk (V.rayAct σ⁻¹ i)
  single_ray_mem i₀ i := by
    change (∑ j ∈ rayOrbitFilter V i, singleRayVec i₀ (m i₀) j) = 0 ∨
      m i ≤ ∑ j ∈ rayOrbitFilter V i, singleRayVec i₀ (m i₀) j
    rw [orbitSum_singleRayVec V hm_gal]
    split_ifs
    · exact Or.inr le_rfl
    · exact Or.inl rfl
  weight_ge_one {k} hk hne := by
    have hex : ∃ i₀ : R, k i₀ ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [weighted_sum_eq_sum_orbits V hm_gal]
    let θ₀ := rayOrbMk V i₀
    have hnonneg : ∀ θ : BoundaryRayOrbit V,
        (0 : ℚ) ≤ ((∑ j ∈ rayOrbitFilter V θ.out, k j : ℕ) : ℚ) / (m θ.out : ℚ) :=
      fun _ => by positivity
    refine le_trans ?_ (Finset.single_le_sum (fun θ _ => hnonneg θ) (mem_univ θ₀))
    have hmem : i₀ ∈ rayOrbitFilter V θ₀.out := by
      rw [rayOrbitFilter_eq_filter_rayOrbMk, mem_filter]
      exact ⟨mem_univ _, rfl⟩
    have hsum_pos : 0 < ∑ j ∈ rayOrbitFilter V θ₀.out, k j :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hi₀) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
    rcases hk θ₀.out with hzero | hge
    · exact absurd hzero hsum_pos.ne'
    · have hm_pos' : (0 : ℚ) < (m θ₀.out : ℚ) := by exact_mod_cast hm_pos θ₀.out
      rw [one_le_div hm_pos']
      exact_mod_cast hge

/-- `darmonVectorSet V m` satisfies Moerman's quasi-Campana axioms (`Definition 6.1`). -/
theorem quasiCampana_darmonVectorSet {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i) :
    QuasiCampanaVectorSet V m (darmonVectorSet V m) where
  zero_mem _ := by simp
  galois_invariant σ {k} hk i := by
    change m i ∣ ∑ j ∈ rayOrbitFilter V i, k (V.rayAct σ⁻¹ j)
    rw [orbitSum_galois_shift, ← hm_gal σ⁻¹ i]
    exact hk (V.rayAct σ⁻¹ i)
  single_ray_mem i₀ i := by
    change m i ∣ ∑ j ∈ rayOrbitFilter V i, singleRayVec i₀ (m i₀) j
    rw [orbitSum_singleRayVec V hm_gal]
    split_ifs
    · exact dvd_refl _
    · exact dvd_zero _
  weight_ge_one {k} hk hne := by
    have hex : ∃ i₀ : R, k i₀ ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [weighted_sum_eq_sum_orbits V hm_gal]
    let θ₀ := rayOrbMk V i₀
    have hnonneg : ∀ θ : BoundaryRayOrbit V,
        (0 : ℚ) ≤ ((∑ j ∈ rayOrbitFilter V θ.out, k j : ℕ) : ℚ) / (m θ.out : ℚ) :=
      fun _ => by positivity
    refine le_trans ?_ (Finset.single_le_sum (fun θ _ => hnonneg θ) (mem_univ θ₀))
    have hmem : i₀ ∈ rayOrbitFilter V θ₀.out := by
      rw [rayOrbitFilter_eq_filter_rayOrbMk, mem_filter]
      exact ⟨mem_univ _, rfl⟩
    have hsum_pos : 0 < ∑ j ∈ rayOrbitFilter V θ₀.out, k j :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hi₀) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
    have hge : m θ₀.out ≤ ∑ j ∈ rayOrbitFilter V θ₀.out, k j :=
      Nat.le_of_dvd hsum_pos (hk θ₀.out)
    have hm_pos' : (0 : ℚ) < (m θ₀.out : ℚ) := by exact_mod_cast hm_pos θ₀.out
    rw [one_le_div hm_pos']
    exact_mod_cast hge

/-- `weakCampanaVectorSet m` satisfies Moerman's quasi-Campana axioms (`Definition 6.1`). -/
theorem quasiCampana_weakCampanaVectorSet {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype R] [DecidableEq R] (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i) :
    QuasiCampanaVectorSet V m (weakCampanaVectorSet m) where
  zero_mem := Or.inl fun _ _ => rfl
  galois_invariant σ {k} hk := by
    rcases hk with hzero | hge
    · refine Or.inl fun i hi => hzero (V.rayAct σ⁻¹ i) ?_
      rwa [hm_gal σ⁻¹ i]
    · refine Or.inr (le_trans hge (le_of_eq ?_))
      symm
      refine sum_bij (fun i _ => V.rayAct σ⁻¹ i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [mem_filter] at hi ⊢
        refine ⟨mem_univ _, ?_⟩
        rw [hm_gal σ⁻¹ i]
        exact hi.2
      · intro i₁ _ i₂ _ h
        exact (V.rayAct σ⁻¹).injective h
      · intro j hj
        rw [mem_filter] at hj
        refine ⟨V.rayAct σ j, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [hm_gal σ j]
          exact hj.2
        · rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
      · intro i _
        rw [hm_gal σ⁻¹ i]
  single_ray_mem i₀ := by
    by_cases hm1 : m i₀ = 1
    · refine Or.inl fun i hi => ?_
      unfold singleRayVec
      split_ifs with heq
      · subst heq; exact absurd hm1 hi
      · rfl
    · refine Or.inr ?_
      have hmem : i₀ ∈ univ.filter (fun i : R => m i ≠ 1) :=
        mem_filter.mpr ⟨mem_univ _, hm1⟩
      have hnonneg : ∀ i ∈ univ.filter (fun i : R => m i ≠ 1),
          (0 : ℚ) ≤ (singleRayVec i₀ (m i₀) i : ℚ) / (m i : ℚ) := fun _ _ => by positivity
      refine le_trans ?_ (Finset.single_le_sum hnonneg hmem)
      unfold singleRayVec
      simp only [ite_true]
      have hm_ne : (m i₀ : ℚ) ≠ 0 := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mp (hm_pos i₀)
      rw [div_self hm_ne]
  weight_ge_one {k} hk hne := by
    rcases hk with hzero | hge
    · have hex : ∃ i₀ : R, k i₀ ≠ 0 := by
        by_contra! hall
        exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hm1 : m i₀ = 1 := by
        by_contra hne1
        exact hi₀ (hzero i₀ hne1)
      have hnonneg : ∀ i : R, (0 : ℚ) ≤ (k i : ℚ) / (m i : ℚ) := fun _ => by positivity
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => hnonneg i) (mem_univ i₀))
      rw [hm1, Nat.cast_one, div_one]
      exact_mod_cast Nat.pos_of_ne_zero hi₀
    · refine le_trans hge ?_
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity

end TruthMines.Results.VectorGroupMPoints

namespace TruthMines.Results.VectorGroupMPoints.Claim

open Filter Polynomial Topology
open scoped NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Results.VectorGroupMPoints

/-- The `F`-vector space `G(F) = VectorGroupPoint V` has dimension `N = ∑_{i ∈ R} dim_i` over `F`
(`G ≅ 𝔾_{a, F}^N`). -/
def finrank_vectorGroupPoint : Prop :=
  ∀ {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R),
    Module.finrank F (VectorGroupPoint V) = totalVectorDim V

/-- The Picard rank `rank Pic(X) = dim_ℚ (⊕_{i ∈ R} ℚ[D_i])^{Gal(E/F)}` equals `#(R / Gal(E/F))`. -/
def vectorPicardRank_eq_boundaryOrbitCount : Prop :=
  ∀ {F E R : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype R] [DecidableEq R]
    (V : EquivariantVectorCompactification F E R),
    vectorPicardRank V = boundaryOrbitCount V

/-- **Power-saving Log-Manin asymptotics and formalized §8 Tamagawa leading constant for
quasi-Campana `𝓜`-points on Galois-twisted multi-projective vector-group compactifications**:
Let `E / F` be a Galois extension of number fields, `V` a multi-projective equivariant
compactification datum representing `X = (∏_{i ∈ R} ℙ_E^{dim_i})^{Gal(E/F)} ⊃ G ≅ 𝔾_{a, F}^N`
(`N = ∑_{i ∈ R} dim_i ≥ 1`), `m : R → ℕ` (`m_i ≥ 1`) `Gal(E/F)`-invariant orbifold weights,
`(lam, a)` an adjoint-rigid polarization (`a > 0`, `λ_i > 0`, `a λ_i = dim_i + 1 / m_i`, i.e., a
positive scalar multiple `L_λ = a⁻¹ (-(K_X + D_m))` of the log-anticanonical class, since the
boundary is movable) equipped
with the Fubini–Study / projective Weil adelic height `H_λ`, `M_mult ⊆ ℕ^R` any quasi-Campana
multiplicity set (not required to be a monoid), and `S` any finite set of places of `F` containing
all archimedean places and all finite places ramified in `E / F`. Then `dim_F G(F) = N`,
`rank Pic(X) = #(R / Gal(E/F))`, `H_λ` satisfies Northcott finiteness on `G(F)`, the formalized §8
Tamagawa constant `c = moermanVectorLeadingConstant V hm_gal lam a hM S` is strictly positive, and
there exist `P ∈ ℝ[X]` of exact degree `moermanVectorLogExponent V m M_mult - 1` with
`P.leadingCoeff = c` and constants `δ > 0`, `C > 0` such that
`|N(B) - B^a P(log B)| ≤ C B^{a - δ}` for all `B ≥ 2` (proving Moerman's Conjecture 1.4,
`arXiv:2512.07654v3`, with `P.leadingCoeff = moermanVectorLeadingConstant ...`, for `(X, 𝓜, 𝓛_λ)`). -/
def vector_group_quasi_campana_manin_power_saving : Prop :=
  ∀ {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (_hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (_h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (_hS_fin : S.Finite) (_hS_bad : vectorBadPlaces F E ≤ S),
    Module.finrank F (VectorGroupPoint V) = totalVectorDim V ∧
    vectorPicardRank V = boundaryOrbitCount V ∧
    (∀ B : ℝ, {x : VectorGroupPoint V | vectorAdelicHeight V lam x ≤ B}.Finite) ∧
    0 < moermanVectorLeadingConstant V hm_gal lam a hM S ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = moermanVectorLogExponent V m M_mult - 1 ∧
      P.leadingCoeff = moermanVectorLeadingConstant V hm_gal lam a hM S ∧
      0 < δ ∧ 0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(vectorMPointCount V lam M_mult S B : ℝ) - B ^ a * P.eval (Real.log B)| ≤
          C * B ^ (a - δ)

/-- **Leading-term Manin asymptotic with Moerman's §8 Tamagawa constant** (`Conjecture 1.4` in
asymptotic ratio form): `N(B) / (c · B^a · (log B)^{b - 1}) → 1` as `B → ∞`, where
`c = moermanVectorLeadingConstant V hm_gal lam a hM S > 0` and
`b = moermanVectorLogExponent V m M_mult`. -/
def vector_group_quasi_campana_manin_asymptotic : Prop :=
  ∀ {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (_hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (_h_pol : IsAdjointRigidPolarization V m lam a)
    {M_mult : Set (R → ℕ)} (hM : QuasiCampanaVectorSet V m M_mult)
    {S : Set (Place F)} (_hS_fin : S.Finite) (_hS_bad : vectorBadPlaces F E ≤ S),
    let c := moermanVectorLeadingConstant V hm_gal lam a hM S
    let b := moermanVectorLogExponent V m M_mult
    0 < c ∧
    Tendsto
      (fun B : ℝ => (vectorMPointCount V lam M_mult S B : ℝ) /
        (c * B ^ a * (Real.log B) ^ (b - 1)))
      atTop (nhds 1)

/-- **Power-saving Log-Manin asymptotics and §8 Tamagawa constant for ordinary Campana points** on
Galois-twisted multi-projective vector-group compactifications (`campanaVectorSet V m`): extends
Pieropan–Smeets–Tanimoto–Várilly-Alvarado (*Proc. London Math. Soc.* **123** (2021), Theorems 1.2 &
9.4, which establish the leading-term asymptotic equivalence `N(B) ~ c B^a (log B)^{b - 1}` in the
split / strict-normal-crossings-over-`F` case) both to non-split Galois-twisted boundaries
(`|θ| ≥ 2`) with `ℬ' ≠ ∅` and jumped exponent `b = rank Pic(X) + #(ℬ' / Gal(E/F))` (Moerman,
`arXiv:2512.07654v3`, Conjecture 1.4 & Theorem 1.7) and, including in the split case, from a
leading-term asymptotic equivalence to a full log-polynomial main term `B^a P(log B)` with
power-saving error `O(B^{a - δ})`. -/
def vector_group_campana_manin_power_saving : Prop :=
  ∀ {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (_h_pol : IsAdjointRigidPolarization V m lam a)
    {S : Set (Place F)} (_hS_fin : S.Finite) (_hS_bad : vectorBadPlaces F E ≤ S),
    let hM := quasiCampana_campanaVectorSet V hm_pos hm_gal
    moermanVectorLogExponent V m (campanaVectorSet V m) =
      vectorPicardRank V + singleOrbitCriticalOrbitCount V m ∧
    0 < moermanVectorLeadingConstant V hm_gal lam a hM S ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = vectorPicardRank V + singleOrbitCriticalOrbitCount V m - 1 ∧
      P.leadingCoeff = moermanVectorLeadingConstant V hm_gal lam a hM S ∧
      0 < δ ∧ 0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(vectorMPointCount V lam (campanaVectorSet V m) S B : ℝ) -
            B ^ a * P.eval (Real.log B)| ≤
          C * B ^ (a - δ)

/-- **Power-saving Log-Manin asymptotics and §8 Tamagawa constant for ordinary Darmon points**
(integral points on non-split multi-projective vector-group root stacks `(X, ᵐ√D)`,
`darmonVectorSet V m`): extends Ito (`arXiv:2505.02204v3`, Theorem 1.1 & Definitions 3.4–3.5; `v1`,
Theorem 1.2 & Definition 3.4, which establish the leading-term asymptotic equivalence
`N(B) ~ c B^a (log B)^{b - 1}` in the split / strict-normal-crossings-over-`F` case) both to
non-split Galois-twisted boundaries (`|θ| ≥ 2`) with jumped exponent
`b = rank Pic(X) + #(ℬ' / Gal(E/F))` (Moerman, `arXiv:2512.07654v3`, Conjecture 1.4 & Theorem 1.7)
and, including in the split case, from a leading-term asymptotic equivalence to a full
log-polynomial main term `B^a P(log B)` with power-saving error `O(B^{a - δ})`. -/
def vector_group_darmon_manin_power_saving : Prop :=
  ∀ {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (_h_pol : IsAdjointRigidPolarization V m lam a)
    {S : Set (Place F)} (_hS_fin : S.Finite) (_hS_bad : vectorBadPlaces F E ≤ S),
    let hM := quasiCampana_darmonVectorSet V hm_pos hm_gal
    moermanVectorLogExponent V m (darmonVectorSet V m) =
      vectorPicardRank V + singleOrbitCriticalOrbitCount V m ∧
    0 < moermanVectorLeadingConstant V hm_gal lam a hM S ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = vectorPicardRank V + singleOrbitCriticalOrbitCount V m - 1 ∧
      P.leadingCoeff = moermanVectorLeadingConstant V hm_gal lam a hM S ∧
      0 < δ ∧ 0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(vectorMPointCount V lam (darmonVectorSet V m) S B : ℝ) -
            B ^ a * P.eval (Real.log B)| ≤
          C * B ^ (a - δ)

/-- **Power-saving Log-Manin asymptotics and §8 Tamagawa constant for weak Campana points**
(`weakCampanaVectorSet m`, following Pieropan–Smeets–Tanimoto–Várilly-Alvarado Definition 3.3(i) and
Shute–Streeter Definition 2.9(i), which leaves zero-coefficient `m_i = 1` divisors unconstrained and
coincides with Moerman's literal Definition 3.24 whenever `m_i ≥ 2` for all `i ∈ R`): establishes
new Galois-twisted multi-projective vector-group cases of Moerman's Conjecture 1.4
(`arXiv:2512.07654v3`, Conjecture 1.4 & Theorem 1.7) with jumped exponent
`b = rank Pic(X) + #(ℬ / Gal(E/F))`—extending weak Campana asymptotics beyond Moerman's split toric
theorem over `ℚ` with polyhedral height on `T(ℚ)` (`arXiv:2512.16746v2`, Theorem 1.1 & Example 3.5)
to non-split Galois-twisted products, arbitrary number fields `F`, full additive `F`-points `G(F)`,
and Fubini–Study heights (addressing the analytic obstacle described in
Pieropan–Smeets–Tanimoto–Várilly-Alvarado, *Proc. London Math. Soc.* **123** (2021), §1.1 &
§3.2.1). -/
def vector_group_weak_campana_manin_power_saving : Prop :=
  ∀ {F E R : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype R] [DecidableEq R] [Nonempty R]
    (V : EquivariantVectorCompactification F E R)
    {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/F)) (i : R), m (V.rayAct σ i) = m i)
    {lam : R → ℝ} {a : ℝ} (_h_pol : IsAdjointRigidPolarization V m lam a)
    {S : Set (Place F)} (_hS_fin : S.Finite) (_hS_bad : vectorBadPlaces F E ≤ S),
    let hM := quasiCampana_weakCampanaVectorSet V hm_pos hm_gal
    moermanVectorLogExponent V m (weakCampanaVectorSet m) =
      vectorPicardRank V + allCriticalOrbitCount V m ∧
    0 < moermanVectorLeadingConstant V hm_gal lam a hM S ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = vectorPicardRank V + allCriticalOrbitCount V m - 1 ∧
      P.leadingCoeff = moermanVectorLeadingConstant V hm_gal lam a hM S ∧
      0 < δ ∧ 0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(vectorMPointCount V lam (weakCampanaVectorSet m) S B : ℝ) -
            B ^ a * P.eval (Real.log B)| ≤
          C * B ^ (a - δ)

/-- **Explicit non-split multi-projective 3-fold satisfiability witness**
(`X = Res_{ℚ(ζ₃)/ℚ} ℙ^1_{ℚ(ζ₃)} × ℙ^1_ℚ ⊃ G ≅ 𝔾_{a, ℚ}^3` with uniform Campana weights
`m = (2, 2, 2)`, log-anticanonical polarization `λ = (3/2, 3/2, 3/2)`, `a = 1`, and finite bad-place
set `S = vectorBadPlaces ℚ ℚ(ζ₃)`):
formally verifies all hypotheses of `vector_group_quasi_campana_manin_power_saving`—including
finiteness and bad-place containment of `S` and `QuasiCampanaVectorSet` instances for all three
multiplicity regimes—while proving the exact strict three-way logarithmic exponent separation
`2 = rank Pic(X) < b_Campana = b_Darmon = 3 < b_weak = 4`. -/
def nonsplit_multiprojective_vector_jump_witness : Prop :=
  ∃ (E R : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra ℚ E) (_ : IsGalois ℚ E)
      (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R)
      (V : EquivariantVectorCompactification ℚ E R) (m : R → ℕ) (lam : R → ℝ)
      (S : Set (Place ℚ)),
      (∀ i : R, 1 ≤ m i) ∧
      (∀ (σ : Gal(E/ℚ)) (i : R), m (V.rayAct σ i) = m i) ∧
      IsAdjointRigidPolarization V m lam 1 ∧
      S.Finite ∧
      vectorBadPlaces ℚ E ≤ S ∧
      Nonempty (QuasiCampanaVectorSet V m (campanaVectorSet V m)) ∧
      Nonempty (QuasiCampanaVectorSet V m (darmonVectorSet V m)) ∧
      Nonempty (QuasiCampanaVectorSet V m (weakCampanaVectorSet m)) ∧
      totalVectorDim V = 3 ∧
      Module.finrank ℚ (VectorGroupPoint V) = 3 ∧
      vectorPicardRank V = 2 ∧
      moermanVectorLogExponent V m (campanaVectorSet V m) = 3 ∧
      moermanVectorLogExponent V m (darmonVectorSet V m) = 3 ∧
      moermanVectorLogExponent V m (weakCampanaVectorSet m) = 4

end TruthMines.Results.VectorGroupMPoints.Claim
