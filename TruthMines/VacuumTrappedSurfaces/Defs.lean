module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Three-dimensional Einstein vacuum initial data and trapped 2-surfaces

Core coordinate-geometric definitions on `ℝ³` (`Vec3 := EuclideanSpace ℝ (Fin 3)`) for
three-dimensional Riemannian initial data sets `(g, k)` satisfying the exact nonlinear
Einstein vacuum constraint equations

* `R(g) + (tr_g k)² - |k|_g² = 0` (Hamiltonian constraint),
* `(div_g k)_i - ∂_i (tr_g k) = 0` (Momentum constraint),

and compact embedded `C²` 2-surfaces `S = {x ∈ ℝ³ | F x = 0}` together with the trapped-surface
condition `tr_{S} (k + h_g) < 0` and `tr_{S} (k - h_g) < 0` of Penrose (1965) and
Luk–Moschidis (*Pure Appl. Math. Q.* 20 (2024), Definition 3.3, `arXiv:2204.09855v3`).
-/

@[expose] public section

noncomputable section

open Matrix Set

namespace TruthMines.VacuumTrappedSurfaces

/-- Three-dimensional Euclidean space `ℝ³` equipped with its standard `L²` inner product and norm. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Standard `i`-th Cartesian basis vector `eᵢ` in `ℝ³`. -/
def basisVec3 (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i (1 : ℝ)

/-- `i`-th Cartesian partial derivative `∂ᵢ f (x)` on `ℝ³`. -/
def pderiv3 (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (basisVec3 i)

/-- Covariant `(0, 2)` tensor field on `ℝ³` represented by its `3 × 3` Cartesian matrix components. -/
abbrev Sym2Field3 : Type := Vec3 → Matrix (Fin 3) (Fin 3) ℝ

/-- Standard flat Euclidean metric `e_{ij} = δ_{ij}` on `ℝ³`. -/
def euclidMetric3 : Sym2Field3 :=
  fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Pointwise Frobenius norm squared `∑_{i,j} (T_{ij})²` of a `3 × 3` matrix. -/
def frobNormSq3 (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2

/-- Pointwise gradient Frobenius norm squared `∑_{k,i,j} (∂_k T_{ij}(x))²` of a `(0, 2)` tensor field. -/
def gradFrobNormSq3 (T : Sym2Field3) (x : Vec3) : ℝ :=
  ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, (pderiv3 k (fun y => T y i j) x) ^ 2

/-- A matrix field `g` is a Riemannian metric on `Ω ⊆ ℝ³` if `g(x)` is symmetric and strictly
positive-definite at every `x ∈ Ω`. -/
def IsRiemannianMetric3 (g : Sym2Field3) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, (g x).PosDef

/-- A matrix field `k` is a symmetric covariant `2`-tensor on `Ω ⊆ ℝ³`. -/
def IsSym2Tensor3 (k : Sym2Field3) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, (k x).IsSymm

/-- Levi-Civita Christoffel symbols `Γ^c_{ab}(x)` of `g` in Cartesian coordinates on `ℝ³`. -/
def christoffel3 (g : Sym2Field3) (x : Vec3) (c a b : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin 3, (g x)⁻¹ c d *
    (pderiv3 a (fun y => g y b d) x +
     pderiv3 b (fun y => g y a d) x -
     pderiv3 d (fun y => g y a b) x)

/-- Ricci curvature tensor `Ric_{ij}(x)` of `g` in Cartesian coordinates on `ℝ³`. -/
def ricci3 (g : Sym2Field3) (x : Vec3) (i j : Fin 3) : ℝ :=
  (∑ m : Fin 3,
    (pderiv3 m (fun y => christoffel3 g y m i j) x -
     pderiv3 j (fun y => christoffel3 g y m i m) x)) +
  (∑ m : Fin 3, ∑ l : Fin 3,
    (christoffel3 g x m m l * christoffel3 g x l i j -
     christoffel3 g x m j l * christoffel3 g x l i m))

/-- Scalar curvature `R(g)(x) = g^{ij}(x) Ric_{ij}(x)` on `ℝ³`. -/
def scalarCurvature3 (g : Sym2Field3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i j * ricci3 g x i j

/-- Metric trace `tr_g k (x) = g^{ij}(x) k_{ij}(x)`. -/
def covTrace3 (g k : Sym2Field3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i j * k x i j

/-- Squared `g`-norm `|k|_g²(x) = g^{ia}(x) g^{jb}(x) k_{ij}(x) k_{ab}(x)`. -/
def covNormSq3 (g k : Sym2Field3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
    (g x)⁻¹ i a * (g x)⁻¹ j b * k x i j * k x a b

/-- Covariant divergence `(div_g k)_i(x) = g^{ab}(x) (∇_a k)_{bi}(x)`. -/
def covDiv3 (g k : Sym2Field3) (x : Vec3) (i : Fin 3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b *
    (pderiv3 a (fun y => k y b i) x -
     (∑ c : Fin 3, christoffel3 g x c a b * k x c i) -
     (∑ c : Fin 3, christoffel3 g x c a i * k x b c))

/-- Exact nonlinear 3D Einstein vacuum constraint equations on an open domain `Ω ⊆ ℝ³`:
`R(g) + (tr_g k)² - |k|_g² = 0` and `(div_g k)_i - ∂_i (tr_g k) = 0`. -/
structure SatisfiesVacuumConstraints3 (g k : Sym2Field3) (Ω : Set Vec3) : Prop where
  riemannian : IsRiemannianMetric3 g Ω
  symExtrinsic : IsSym2Tensor3 k Ω
  hamiltonian : ∀ x ∈ Ω,
    scalarCurvature3 g x + (covTrace3 g k x) ^ 2 - covNormSq3 g k x = 0
  momentum : ∀ x ∈ Ω, ∀ i : Fin 3,
    covDiv3 g k x i - pderiv3 i (covTrace3 g k) x = 0

/-- Compact embedded `C²` closed `2`-surface `S = {x ∈ ℝ³ | definingFn x = 0}` in `ℝ³`,
encoded as the regular zero level set of a global `C²` function `definingFn : ℝ³ → ℝ` and
oriented by the outward unit normal pointing toward `{x | 0 < definingFn x}`. Every connected
smooth compact embedded `2`-surface `S ⊆ ℝ³` in the sense of Luk–Moschidis (`arXiv:2204.09855v3`,
Section 3.3, Definitions 3.2–3.3) admits such a global smooth defining function via a signed
tubular neighborhood function with `{definingFn < 0} = K_int`. -/
structure ClosedSurface3 where
  definingFn : Vec3 → ℝ
  contDiff_definingFn : ContDiff ℝ 2 definingFn
  compact_carrier : IsCompact {x : Vec3 | definingFn x = 0}
  nonempty_carrier : {x : Vec3 | definingFn x = 0}.Nonempty
  regular_carrier : ∀ x, definingFn x = 0 →
    ∑ i : Fin 3, (pderiv3 i definingFn x) ^ 2 ≠ 0

/-- Point-set carrier `{x ∈ ℝ³ | S.definingFn x = 0}` of a `ClosedSurface3`. -/
def ClosedSurface3.carrier (S : ClosedSurface3) : Set Vec3 :=
  {x : Vec3 | S.definingFn x = 0}

/-- `g`-norm `√(g^{ab} ∂_a F ∂_b F)` of the differential `dF` at `x`. -/
def gradNorm3 (g : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) : ℝ :=
  Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 a F x * pderiv3 b F x)

/-- Outward `g`-unit normal vector `N_g^a(x) = g^{ab} ∂_b F / |dF|_g`. -/
def unitNormal3 (g : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) (a : Fin 3) : ℝ :=
  (∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 b F x) / gradNorm3 g F x

/-- Contravariant tangential projector `P_g^{ab}(x) = g^{ab}(x) - N_g^a(x) N_g^b(x)` onto `T_x S`
(pushforward of the inverse induced surface metric `slashed_g⁻¹`). -/
def tangentialProj3 (g : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) (a b : Fin 3) : ℝ :=
  (g x)⁻¹ a b - unitNormal3 g F x a * unitNormal3 g F x b

/-- Induced tangential trace `tr_{S,g} k (x) = P_g^{ab}(x) k_{ab}(x)` of `k` along `S`. -/
def surfaceTrace3 (g k : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b * k x a b

/-- Induced Riemannian mean curvature `H_g(x) = tr_{S,g} h_g (x)` of `S = {F = 0}` with respect
to the outward `g`-unit normal `N_g`:
`H_g(x) = |dF|_g⁻¹ P_g^{ab}(x) (∂_a ∂_b F(x) - Γ^c_{ab}(x) ∂_c F(x))`. -/
def meanCurvature3 (g : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) : ℝ :=
  (gradNorm3 g F x)⁻¹ *
    ∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
      (pderiv3 a (pderiv3 b F) x - ∑ c : Fin 3, christoffel3 g x c a b * pderiv3 c F x)

/-- `C²` level-set formulation of Luk–Moschidis Definition 3.3 (`arXiv:2204.09855v3`, stated
there for smooth compact embedded `2`-surfaces): a compact embedded `C²` closed `2`-surface
`S ⊆ Ω` is a **trapped surface** in `(Ω, g, k)` if both outgoing and ingoing null expansions with
respect to the outward `g`-unit normal `N_g = unitNormal3 g S.definingFn` are strictly negative at
every point of `S`:
`tr_{S,g}(k + h_g) = tr_{S,g} k + H_g < 0` and `tr_{S,g}(k - h_g) = tr_{S,g} k - H_g < 0`. -/
def IsTrappedSurface3 (g k : Sym2Field3) (S : ClosedSurface3) (Ω : Set Vec3) : Prop :=
  S.carrier ⊆ Ω ∧
  ∀ x ∈ S.carrier,
    surfaceTrace3 g k S.definingFn x + meanCurvature3 g S.definingFn x < 0 ∧
    surfaceTrace3 g k S.definingFn x - meanCurvature3 g S.definingFn x < 0

lemma isTrappedSurface3_iff_abs_meanCurvature_lt (g k : Sym2Field3)
    (S : ClosedSurface3) (Ω : Set Vec3) :
    IsTrappedSurface3 g k S Ω ↔
      S.carrier ⊆ Ω ∧
      ∀ x ∈ S.carrier, |meanCurvature3 g S.definingFn x| < -surfaceTrace3 g k S.definingFn x := by
  constructor
  · rintro ⟨hsub, htrap⟩
    refine ⟨hsub, fun x hx => abs_lt.mpr ?_⟩
    obtain ⟨hplus, hminus⟩ := htrap x hx
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hsub, habs⟩
    refine ⟨hsub, fun x hx => ?_⟩
    have hlt := abs_lt.mp (habs x hx)
    exact ⟨by linarith [hlt.2], by linarith [hlt.1]⟩

end TruthMines.VacuumTrappedSurfaces
