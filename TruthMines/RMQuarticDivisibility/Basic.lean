module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Exterior-Form and Quartic-Invariant Model for Abelian Fourfolds with Real Multiplication

This file sets up the exact exterior-algebraic and surface-model definitions from K. Saller,
*The semiregularity step in Markman's approach to Weil classes for quartic CM fields*
(`DOI: 10.5281/zenodo.23682740`, Sections 2, 5, and 6), covering **all** real quadratic fields `F`,
**all** nondegenerate `F`-bilinear alternating forms `E` on `F⁴`, and **all** full `ℤ`-lattices
`Λ ⊂ F⁴` (without assuming `𝓞_F`-stability, order-stability, or local splitting):

* `qConj`: canonical nontrivial `ℚ`-automorphism `x ↦ Tr_{F/ℚ}(x) - x` of a quadratic field `F`.
* `RMFourfoldLattice F`: a nondegenerate `F`-bilinear alternating form `E` on `F⁴` together with
  two distinct real embeddings `σ₁, σ₂ : F →+* ℝ` and an arbitrary full `ℤ`-lattice `Λ ⊂ F⁴`
  equipped with a `ℚ`-basis `b : Fin 8 → (Fin 4 → F)` of `F⁴` generating `Λ` over `ℤ`.
* `extWedge`, `extPow2`, `theta₁`, `theta₂`, `varpi`: real exterior wedge product and powers
  so that `Θ_k(u, v) = σ_k(E(u, v))` and `ϖ = (Θ₁² ∧ Θ₂²)(b₀, …, b₇)` follow Saller §§2, 5.
* `HermitianModelClass F`: the 9-dimensional `ℚ`-space `R` of `3 × 3` `qConj`-Hermitian matrices
  `x_{ij} ∈ F` (`x_{ji} = qConj x_{ij}`), representing `c = ∑_{0 ≤ i, j ≤ 2} σ₁(x_{ij}) Θ₁^i ∧ Θ₂^j`,
  with degreewise exterior integrality `IsIntegralOn` (`c ∈ L_R(Λ)` in `⋀^{ev} Λ*`).
* `surfaceEndomorphism`, `mukaiSelfPairing`, `quarticInvariant`: Saller's `4 × 4` surface-model
  operator `ε(c)` (`§6, p. 33`), Euler characteristic `χ(c) = (ϖ / 4) tr(ε(c)²)` (`Lemma 6.3`),
  and quartic invariant `Π(c) = (ϖ² / 4) det(ε(c))`.
* `quartic_determinant_polar_identity`: real polynomial/rational identity valid for arbitrary real
  parameters with `W ≠ 0`, expressing `Π(c) / 4` as `(r z - λ - ∫ L ∧ U) D(C)` plus two
  `D`-polarizations `[C, G - z E₀ - r E₁]_D` and `[E₀, E₁]_D`. Specializing this real identity to
  an exterior-integral class `c ∈ L_R(Λ)` yields an integer-linear combination of pure degree-four
  `D`-values once `ExteriorBridge.lean` (`poincare_dual_bridge_core`) proves `r, z, λ, ∫ L ∧ U ∈ ℤ`
  and `E₀, E₁, G ∈ L_R⁴(Λ)`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.RMQuarticDivisibility

open scoped BigOperators Matrix

/-- Canonical nontrivial `ℚ`-automorphism `x ↦ Tr_{F/ℚ}(x) - x` on a quadratic field `F`. -/
def qConj {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] (x : F) : F :=
  algebraMap ℚ F (Algebra.trace ℚ F x) - x

/-- Standard normalized exterior wedge product of an `r`-form and an `s`-form on `V`:
`(α ∧ β)(v₀, …, v_{r+s-1}) = (r! s!)⁻¹ ∑_{π ∈ S_{r+s}} sgn(π) α(v_{π(0)}, …) β(v_{π(r)}, …)`.
For alternating `2`-forms this yields the `6`-shuffle sum `(α ∧ α) = 2 α^{[2]}`, matching Saller
§§5–6 (`Θ_k² = 2 σ_k(P)` and `ϖ = ∫ Θ₁² ∧ Θ₂² = 4 W`). -/
def extWedge {V : Type*} {r s : ℕ}
    (α : (Fin r → V) → ℝ) (β : (Fin s → V) → ℝ) : (Fin (r + s) → V) → ℝ :=
  fun v =>
    ((Nat.factorial r * Nat.factorial s : ℕ) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (r + s)),
        ((Equiv.Perm.sign π : ℤ) : ℝ) *
          α (fun i => v (π (Fin.castAdd s i))) *
          β (fun j => v (π (Fin.natAdd r j)))

/-- Cast an `(m = n)` equality on tuple arguments of an exterior form. -/
def castForm {V : Type*} {m n : ℕ} (h : m = n) (ω : (Fin m → V) → ℝ) : (Fin n → V) → ℝ :=
  fun v => ω (fun i => v (Fin.cast h i))

/-- `i`-fold exterior power `ω ∧ ⋯ ∧ ω` of a `2`-form `ω` (degree `2 * i`). -/
def extPow2 {V : Type*} (ω : (Fin 2 → V) → ℝ) : ∀ i : ℕ, (Fin (2 * i) → V) → ℝ
  | 0 => fun _ => 1
  | i + 1 =>
      castForm (by omega) (extWedge (extPow2 ω i) ω)

/-- Arbitrary full `ℤ`-lattice `Λ ⊂ F⁴` equipped with a nondegenerate `F`-bilinear alternating form
`E` and the two distinct real embeddings `σ₁, σ₂ : F →+* ℝ` of a real quadratic field `F`
(Saller §2, p. 9 and §6, pp. 32–35). No `𝓞_F`-module structure or local splitting is assumed on `Λ`. -/
structure RMFourfoldLattice (F : Type*) [Field F] [NumberField F] where
  /-- `F` is a quadratic number field (`[F : ℚ] = 2`). -/
  finrank_eq_two : Module.finrank ℚ F = 2
  /-- The two distinct real embeddings `σ₁, σ₂ : F →+* ℝ`. -/
  σ₁ : F →+* ℝ
  σ₂ : F →+* ℝ
  embeddings_ne : σ₁ ≠ σ₂
  /-- `σ₂` agrees with `σ₁ ∘ qConj` on `F`. -/
  σ₂_eq_conj : ∀ x : F, σ₂ x = σ₁ (qConj x)
  /-- `F`-bilinear alternating form `E : F⁴ × F⁴ → F`. -/
  E : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F
  E_alt : ∀ v : Fin 4 → F, E v v = 0
  E_nondeg : ∀ u : Fin 4 → F, (∀ v : Fin 4 → F, E u v = 0) → u = 0
  /-- `ℤ`-basis `b₀, …, b₇` of the full `ℤ`-lattice `Λ ⊂ F⁴` (linearly independent over `ℚ`). -/
  basisVec : Fin 8 → (Fin 4 → F)
  basis_linIndep : LinearIndependent ℚ basisVec

namespace RMFourfoldLattice

variable {F : Type*} [Field F] [NumberField F] (L : RMFourfoldLattice F)

/-- The full `ℤ`-lattice `Λ = span_ℤ {b₀, …, b₇} ⊂ F⁴`. -/
def lattice : Submodule ℤ (Fin 4 → F) :=
  Submodule.span ℤ (Set.range L.basisVec)

/-- Real place `2`-forms `Θ₁ = σ₁ ∘ E` and `Θ₂ = σ₂ ∘ E` on `F⁴`. -/
def theta₁ : (Fin 2 → (Fin 4 → F)) → ℝ :=
  fun v => L.σ₁ (L.E (v 0) (v 1))

def theta₂ : (Fin 2 → (Fin 4 → F)) → ℝ :=
  fun v => L.σ₂ (L.E (v 0) (v 1))

/-- Monomial `(2*(i+j))`-form `Θ₁^i ∧ Θ₂^j` on `F⁴`. -/
def thetaMonomial (i j : ℕ) : (Fin (2 * (i + j)) → (Fin 4 → F)) → ℝ :=
  castForm (by omega) (extWedge (extPow2 L.theta₁ i) (extPow2 L.theta₂ j))

/-- Saller's volume constant `ϖ = ∫_X Θ₁² ∧ Θ₂² = (Θ₁² ∧ Θ₂²)(b₀, …, b₇)` (`§2, p. 9`). -/
def varpi : ℝ :=
  L.thetaMonomial 2 2 L.basisVec

end RMFourfoldLattice

/-- Element of Saller's `9`-dimensional Hermitian model `R` (`§6, p. 32`): a `3 × 3` matrix
`x : Matrix (Fin 3) (Fin 3) F` satisfying `x_{j,i} = qConj(x_{i,j})`, representing
`c = ∑_{0 ≤ i, j ≤ 2} σ₁(x_{i,j}) Θ₁^i ∧ Θ₂^j`. -/
structure HermitianModelClass (F : Type*) [Field F] [NumberField F] where
  mat : Matrix (Fin 3) (Fin 3) F
  isHerm : ∀ i j : Fin 3, mat j i = qConj (mat i j)

namespace HermitianModelClass

variable {F : Type*} [Field F] [NumberField F]

instance : Add (HermitianModelClass F) where
  add c₁ c₂ :=
    ⟨c₁.mat + c₂.mat, fun i j => by
      simp [c₁.isHerm i j, c₂.isHerm i j, qConj]
      ring⟩

/-- Degree-`2k` exterior component (`k ∈ {0, 1, 2, 3, 4}`) of `c ∈ R` as an alternating `2k`-form
on `F⁴`: `∑_{i, j < 3, i + j = k} σ₁(x_{i,j}) (Θ₁^i ∧ Θ₂^j)`. -/
def degreeForm (L : RMFourfoldLattice F) (c : HermitianModelClass F) (k : ℕ) :
    (Fin (2 * k) → (Fin 4 → F)) → ℝ :=
  fun v =>
    ∑ i : Fin 3, ∑ j : Fin 3,
      if h : i.val + j.val = k then
        L.σ₁ (c.mat i j) * castForm (by omega) (L.thetaMonomial i.val j.val) v
      else 0

/-- Exterior integrality `c ∈ L_R(Λ)` (`Saller §5, p. 26 & §6, p. 34`): `c` lies in `⋀^{ev} Λ*`,
i.e., for each even degree `2k` (`k ≤ 4`), its degree-`2k` exterior form takes integer values on
all `2k`-tuples of vectors in `Λ`. -/
def IsIntegralOn (L : RMFourfoldLattice F) (c : HermitianModelClass F) : Prop :=
  ∀ k : ℕ, k ≤ 4 →
    ∀ v : Fin (2 * k) → (Fin 4 → F),
      (∀ m : Fin (2 * k), v m ∈ L.lattice) →
      ∃ n : ℤ, c.degreeForm L k v = (n : ℝ)

/-- Pure degree-`4` predicate: `c` lives purely in degree `4` (`x_{i,j} = 0` for `i + j ≠ 2`). -/
def IsPureDegreeFour (c : HermitianModelClass F) : Prop :=
  ∀ i j : Fin 3, i.val + j.val ≠ 2 → c.mat i j = 0

/-- Saller's `4 × 4` surface-model pairing matrix `B_pair` in the basis `(1, a₁, a₂, a₁ a₂)` of
`H_F = F[a₁, a₂]/(a₁², a₂²)` (`§6, p. 33`: `b(1, a₁ a₂) = 1`, `b(a₁, a₂) = -1`). -/
def surfacePairingMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1;
     0, 0, -1, 0;
     0, -1, 0, 0;
     1, 0, 0, 0]

/-- Symmetric `4 × 4` Künneth coefficient matrix `S(c)` in the surface basis `(1, a₁, a₂, a₁ a₂)`
under `Θ_k ↦ a_k ⊗ 1 + 1 ⊗ a_k` (`Saller §6, p. 33`). -/
def surfaceSymmetricMatrix (L : RMFourfoldLattice F) (c : HermitianModelClass F) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := L.σ₁ (c.mat 0 0)
  let g₁ := L.σ₁ (c.mat 1 0)
  let g₂ := L.σ₁ (c.mat 0 1)
  let a₁ := 2 * L.σ₁ (c.mat 2 0)
  let a₂ := 2 * L.σ₁ (c.mat 0 2)
  let b := L.σ₁ (c.mat 1 1)
  let u₁ := 2 * L.σ₁ (c.mat 2 1)
  let u₂ := 2 * L.σ₁ (c.mat 1 2)
  let w := 4 * L.σ₁ (c.mat 2 2)
  !![r,  g₁, g₂, b;
     g₁, a₁, b,  u₁;
     g₂, b,  a₂, u₂;
     b,  u₁, u₂, w]

/-- Saller's endomorphism `ε(c) = S(c) · B_pair` on the surface model (`§6, p. 33`). -/
def surfaceEndomorphism (L : RMFourfoldLattice F) (c : HermitianModelClass F) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  c.surfaceSymmetricMatrix L * surfacePairingMatrix

/-- Saller's Mukai self-pairing / Euler characteristic `χ(c) = (ϖ / 4) tr(ε(c)²)` (`Lemma 6.3`). -/
def mukaiSelfPairing (L : RMFourfoldLattice F) (c : HermitianModelClass F) : ℝ :=
  (L.varpi / 4) * Matrix.trace (c.surfaceEndomorphism L * c.surfaceEndomorphism L)

/-- Saller's quartic invariant `Π(c) = (ϖ² / 4) det(ε(c))` (`§6, p. 33`). -/
def quarticInvariant (L : RMFourfoldLattice F) (c : HermitianModelClass F) : ℝ :=
  (L.varpi ^ 2 / 4) * Matrix.det (c.surfaceEndomorphism L)

/-- Degree-`4` discriminant invariant `D(c) = (ϖ / 4) (4 N(x_{2,0}) - x_{1,1}²) = W (a ā - b²)`
appearing in Saller's Theorem 5.6 (`ϖ (4 N(m) - ρ²) ∈ 4 d_F ℤ`). -/
def deg4Invariant (L : RMFourfoldLattice F) (c : HermitianModelClass F) : ℝ :=
  let W := L.varpi / 4
  let a₁ := 2 * L.σ₁ (c.mat 2 0)
  let a₂ := 2 * L.σ₁ (c.mat 0 2)
  let b := L.σ₁ (c.mat 1 1)
  W * (a₁ * a₂ - b ^ 2)

end HermitianModelClass

/-! ### Kernel-Verified Polynomial Value-Ideal Decomposition -/

/-- Exact degree-`4` quadratic form `D_W(a₁, a₂, b) = W (a₁ a₂ - b²)` and its bilinear polarization
`[P, Q]_{D_W} = D_W(P + Q) - D_W(P) - D_W(Q)`. -/
def quadD (W a₁ a₂ b : ℝ) : ℝ :=
  W * (a₁ * a₂ - b ^ 2)

def polarD (W x₁ x₂ y z₁ z₂ w : ℝ) : ℝ :=
  quadD W (x₁ + z₁) (x₂ + z₂) (y + w) - quadD W x₁ x₂ y - quadD W z₁ z₂ w

private lemma det_fin_four_expand (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove]
  norm_num
  ring

/-- **Real algebraic quartic determinant-polarization identity**: for arbitrary real parameters
with `W ≠ 0`, `Π(c)` equals `4` times `(r z - λ - ∫ L ∧ U) D(C)` plus the two `D`-polarizations
`[C, G - z E₀ - r E₁]_D` and `[E₀, E₁]_D`, where `λ = W b²` and `∫ L ∧ U = 2 (g₁ h₂ + g₂ h₁)`.
For general real parameters the scalar `r z - λ - ∫ L ∧ U` need not be an integer; integrality of
the scalar and exterior integrality of `E₀`, `E₁`, and `G` for `c ∈ L_R(Λ)` are established
separately in `ExteriorBridge.lean` (`poincare_dual_bridge_core`). -/
theorem quartic_determinant_polar_identity
    (W r z a₁ a₂ b g₁ g₂ h₁ h₂ : ℝ) (hW : W ≠ 0) :
    let S : Matrix (Fin 4) (Fin 4) ℝ :=
      !![r,  g₁, g₂, b;
         g₁, a₁, b,  h₁ / W;
         g₂, b,  a₂, h₂ / W;
         b,  h₁ / W, h₂ / W, z / W]
    let varpi := 4 * W
    let Pi := (varpi ^ 2 / 4) * Matrix.det (S * HermitianModelClass.surfacePairingMatrix)
    let k₁ := a₁ * h₂ + 2 * b * h₁
    let k₂ := a₂ * h₁ + 2 * b * h₂
    let E0_1 := g₁ ^ 2
    let E0_2 := g₂ ^ 2
    let E0_b := g₁ * g₂
    let E1_1 := h₁ ^ 2 / W
    let E1_2 := h₂ ^ 2 / W
    let E1_b := h₁ * h₂ / W
    let G_1 := 2 * g₁ * k₁
    let G_2 := 2 * g₂ * k₂
    let G_b := g₁ * k₂ + g₂ * k₁
    let lam := W * b ^ 2
    let intLU := 2 * (g₁ * h₂ + g₂ * h₁)
    Pi = 4 * ((r * z - lam - intLU) * quadD W a₁ a₂ b +
      polarD W a₁ a₂ b (G_1 - z * E0_1 - r * E1_1) (G_2 - z * E0_2 - r * E1_2)
        (G_b - z * E0_b - r * E1_b) +
      polarD W E0_1 E0_2 E0_b E1_1 E1_2 E1_b) := by
  intro S varpi Pi k₁ k₂ E0_1 E0_2 E0_b E1_1 E1_2 E1_b G_1 G_2 G_b lam intLU
  have hbp : Matrix.det HermitianModelClass.surfacePairingMatrix = 1 := by
    rw [det_fin_four_expand]
    simp [HermitianModelClass.surfacePairingMatrix]
  dsimp only [Pi, varpi]
  rw [Matrix.det_mul, hbp, mul_one, det_fin_four_expand]
  dsimp only [S, quadD, polarD, k₁, k₂, E0_1, E0_2, E0_b, E1_1, E1_2, E1_b, G_1, G_2, G_b,
    lam, intLU]
  simp
  field_simp [hW]
  ring

end TruthMines.RMQuarticDivisibility
