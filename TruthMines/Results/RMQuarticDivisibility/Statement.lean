module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Statements for Saller Conjecture 6.10 and All-Lattices Theorems 6.7 and 6.13

Formal specification of K. Saller's exterior-form and Hermitian surface model for abelian
fourfolds with real multiplication (`DOI: 10.5281/zenodo.23682740`, §§2, 5, 6), covering all real
quadratic fields `F`, all nondegenerate alternating forms `E` on `F⁴`, and all full `ℤ`-lattices
`Λ ⊂ F⁴`, together with the closed claims for Conjecture 6.10 and the all-lattices strengthenings
of Theorems 6.7 and 6.13.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.RMQuarticDivisibility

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

/-- Twisting matrix `E_h` of `exp(-L_h)` in Saller's Hermitian model (`Lemma 6.2(b), p. 32`). -/
def twistMatrix {F : Type*} [Field F] (h : F) : Matrix (Fin 3) (Fin 3) F :=
  !![1, 0, 0;
     -h, 1, 0;
     h ^ 2 / 2, -h, 1]

/-- Forward rescaling `x_{i,j} ↦ f^i (qConj f)^j x_{i,j}` on `R` expressing a class in
`Θ_f = (σ₁(f) Θ₁, σ₂(f) Θ₂)` in terms of the fixed basis `(Θ₁, Θ₂)` (`Saller Lemma 6.2(e), p. 32`,
realizing `B(Θ_f, q) = B(Θ, q f²)`). -/
def scaleThetaMatrix {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (f : F) (X : Matrix (Fin 3) (Fin 3) F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j => f ^ i.val * qConj f ^ j.val * X i j

/-- Untwisted secant matrix of `c₀ ∈ B(Θ, q)` for `q ∈ F`, matching the displayed `3 × 3` matrix
on `Saller §6.3, p. 36` (`[[c₀₀, c₀₁, -c₀₀ σ(q)/2], [σ(c₀₁), c₁₁, -σ(c₀₁ q)/2],
[-c₀₀ q/2, -c₀₁ q/2, c₀₀ N(q)/4]]`, reducing to `Lemma 6.2(c), p. 32` when `q ∈ ℚ`):
parameterized by `r = c₀₀ ∈ ℚ`, `c₁₁ ∈ ℚ`, and `c₀₁ ∈ F`. -/
def untwistedCMSecantMatrix {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (q : F) (c₀₀ c₁₁ : ℚ) (c₀₁ : F) : Matrix (Fin 3) (Fin 3) F :=
  let r := algebraMap ℚ F c₀₀
  let m := algebraMap ℚ F c₁₁
  !![r,               c₀₁,                  -(r * qConj q) / 2;
     qConj c₀₁,       m,                    -(qConj (c₀₁ * q)) / 2;
     -(r * q) / 2,    -(c₀₁ * q) / 2,       r * (q * qConj q) / 4]

/-- Membership `c ∈ e^{-L_h} B(Θ_f, q)` for `q, h, f ∈ F` (`Saller §6, pp. 32, 36`). -/
def IsTwistedCMSecantClass {F : Type*} [Field F] [NumberField F]
    (f h q : F) (c : HermitianModelClass F) : Prop :=
  ∃ (c₀₀ c₁₁ : ℚ) (c₀₁ : F),
    let Eh := twistMatrix h
    let EhConjT := Matrix.transpose (Eh.map qConj)
    c.mat = Eh * scaleThetaMatrix f (untwistedCMSecantMatrix q c₀₀ c₁₁ c₀₁) * EhConjT

/-- Membership `c ∈ e^{-L_h} B(Θ_f, q)` off the two twisted rational secant planes
`e^{-L_h} (P ∪ P̃)` for `q ∈ ℚ_{>0}` (`Saller Lemma 6.2(c), p. 32`, where `r = x + z`,
`v = z - x`, `c₁₁ = q v`, and `c₀₁ = σ(g)`, and `Theorem 6.7, pp. 34–35`). -/
def IsTwistedRationalSecantOffPlanes {F : Type*} [Field F] [NumberField F]
    (f h : F) (q : ℚ) (c : HermitianModelClass F) : Prop :=
  ∃ (x z : ℚ) (g : F),
    let r : ℚ := x + z
    let c₁₁ : ℚ := q * (z - x)
    let Eh := twistMatrix h
    let EhConjT := Matrix.transpose (Eh.map qConj)
    c.mat =
      Eh * scaleThetaMatrix f (untwistedCMSecantMatrix (algebraMap ℚ F q) r c₁₁ (qConj g)) * EhConjT ∧
    ¬ (x = 0 ∧ g + qConj g = 0) ∧
    ¬ (z = 0 ∧ g - qConj g = 0)

/-! ## Claims -/

/-- **Saller Conjecture 6.10** (`DOI: 10.5281/zenodo.23682740, p. 35`):
for every real quadratic field `F`, every nondegenerate `F`-bilinear alternating form `E` on `F⁴`,
every full `ℤ`-lattice `Λ ⊂ F⁴`, and every exterior-integral class `c ∈ L_R(Λ)`,
`Π(c) ∈ 4 d_F ℤ`. -/
def Claim.saller_conjecture_6_10 : Prop :=
  ∀ {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (c : HermitianModelClass F),
    c.IsIntegralOn L →
    ∃ k : ℤ, c.quarticInvariant L = (4 * NumberField.discr F * k : ℝ)

/-- Saller's secant-space rescaling equivalence `e^{-L_h} B(Θ_f, q) = e^{-L_h} B(Θ, q f²)`
for all `f ≠ 0` (`Saller Lemma 6.2(e) & p. 36`). -/
def Claim.isTwistedCMSecantClass_iff_untwisted_mul_sq : Prop :=
  ∀ {F : Type*} [Field F] [NumberField F]
    (_L : RMFourfoldLattice F) {f : F}, f ≠ 0 →
    ∀ (h q : F) (c : HermitianModelClass F),
      IsTwistedCMSecantClass f h q c ↔ IsTwistedCMSecantClass 1 h (q * f ^ 2) c

/-- **All-Lattices Saller Theorem 6.7** (`DOI: 10.5281/zenodo.23682740, pp. 34–35`),
removing the local-splitting hypothesis via `saller_conjecture_6_10`. -/
def Claim.saller_theorem_6_7_all_lattices : Prop :=
  ∀ {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F), 0 < L.varpi →
    ∀ (f h : F), f ≠ 0 → ∀ (q : ℚ), 0 < q →
    ∀ (c : HermitianModelClass F),
      IsTwistedRationalSecantOffPlanes f h q c →
      c.IsIntegralOn L →
      ∃ a' b' : ℕ,
        1 ≤ a' ∧ 1 ≤ b' ∧
        (NumberField.discr F).natAbs ∣ a' * b' ∧
        c.mukaiSelfPairing L = (2 * (a' + b') : ℝ) ∧
        (12 : ℝ) ≤ c.mukaiSelfPairing L

/-- **All-Lattices Saller Theorem 6.13** (`DOI: 10.5281/zenodo.23682740, p. 37`),
removing the local-splitting hypothesis via `saller_conjecture_6_10`. -/
def Claim.saller_theorem_6_13_all_lattices : Prop :=
  ∀ {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F), 0 < L.varpi →
    ∀ (f h q : F), f ≠ 0 →
    0 < L.σ₁ q → 0 < L.σ₂ q →
    (∀ r : ℚ, L.σ₁ (q * qConj q) ≠ (r : ℝ) ^ 2) →
    ∀ (c : HermitianModelClass F), c.mat ≠ 0 →
      IsTwistedCMSecantClass f h q c →
      c.IsIntegralOn L →
      (∃ m : ℤ, c.mukaiSelfPairing L = (2 * m : ℝ)) ∧
      (∃ k : ℤ, 1 ≤ k ∧ c.quarticInvariant L = (4 * NumberField.discr F * k : ℝ)) ∧
      4 * Real.sqrt (NumberField.discr F : ℝ) ≤ c.mukaiSelfPairing L ∧
      (10 : ℝ) ≤ c.mukaiSelfPairing L

end TruthMines.Results.RMQuarticDivisibility
