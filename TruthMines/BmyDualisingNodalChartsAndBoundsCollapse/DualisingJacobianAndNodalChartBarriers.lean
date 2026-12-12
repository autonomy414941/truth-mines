import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Unramified.Basic

set_option autoImplicit false

/-!
# Complete-Intersection Dualising Jacobians, `NodeRing` Unramified Charts, and the Cusp Barrier

Formalizes and proves unconditional differential-algebraic structure theorems and singularity
separation barriers for the local nodal chart architecture (`jacobianWith`, `IsDualising`,
`IsNodal`, `PlaneRing`, `NodeRing`) in Levent Alpöge's `BogomolovMiyaokaYau.lean` (December 7,
2026 41-statement archive, lines 83–122 and 214).

## Main Verified Theorems

1. **Universal Complete-Intersection Jacobian Derivation & Presentation Uniqueness**:
   - `alpogeJacobianDerivation`: for every commutative ring `A`, `n : ℕ`, and tuple of relations
     `f : Fin n → MvPolynomial (Fin (n + 1)) A`, `p ↦ alpogeJacobianWith f p` is an `A`-derivation
     on `MvPolynomial (Fin (n + 1)) A`.
   - `alpogeJacobianWith_relation_eq_zero` & `alpogeJacobianWith_mem_ideal_span`:
     `alpogeJacobianWith f (f k) = 0` for every `k : Fin n`, and `Ideal.span (Set.range f)` is
     `alpogeJacobianWith f`-invariant.
   - `presentationDualisingDerivation`, `alpogeIsDualising_presentationDualisingDerivation`, and
     `existsUnique_derivation_of_presentation`: every complete-intersection presentation
     `P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)` induces a unique `A`-derivation
     `δ : Derivation A B B` satisfying `∀ p, δ (aeval P.val p) = aeval P.val (alpogeJacobianWith P.relation p)`.
2. **Unconditional `IsDualising ∧ IsNodal` Theorem on Every `NodeRing b`**:
   - `nodeRing_isDualising_and_isNodal`: over **every** commutative ring `A` and for **every**
     parameter `b : A`, `AlpogeNodeRing b = A[X₀, X₁] / (X₀ X₁ - b)` carries an explicit
     `A`-derivation `nodeRingDualisingDerivation b` satisfying both `AlpogeIsDualising` and
     `AlpogeIsNodal`.
3. **All-Characteristic Cusp Barrier to `IsDualising → IsNodal` & Separate Cusp Witnesses (`AlpogeCuspRing k`)**:
   - `not_alpogeIsNodal_smul_cuspDualisingDerivation`: over **every** nontrivial commutative ring
     `k` and for **every** multiplier `c : AlpogeCuspRing k`, `¬ AlpogeIsNodal (c • cuspDualisingDerivation k)`
     on `AlpogeCuspRing k = k[X₀, X₁] / (X₀² - X₁³)` via an explicit `DualNumber k`-valued
     Kähler differential obstruction (refuting `AlpogeIsDualising → AlpogeIsNodal`).
   - `alpogeIsNodal_cuspEulerDerivation` & `cuspRing_separates_isDualising_and_isNodal`: whenever
     `IsUnit (6 : k)` (in particular over every characteristic-zero field), the weighted Euler
     derivation `3 X₀ ∂₀ + 2 X₁ ∂₁` on `AlpogeCuspRing k` **is** `AlpogeIsNodal`, showing that
     `AlpogeCuspRing k` admits each predicate `AlpogeIsDualising` and `AlpogeIsNodal` separately
     (while leaving open whether another complete-intersection presentation realizes
     `cuspEulerDerivation k` as `AlpogeIsDualising`).
-/

namespace TruthMines.BmyDualisingNodalChartsAndBoundsCollapse

open MvPolynomial Matrix

/-! ## 1. Verbatim `BogomolovMiyaokaYau` dualising / nodal chart definitions -/

/-- Verbatim `BogomolovMiyaokaYau.Arithmetic.SmoothCurve.jacobianWith` (line 86):
`det (∂_j (Fin.cons p f)_i)_{0 ≤ i, j ≤ n}`. -/
noncomputable def alpogeJacobianWith {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1)) A :=
  (Matrix.of fun i j : Fin (n + 1) =>
    MvPolynomial.pderiv j (Fin.cons (α := fun _ => MvPolynomial (Fin (n + 1)) A) p f i)).det

/-- Verbatim `BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsDualising` (line 89). -/
def AlpogeIsDualising {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (δ : Derivation A B B) : Prop :=
  ∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
    ∀ p : MvPolynomial (Fin (n + 1)) A,
      δ (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (alpogeJacobianWith P.relation p)

/-- Verbatim `BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsNodal` (line 92). -/
def AlpogeIsNodal {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (δ : Derivation A B B) : Prop :=
  Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ))

/-- Verbatim `BogomolovMiyaokaYau.Arithmetic.SmoothCurve.PlaneRing` (line 102). -/
abbrev AlpogePlaneRing {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A) : Type :=
  MvPolynomial (Fin 2) A ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin 2) A))

/-- Verbatim `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeRing` (line 214). -/
abbrev AlpogeNodeRing {A : Type} [CommRing A] (b : A) : Type :=
  AlpogePlaneRing (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b)

/-- Defining polynomial `X₀² - X₁³` of the planar cusp. -/
noncomputable def cuspRelation (k : Type) [CommRing k] : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3

/-- Planar cusp algebra `k[X₀, X₁] / (X₀² - X₁³)`. -/
abbrev AlpogeCuspRing (k : Type) [CommRing k] : Type :=
  AlpogePlaneRing (cuspRelation k)

/-! ## 2. Complete-intersection `jacobianWith` derivation & `Algebra.Presentation` uniqueness -/

private noncomputable def jacobianBaseMatrix {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
  Matrix.of fun i j : Fin (n + 1) =>
    MvPolynomial.pderiv j (Fin.cons (α := fun _ => MvPolynomial (Fin (n + 1)) A) 0 f i)

private theorem jacobianMatrix_eq_updateRow {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    (Matrix.of fun i j : Fin (n + 1) =>
      MvPolynomial.pderiv j (Fin.cons (α := fun _ => MvPolynomial (Fin (n + 1)) A) p f i)) =
    (jacobianBaseMatrix f).updateRow 0 (fun j => MvPolynomial.pderiv j p) := by
  ext i j
  refine Fin.cases ?_ ?_ i
  · simp [jacobianBaseMatrix]
  · intro k
    simp [jacobianBaseMatrix, Fin.succ_ne_zero]

/-- `alpogeJacobianWith f` vanishes on every scalar `C a`. -/
theorem alpogeJacobianWith_C {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A) (a : A) :
    alpogeJacobianWith f (MvPolynomial.C a) = 0 := by
  unfold alpogeJacobianWith
  rw [jacobianMatrix_eq_updateRow]
  have hzero : (fun j : Fin (n + 1) => MvPolynomial.pderiv j (MvPolynomial.C a)) =
      (0 : Fin (n + 1) → MvPolynomial (Fin (n + 1)) A) := by
    funext j
    rw [← MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.pderiv j).map_algebraMap a
  rw [hzero]
  simpa using Matrix.det_updateRow_smul (jacobianBaseMatrix f) 0 (0 : MvPolynomial (Fin (n + 1)) A)
    (0 : Fin (n + 1) → MvPolynomial (Fin (n + 1)) A)

/-- Additivity of `alpogeJacobianWith f`. -/
theorem alpogeJacobianWith_add {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p q : MvPolynomial (Fin (n + 1)) A) :
    alpogeJacobianWith f (p + q) = alpogeJacobianWith f p + alpogeJacobianWith f q := by
  unfold alpogeJacobianWith
  rw [jacobianMatrix_eq_updateRow f (p + q), jacobianMatrix_eq_updateRow f p,
      jacobianMatrix_eq_updateRow f q]
  have hrow : (fun j : Fin (n + 1) => MvPolynomial.pderiv j (p + q)) =
      (fun j => MvPolynomial.pderiv j p) + (fun j => MvPolynomial.pderiv j q) := by
    funext j
    exact map_add (MvPolynomial.pderiv j) p q
  rw [hrow, Matrix.det_updateRow_add]

/-- `A`-linearity of `alpogeJacobianWith f`. -/
theorem alpogeJacobianWith_smul {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (a : A) (p : MvPolynomial (Fin (n + 1)) A) :
    alpogeJacobianWith f (a • p) = a • alpogeJacobianWith f p := by
  unfold alpogeJacobianWith
  rw [jacobianMatrix_eq_updateRow f (a • p), jacobianMatrix_eq_updateRow f p]
  have hrow : (fun j : Fin (n + 1) => MvPolynomial.pderiv j (a • p)) =
      (MvPolynomial.C a : MvPolynomial (Fin (n + 1)) A) • (fun j => MvPolynomial.pderiv j p) := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, Derivation.map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [hrow, Matrix.det_updateRow_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Leibniz product rule for `alpogeJacobianWith f`. -/
theorem alpogeJacobianWith_mul {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p q : MvPolynomial (Fin (n + 1)) A) :
    alpogeJacobianWith f (p * q) =
      p * alpogeJacobianWith f q + q * alpogeJacobianWith f p := by
  unfold alpogeJacobianWith
  rw [jacobianMatrix_eq_updateRow f (p * q), jacobianMatrix_eq_updateRow f p,
      jacobianMatrix_eq_updateRow f q]
  have hrow : (fun j : Fin (n + 1) => MvPolynomial.pderiv j (p * q)) =
      p • (fun j => MvPolynomial.pderiv j q) + q • (fun j => MvPolynomial.pderiv j p) := by
    funext j
    simp [Derivation.leibniz, smul_eq_mul]
  rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]

/-- **Universal Complete-Intersection Jacobian Derivation**:
`alpogeJacobianWith f` is an `A`-derivation on `MvPolynomial (Fin (n + 1)) A` for every
`f : Fin n → MvPolynomial (Fin (n + 1)) A`. -/
noncomputable def alpogeJacobianDerivation {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A) :
    Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A) where
  toFun := alpogeJacobianWith f
  map_add' := alpogeJacobianWith_add f
  map_smul' := alpogeJacobianWith_smul f
  map_one_eq_zero' := by simpa using alpogeJacobianWith_C f 1
  leibniz' p q := by
    change alpogeJacobianWith f (p * q) =
      p * alpogeJacobianWith f q + q * alpogeJacobianWith f p
    exact alpogeJacobianWith_mul f p q

/-- `alpogeJacobianWith f` vanishes identically on each defining relation `f k`. -/
theorem alpogeJacobianWith_relation_eq_zero {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A) (k : Fin n) :
    alpogeJacobianWith f (f k) = 0 := by
  unfold alpogeJacobianWith
  refine Matrix.det_zero_of_row_eq (i := (0 : Fin (n + 1))) (j := k.succ)
    (Fin.succ_ne_zero k).symm ?_
  ext j
  simp

/-- The relation ideal `Ideal.span (Set.range f)` is stable under `alpogeJacobianWith f`. -/
theorem alpogeJacobianWith_mem_ideal_span {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    {r : MvPolynomial (Fin (n + 1)) A}
    (hr : r ∈ Ideal.span (Set.range f)) :
    alpogeJacobianWith f r ∈ Ideal.span (Set.range f) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨k, rfl⟩
    rw [alpogeJacobianWith_relation_eq_zero]
    exact Submodule.zero_mem _
  · change alpogeJacobianDerivation f 0 ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [alpogeJacobianWith_add]
    exact Submodule.add_mem _ hx hy
  · intro c x hx hJx
    change alpogeJacobianWith f (c * x) ∈ Ideal.span (Set.range f)
    rw [alpogeJacobianWith_mul]
    exact Submodule.add_mem _ (Ideal.mul_mem_left _ c hJx)
      (Ideal.mul_mem_right (alpogeJacobianWith f c) _ hx)

private theorem presentation_aeval_jacobian_congr {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {n : ℕ} (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))
    (p q : MvPolynomial (Fin (n + 1)) A)
    (hpq : MvPolynomial.aeval P.val p = MvPolynomial.aeval P.val q) :
    MvPolynomial.aeval P.val (alpogeJacobianWith P.relation p) =
      MvPolynomial.aeval P.val (alpogeJacobianWith P.relation q) := by
  have hker : p - q ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val, RingHom.mem_ker, map_sub, hpq,
        sub_self]
  have hJker : alpogeJacobianWith P.relation (p - q) ∈ RingHom.ker (MvPolynomial.aeval P.val) := by
    rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker]
    exact alpogeJacobianWith_mem_ideal_span P.relation hker
  rw [RingHom.mem_ker] at hJker
  have hsub : alpogeJacobianWith P.relation (p - q) =
      alpogeJacobianWith P.relation p - alpogeJacobianWith P.relation q :=
    map_sub (alpogeJacobianDerivation P.relation) p q
  rw [hsub, map_sub] at hJker
  exact sub_eq_zero.mp hJker

/-- Canonical `A`-derivation on `B` induced by any complete-intersection presentation
`P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)`. -/
noncomputable def presentationDualisingDerivation {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {n : ℕ} (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) :
    Derivation A B B where
  toFun b := MvPolynomial.aeval P.val (alpogeJacobianWith P.relation (P.σ b))
  map_add' b₁ b₂ := by
    have h := presentation_aeval_jacobian_congr P (P.σ (b₁ + b₂)) (P.σ b₁ + P.σ b₂) (by
      rw [map_add, P.aeval_val_σ, P.aeval_val_σ, P.aeval_val_σ])
    rw [h, alpogeJacobianWith_add, map_add]
  map_smul' a b := by
    change MvPolynomial.aeval P.val (alpogeJacobianWith P.relation (P.σ (a • b))) =
      a • MvPolynomial.aeval P.val (alpogeJacobianWith P.relation (P.σ b))
    have h := presentation_aeval_jacobian_congr P (P.σ (a • b)) (a • P.σ b) (by
      rw [map_smul, P.aeval_val_σ, P.aeval_val_σ])
    rw [h, alpogeJacobianWith_smul, map_smul]
  map_one_eq_zero' := by
    change MvPolynomial.aeval P.val (alpogeJacobianWith P.relation (P.σ 1)) = 0
    have h := presentation_aeval_jacobian_congr P (P.σ 1) 1 (by
      rw [map_one, P.aeval_val_σ])
    rw [h]
    change MvPolynomial.aeval P.val (alpogeJacobianDerivation P.relation 1) = 0
    rw [Derivation.map_one_eq_zero, map_zero]
  leibniz' b₁ b₂ := by
    change MvPolynomial.aeval P.val (alpogeJacobianWith P.relation (P.σ (b₁ * b₂))) =
      b₁ * MvPolynomial.aeval P.val (alpogeJacobianWith P.relation (P.σ b₂)) +
        b₂ * MvPolynomial.aeval P.val (alpogeJacobianWith P.relation (P.σ b₁))
    have h := presentation_aeval_jacobian_congr P (P.σ (b₁ * b₂)) (P.σ b₁ * P.σ b₂) (by
      rw [map_mul, P.aeval_val_σ, P.aeval_val_σ, P.aeval_val_σ])
    rw [h, alpogeJacobianWith_mul, map_add, map_mul, map_mul, P.aeval_val_σ, P.aeval_val_σ]

/-- Evaluation law of `presentationDualisingDerivation P` on `aeval P.val p`. -/
theorem presentationDualisingDerivation_aeval {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {n : ℕ} (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))
    (p : MvPolynomial (Fin (n + 1)) A) :
    presentationDualisingDerivation P (MvPolynomial.aeval P.val p) =
      MvPolynomial.aeval P.val (alpogeJacobianWith P.relation p) :=
  presentation_aeval_jacobian_congr P (P.σ (MvPolynomial.aeval P.val p)) p (P.aeval_val_σ _)

/-- Every complete-intersection presentation `P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)`
certifies `AlpogeIsDualising (presentationDualisingDerivation P)`. -/
theorem alpogeIsDualising_presentationDualisingDerivation {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {n : ℕ} (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) :
    AlpogeIsDualising (presentationDualisingDerivation P) :=
  ⟨n, P, presentationDualisingDerivation_aeval P⟩

/-- **Existence and Uniqueness of the Dualising Derivation Attached to a Presentation**:
for every `P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)`, `presentationDualisingDerivation P`
is the unique `A`-derivation on `B` satisfying `P`'s Jacobian formula. -/
theorem existsUnique_derivation_of_presentation {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] {n : ℕ} (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) :
    ∃! δ : Derivation A B B,
      ∀ p : MvPolynomial (Fin (n + 1)) A,
        δ (MvPolynomial.aeval P.val p) =
          MvPolynomial.aeval P.val (alpogeJacobianWith P.relation p) := by
  refine ⟨presentationDualisingDerivation P, presentationDualisingDerivation_aeval P, ?_⟩
  intro δ hδ
  ext b
  calc δ b = δ (MvPolynomial.aeval P.val (P.σ b)) := by rw [P.aeval_val_σ]
    _ = MvPolynomial.aeval P.val (alpogeJacobianWith P.relation (P.σ b)) := hδ (P.σ b)
    _ = presentationDualisingDerivation P b := rfl

/-! ## 3. Planar hypersurface `PlaneRing g` presentation & explicit `2 × 2` Jacobian formula -/

/-- Explicit `2 × 2` Jacobian determinant formula for a single planar relation `g`. -/
theorem alpogeJacobianWith_fin_one_eq {A : Type} [CommRing A]
    (g p : MvPolynomial (Fin 2) A) :
    alpogeJacobianWith (![g]) p =
      MvPolynomial.pderiv 0 p * MvPolynomial.pderiv 1 g -
        MvPolynomial.pderiv 1 p * MvPolynomial.pderiv 0 g := by
  unfold alpogeJacobianWith
  rw [Matrix.det_fin_two]
  rfl

private theorem planeRing_aeval_eq_mkₐ {A : Type} [CommRing A]
    (g : MvPolynomial (Fin 2) A) :
    MvPolynomial.aeval
        (fun j : Fin 2 =>
          Ideal.Quotient.mk (Ideal.span ({g} : Set (MvPolynomial (Fin 2) A))) (MvPolynomial.X j)) =
      Ideal.Quotient.mkₐ A (Ideal.span ({g} : Set (MvPolynomial (Fin 2) A))) := by
  ext j
  simp

/-- Canonical complete-intersection presentation `A[X₀, X₁] / (g)` of `AlpogePlaneRing g`. -/
noncomputable def planeRingPresentation {A : Type} [CommRing A]
    (g : MvPolynomial (Fin 2) A) :
    Algebra.Presentation A (AlpogePlaneRing g) (Fin 2) (Fin 1) where
  toGenerators := Algebra.Generators.ofSurjective
    (fun j => Ideal.Quotient.mk (Ideal.span ({g} : Set (MvPolynomial (Fin 2) A))) (MvPolynomial.X j))
    (by
      rw [planeRing_aeval_eq_mkₐ g]
      exact Ideal.Quotient.mk_surjective)
  relation := ![g]
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val]
    change Ideal.span (Set.range ![g]) =
      RingHom.ker (MvPolynomial.aeval (fun j : Fin 2 =>
        Ideal.Quotient.mk (Ideal.span ({g} : Set (MvPolynomial (Fin 2) A)))
          (MvPolynomial.X j))).toRingHom
    have hrange : Set.range (![g] : Fin 1 → MvPolynomial (Fin 2) A) = {g} := by
      ext q
      simp
    rw [hrange, planeRing_aeval_eq_mkₐ g]
    ext p
    simp

/-- Canonical dualising derivation on `AlpogePlaneRing g`. -/
noncomputable def planeRingDualisingDerivation {A : Type} [CommRing A]
    (g : MvPolynomial (Fin 2) A) :
    Derivation A (AlpogePlaneRing g) (AlpogePlaneRing g) :=
  presentationDualisingDerivation (planeRingPresentation g)

/-- `planeRingDualisingDerivation g` satisfies `AlpogeIsDualising`. -/
theorem alpogeIsDualising_planeRingDualisingDerivation {A : Type} [CommRing A]
    (g : MvPolynomial (Fin 2) A) :
    AlpogeIsDualising (planeRingDualisingDerivation g) :=
  alpogeIsDualising_presentationDualisingDerivation (planeRingPresentation g)

/-- Explicit action of `planeRingDualisingDerivation g` on `Ideal.Quotient.mk _ p`. -/
theorem planeRingDualisingDerivation_mk {A : Type} [CommRing A]
    (g p : MvPolynomial (Fin 2) A) :
    planeRingDualisingDerivation g
        (Ideal.Quotient.mk (Ideal.span ({g} : Set (MvPolynomial (Fin 2) A))) p) =
      Ideal.Quotient.mk (Ideal.span ({g} : Set (MvPolynomial (Fin 2) A)))
        (MvPolynomial.pderiv 0 p * MvPolynomial.pderiv 1 g -
          MvPolynomial.pderiv 1 p * MvPolynomial.pderiv 0 g) := by
  have hval : (planeRingPresentation g).val =
      (fun j : Fin 2 =>
        Ideal.Quotient.mk (Ideal.span ({g} : Set (MvPolynomial (Fin 2) A))) (MvPolynomial.X j)) :=
    rfl
  have haeval : MvPolynomial.aeval (planeRingPresentation g).val =
      Ideal.Quotient.mkₐ A (Ideal.span ({g} : Set (MvPolynomial (Fin 2) A))) := by
    rw [hval, planeRing_aeval_eq_mkₐ g]
  have hp : Ideal.Quotient.mk (Ideal.span ({g} : Set (MvPolynomial (Fin 2) A))) p =
      MvPolynomial.aeval (planeRingPresentation g).val p := by
    rw [haeval, Ideal.Quotient.mkₐ_eq_mk]
  calc planeRingDualisingDerivation g
        (Ideal.Quotient.mk (Ideal.span ({g} : Set (MvPolynomial (Fin 2) A))) p)
      = presentationDualisingDerivation (planeRingPresentation g)
          (MvPolynomial.aeval (planeRingPresentation g).val p) :=
            congrArg (planeRingDualisingDerivation g) hp
    _ = MvPolynomial.aeval (planeRingPresentation g).val
          (alpogeJacobianWith (planeRingPresentation g).relation p) :=
            presentationDualisingDerivation_aeval (planeRingPresentation g) p
    _ = Ideal.Quotient.mk (Ideal.span ({g} : Set (MvPolynomial (Fin 2) A)))
          (alpogeJacobianWith (![g]) p) := by
            change MvPolynomial.aeval (planeRingPresentation g).val
              (alpogeJacobianWith (![g]) p) = _
            rw [haeval, Ideal.Quotient.mkₐ_eq_mk]
    _ = _ := by rw [alpogeJacobianWith_fin_one_eq]

/-! ## 4. Unconditional `IsDualising ∧ IsNodal` on `AlpogeNodeRing b` (`X₀ X₁ - b = 0`) -/

/-- Canonical dualising derivation on `AlpogeNodeRing b = A[X₀, X₁] / (X₀ X₁ - b)`. -/
noncomputable def nodeRingDualisingDerivation {A : Type} [CommRing A] (b : A) :
    Derivation A (AlpogeNodeRing b) (AlpogeNodeRing b) :=
  planeRingDualisingDerivation (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b)

/-- Whenever `algebraMap A (B ⧸ Ideal.span (Set.range δ))` is surjective, `δ` satisfies
`AlpogeIsNodal δ`. -/
theorem alpogeIsNodal_of_algebraMap_surjective {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] (δ : Derivation A B B)
    (hsurj : Function.Surjective
      (algebraMap A (B ⧸ Ideal.span (Set.range δ)))) :
    AlpogeIsNodal δ := by
  unfold AlpogeIsNodal
  exact Algebra.FormallyUnramified.of_surjective (Algebra.ofId A (B ⧸ Ideal.span (Set.range δ)))
    hsurj

/-- On `AlpogeNodeRing b`, `nodeRingDualisingDerivation b` maps `X̄₀ ↦ X̄₀` and `X̄₁ ↦ -X̄₁`. -/
theorem nodeRingDualisingDerivation_X {A : Type} [CommRing A] (b : A) :
    let I := Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b} :
      Set (MvPolynomial (Fin 2) A))
    nodeRingDualisingDerivation b (Ideal.Quotient.mk I (MvPolynomial.X 0)) =
        Ideal.Quotient.mk I (MvPolynomial.X 0) ∧
      nodeRingDualisingDerivation b (Ideal.Quotient.mk I (MvPolynomial.X 1)) =
        -Ideal.Quotient.mk I (MvPolynomial.X 1) := by
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · unfold nodeRingDualisingDerivation
    rw [planeRingDualisingDerivation_mk]
    congr 1
    simp [MvPolynomial.pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne, hne01, hne10]
  · unfold nodeRingDualisingDerivation
    rw [planeRingDualisingDerivation_mk, ← map_neg (Ideal.Quotient.mk _)]
    congr 1
    simp [MvPolynomial.pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne, hne01, hne10]

/-- **Unconditional `NodeRing` Chart Theorem**:
over **every** commutative ring `A` and for **every** `b : A`, `nodeRingDualisingDerivation b`
satisfies both `AlpogeIsDualising` and `AlpogeIsNodal` on `AlpogeNodeRing b`. -/
theorem nodeRing_isDualising_and_isNodal {A : Type} [CommRing A] (b : A) :
    AlpogeIsDualising (nodeRingDualisingDerivation b) ∧
    AlpogeIsNodal (nodeRingDualisingDerivation b) := by
  refine ⟨alpogeIsDualising_planeRingDualisingDerivation _, ?_⟩
  apply alpogeIsNodal_of_algebraMap_surjective
  obtain ⟨hX0, hX1⟩ := nodeRingDualisingDerivation_X b
  have hmk0_mem : Ideal.Quotient.mk
      (Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b} :
        Set (MvPolynomial (Fin 2) A))) (MvPolynomial.X 0) ∈
      Ideal.span (Set.range (nodeRingDualisingDerivation b)) := by
    rw [← hX0]
    exact Ideal.subset_span ⟨_, rfl⟩
  have hmk1_mem : Ideal.Quotient.mk
      (Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b} :
        Set (MvPolynomial (Fin 2) A))) (MvPolynomial.X 1) ∈
      Ideal.span (Set.range (nodeRingDualisingDerivation b)) := by
    have hneg : -Ideal.Quotient.mk
        (Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b} :
          Set (MvPolynomial (Fin 2) A))) (MvPolynomial.X 1) ∈
        Ideal.span (Set.range (nodeRingDualisingDerivation b)) := by
      rw [← hX1]
      exact Ideal.subset_span ⟨_, rfl⟩
    simpa using (Ideal.span (Set.range (nodeRingDualisingDerivation b))).neg_mem hneg
  intro q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, rfl⟩
  | add r₁ r₂ hr₁ hr₂ =>
      obtain ⟨a₁, ha₁⟩ := hr₁
      obtain ⟨a₂, ha₂⟩ := hr₂
      refine ⟨a₁ + a₂, ?_⟩
      rw [map_add, map_add, map_add, ha₁, ha₂]
  | mul_X r₁ idx _ =>
      refine ⟨0, ?_⟩
      rw [map_zero, map_mul, map_mul]
      have hz : Ideal.Quotient.mk (Ideal.span (Set.range (nodeRingDualisingDerivation b)))
          (Ideal.Quotient.mk
            (Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b} :
              Set (MvPolynomial (Fin 2) A))) (MvPolynomial.X idx)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        fin_cases idx
        · exact hmk0_mem
        · exact hmk1_mem
      rw [hz, mul_zero]

/-! ## 5. All-characteristic semistable cusp separation barrier (`X₀² - X₁³ = 0`) -/

/-- Canonical planar dualising derivation on `AlpogeCuspRing k = k[X₀, X₁] / (X₀² - X₁³)`. -/
noncomputable def cuspDualisingDerivation (k : Type) [CommRing k] :
    Derivation k (AlpogeCuspRing k) (AlpogeCuspRing k) :=
  planeRingDualisingDerivation (cuspRelation k)

/-- `cuspDualisingDerivation k` satisfies `AlpogeIsDualising` over every `CommRing k`. -/
theorem alpogeIsDualising_cuspDualisingDerivation (k : Type) [CommRing k] :
    AlpogeIsDualising (cuspDualisingDerivation k) :=
  alpogeIsDualising_planeRingDualisingDerivation (cuspRelation k)

/-- Explicit Jacobian polynomial of `cuspRelation k = X₀² - X₁³`:
`alpogeJacobianWith ![cuspRelation k] p = -(3 X₁² ∂₀ p + 2 X₀ ∂₁ p)`. -/
theorem cusp_jacobian_eq {k : Type} [CommRing k] (p : MvPolynomial (Fin 2) k) :
    alpogeJacobianWith (![cuspRelation k]) p =
      -(3 * MvPolynomial.X 1 ^ 2 * MvPolynomial.pderiv 0 p +
        2 * MvPolynomial.X 0 * MvPolynomial.pderiv 1 p) := by
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  rw [alpogeJacobianWith_fin_one_eq]
  have hd0 : MvPolynomial.pderiv (0 : Fin 2) (cuspRelation k) = 2 * MvPolynomial.X 0 := by
    unfold cuspRelation
    simp only [map_sub, pow_succ, pow_zero, one_mul, Derivation.leibniz, smul_eq_mul,
      MvPolynomial.pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne hne10]
    ring
  have hd1 : MvPolynomial.pderiv (1 : Fin 2) (cuspRelation k) = -(3 * MvPolynomial.X 1 ^ 2) := by
    unfold cuspRelation
    simp only [map_sub, pow_succ, pow_zero, one_mul, Derivation.leibniz, smul_eq_mul,
      MvPolynomial.pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne hne01]
    ring
  rw [hd0, hd1]
  ring

/-- **All-Characteristic Semistable Cusp Barrier**:
over **every** nontrivial commutative ring `k` (`[CommRing k] [Nontrivial k]`) and for **every**
multiplier `c : AlpogeCuspRing k`, `c • cuspDualisingDerivation k` fails `AlpogeIsNodal`,
proved via two distinct square-zero lifts `Q →ₐ[k] DualNumber k` agreeing modulo `(ε)`. -/
theorem not_alpogeIsNodal_smul_cuspDualisingDerivation (k : Type) [CommRing k] [Nontrivial k]
    (c : AlpogeCuspRing k) :
    ¬ AlpogeIsNodal (c • cuspDualisingDerivation k) := by
  intro hNodal
  have : Algebra.FormallyUnramified k
      (AlpogeCuspRing k ⧸ Ideal.span (Set.range (c • cuspDualisingDerivation k))) := hNodal
  let I_cusp : Ideal (MvPolynomial (Fin 2) k) := Ideal.span ({cuspRelation k} : Set _)
  have heps_sq : (DualNumber.eps : DualNumber k) ^ 2 = 0 := by
    rw [sq, DualNumber.eps_mul_eps]
  have heps_cube : (DualNumber.eps : DualNumber k) ^ 3 = 0 := by
    rw [pow_succ, heps_sq, zero_mul]
  let ev₁ : MvPolynomial (Fin 2) k →ₐ[k] DualNumber k :=
    MvPolynomial.aeval (![(0 : DualNumber k), DualNumber.eps])
  let ev₀ : MvPolynomial (Fin 2) k →ₐ[k] DualNumber k :=
    MvPolynomial.aeval (![(0 : DualNumber k), 0])
  have hev₁_g : ev₁ (cuspRelation k) = 0 := by
    dsimp [ev₁, cuspRelation]
    rw [map_sub, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        zero_pow (by decide), heps_cube, sub_self]
  have hev₀_g : ev₀ (cuspRelation k) = 0 := by
    dsimp [ev₀, cuspRelation]
    rw [map_sub, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        zero_pow (by decide), zero_pow (by decide), sub_self]
  let φ₁ : AlpogeCuspRing k →ₐ[k] DualNumber k :=
    Ideal.Quotient.liftₐ I_cusp ev₁ (by
      intro r hr
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨q, rfl⟩
      rw [map_mul, hev₁_g, zero_mul])
  let φ₀ : AlpogeCuspRing k →ₐ[k] DualNumber k :=
    Ideal.Quotient.liftₐ I_cusp ev₀ (by
      intro r hr
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨q, rfl⟩
      rw [map_mul, hev₀_g, zero_mul])
  have hφ₁_jac : ∀ p : MvPolynomial (Fin 2) k,
      φ₁ (cuspDualisingDerivation k (Ideal.Quotient.mk I_cusp p)) = 0 := by
    intro p
    unfold cuspDualisingDerivation
    rw [planeRingDualisingDerivation_mk, ← alpogeJacobianWith_fin_one_eq, cusp_jacobian_eq]
    change ev₁ (-(3 * MvPolynomial.X 1 ^ 2 * MvPolynomial.pderiv 0 p +
      2 * MvPolynomial.X 0 * MvPolynomial.pderiv 1 p)) = 0
    dsimp [ev₁]
    simp [heps_sq]
  have hφ₀_jac : ∀ p : MvPolynomial (Fin 2) k,
      φ₀ (cuspDualisingDerivation k (Ideal.Quotient.mk I_cusp p)) = 0 := by
    intro p
    unfold cuspDualisingDerivation
    rw [planeRingDualisingDerivation_mk, ← alpogeJacobianWith_fin_one_eq, cusp_jacobian_eq]
    change ev₀ (-(3 * MvPolynomial.X 1 ^ 2 * MvPolynomial.pderiv 0 p +
      2 * MvPolynomial.X 0 * MvPolynomial.pderiv 1 p)) = 0
    dsimp [ev₀]
    simp
  let f₁ : (AlpogeCuspRing k ⧸ Ideal.span (Set.range (c • cuspDualisingDerivation k))) →ₐ[k]
      DualNumber k :=
    Ideal.Quotient.liftₐ (Ideal.span (Set.range (c • cuspDualisingDerivation k))) φ₁ (by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨z, rfl⟩
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
        change φ₁ (c * cuspDualisingDerivation k (Ideal.Quotient.mk I_cusp p)) = 0
        rw [map_mul, hφ₁_jac p, mul_zero]
      · exact map_zero φ₁
      · intro a b _ _ ha hb
        rw [map_add, ha, hb, add_zero]
      · intro r a _ ha
        rw [smul_eq_mul, map_mul, ha, mul_zero])
  let f₀ : (AlpogeCuspRing k ⧸ Ideal.span (Set.range (c • cuspDualisingDerivation k))) →ₐ[k]
      DualNumber k :=
    Ideal.Quotient.liftₐ (Ideal.span (Set.range (c • cuspDualisingDerivation k))) φ₀ (by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨z, rfl⟩
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
        change φ₀ (c * cuspDualisingDerivation k (Ideal.Quotient.mk I_cusp p)) = 0
        rw [map_mul, hφ₀_jac p, mul_zero]
      · exact map_zero φ₀
      · intro a b _ _ ha hb
        rw [map_add, ha, hb, add_zero]
      · intro r a _ ha
        rw [smul_eq_mul, map_mul, ha, mul_zero])
  let I_eps : Ideal (DualNumber k) := Ideal.span ({(DualNumber.eps : DualNumber k)} : Set _)
  have hI_sq : I_eps ^ 2 = ⊥ := by
    dsimp [I_eps]
    rw [Ideal.span_singleton_pow, heps_sq, Ideal.span_singleton_eq_bot]
  have hcomp_eq :
      (Ideal.Quotient.mkₐ k I_eps).comp f₁ = (Ideal.Quotient.mkₐ k I_eps).comp f₀ := by
    ext q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk I_eps (ev₁ p) = Ideal.Quotient.mk I_eps (ev₀ p)
    induction p using MvPolynomial.induction_on with
    | C a => simp [ev₁, ev₀]
    | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add, map_add, map_add, hp₁, hp₂]
    | mul_X p₁ idx hp₁ =>
        rw [map_mul, map_mul, map_mul, map_mul, hp₁]
        congr 1
        fin_cases idx
        · simp [ev₁, ev₀]
        · dsimp [ev₁, ev₀]
          rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
          change Ideal.Quotient.mk I_eps DualNumber.eps = Ideal.Quotient.mk I_eps 0
          rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span rfl
  have hf_eq : f₁ = f₀ :=
    Algebra.FormallyUnramified.comp_injective (R := k)
      (A := AlpogeCuspRing k ⧸ Ideal.span (Set.range (c • cuspDualisingDerivation k)))
      I_eps hI_sq hcomp_eq
  have hval := AlgHom.congr_fun hf_eq
    (Ideal.Quotient.mk (Ideal.span (Set.range (c • cuspDualisingDerivation k)))
      (Ideal.Quotient.mk I_cusp (MvPolynomial.X 1)))
  change ev₁ (MvPolynomial.X 1) = ev₀ (MvPolynomial.X 1) at hval
  dsimp [ev₁, ev₀] at hval
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hval
  have hsnd := congrArg TrivSqZeroExt.snd hval
  simp at hsnd

/-- Corollary at `c = 1`: `¬ AlpogeIsNodal (cuspDualisingDerivation k)` over every nontrivial
commutative ring `k`. -/
theorem not_alpogeIsNodal_cuspDualisingDerivation (k : Type) [CommRing k] [Nontrivial k] :
    ¬ AlpogeIsNodal (cuspDualisingDerivation k) := by
  simpa using not_alpogeIsNodal_smul_cuspDualisingDerivation k 1

private noncomputable def cuspEulerPolyDerivation (k : Type) [CommRing k] :
    Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
  (3 * MvPolynomial.X (R := k) (0 : Fin 2)) • MvPolynomial.pderiv (R := k) (0 : Fin 2) +
    (2 * MvPolynomial.X (R := k) (1 : Fin 2)) • MvPolynomial.pderiv (R := k) (1 : Fin 2)

private theorem cuspEulerPolyDerivation_rel (k : Type) [CommRing k] :
    cuspEulerPolyDerivation k (cuspRelation k) = 6 * cuspRelation k := by
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  unfold cuspEulerPolyDerivation cuspRelation
  simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, map_sub,
    pow_succ, pow_zero, one_mul, Derivation.leibniz, MvPolynomial.pderiv_X,
    Pi.single_eq_same, Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne10]
  ring

private noncomputable def cuspEulerTargetMap (k : Type) [CommRing k] :
    MvPolynomial (Fin 2) k →ₗ[k] AlpogeCuspRing k :=
  (Ideal.Quotient.mkₐ k (Ideal.span ({cuspRelation k} : Set _))).toLinearMap.comp
    (cuspEulerPolyDerivation k).toLinearMap

private theorem cuspEulerTargetMap_ker (k : Type) [CommRing k] :
    (Ideal.span ({cuspRelation k} : Set (MvPolynomial (Fin 2) k))).restrictScalars k ≤
      LinearMap.ker (cuspEulerTargetMap k) := by
  intro r hr
  rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hr
  rcases hr with ⟨q, rfl⟩
  rw [LinearMap.mem_ker]
  change Ideal.Quotient.mk (Ideal.span ({cuspRelation k} : Set _))
    (cuspEulerPolyDerivation k (cuspRelation k * q)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, cuspEulerPolyDerivation_rel k]
  exact ⟨q * 6 + cuspEulerPolyDerivation k q, by ring⟩

/-- Weighted `(3, 2)` Euler derivation `3 X₀ ∂₀ + 2 X₁ ∂₁` on `AlpogeCuspRing k`. -/
noncomputable def cuspEulerDerivation (k : Type) [CommRing k] :
    Derivation k (AlpogeCuspRing k) (AlpogeCuspRing k) where
  toLinearMap :=
    ((Ideal.span ({cuspRelation k} : Set (MvPolynomial (Fin 2) k))).restrictScalars k).liftQ
      (cuspEulerTargetMap k) (cuspEulerTargetMap_ker k)
  map_one_eq_zero' := by
    change ((Ideal.span ({cuspRelation k} : Set _)).restrictScalars k).liftQ
      (cuspEulerTargetMap k) (cuspEulerTargetMap_ker k)
      (Submodule.Quotient.mk (1 : MvPolynomial (Fin 2) k)) = 0
    rw [Submodule.liftQ_apply]
    change Ideal.Quotient.mk _ (cuspEulerPolyDerivation k (1 : MvPolynomial (Fin 2) k)) = 0
    rw [Derivation.map_one_eq_zero, map_zero]
  leibniz' x y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    change ((Ideal.span ({cuspRelation k} : Set _)).restrictScalars k).liftQ
        (cuspEulerTargetMap k) (cuspEulerTargetMap_ker k)
        (Submodule.Quotient.mk (p * q)) =
      Ideal.Quotient.mk _ p *
          ((Ideal.span ({cuspRelation k} : Set _)).restrictScalars k).liftQ
            (cuspEulerTargetMap k) (cuspEulerTargetMap_ker k) (Submodule.Quotient.mk q) +
        Ideal.Quotient.mk _ q *
          ((Ideal.span ({cuspRelation k} : Set _)).restrictScalars k).liftQ
            (cuspEulerTargetMap k) (cuspEulerTargetMap_ker k) (Submodule.Quotient.mk p)
    rw [Submodule.liftQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply]
    change Ideal.Quotient.mk _ (cuspEulerPolyDerivation k (p * q)) =
      Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ (cuspEulerPolyDerivation k q) +
        Ideal.Quotient.mk _ q * Ideal.Quotient.mk _ (cuspEulerPolyDerivation k p)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

/-- Explicit action of `cuspEulerDerivation k` on `Ideal.Quotient.mk _ p`. -/
theorem cuspEulerDerivation_mk {k : Type} [CommRing k] (p : MvPolynomial (Fin 2) k) :
    cuspEulerDerivation k
        (Ideal.Quotient.mk (Ideal.span ({cuspRelation k} : Set _)) p) =
      Ideal.Quotient.mk (Ideal.span ({cuspRelation k} : Set _))
        (cuspEulerPolyDerivation k p) := by
  change ((Ideal.span ({cuspRelation k} : Set _)).restrictScalars k).liftQ
      (cuspEulerTargetMap k) (cuspEulerTargetMap_ker k) (Submodule.Quotient.mk p) = _
  rw [Submodule.liftQ_apply]
  rfl

/-- Whenever `IsUnit (6 : k)`, `cuspEulerDerivation k` **does** satisfy `AlpogeIsNodal`,
proving that `AlpogeIsNodal` alone does not exclude planar cusps. -/
theorem alpogeIsNodal_cuspEulerDerivation {k : Type} [CommRing k] (h6 : IsUnit (6 : k)) :
    AlpogeIsNodal (cuspEulerDerivation k) := by
  apply alpogeIsNodal_of_algebraMap_surjective
  obtain ⟨u6, hu6⟩ := h6
  let I_cusp : Ideal (MvPolynomial (Fin 2) k) := Ideal.span ({cuspRelation k} : Set _)
  have h3X0 : cuspEulerDerivation k (Ideal.Quotient.mk I_cusp (MvPolynomial.X 0)) =
      algebraMap k (AlpogeCuspRing k) 3 * Ideal.Quotient.mk I_cusp (MvPolynomial.X 0) := by
    rw [cuspEulerDerivation_mk]
    change _ = Ideal.Quotient.mk I_cusp (MvPolynomial.C (3 : k)) *
      Ideal.Quotient.mk I_cusp (MvPolynomial.X 0)
    rw [← map_mul]
    congr 1
    unfold cuspEulerPolyDerivation
    simp [MvPolynomial.pderiv_X, Pi.single_eq_same, map_ofNat]
  have h2X1 : cuspEulerDerivation k (Ideal.Quotient.mk I_cusp (MvPolynomial.X 1)) =
      algebraMap k (AlpogeCuspRing k) 2 * Ideal.Quotient.mk I_cusp (MvPolynomial.X 1) := by
    rw [cuspEulerDerivation_mk]
    change _ = Ideal.Quotient.mk I_cusp (MvPolynomial.C (2 : k)) *
      Ideal.Quotient.mk I_cusp (MvPolynomial.X 1)
    rw [← map_mul]
    congr 1
    unfold cuspEulerPolyDerivation
    simp [MvPolynomial.pderiv_X, Pi.single_eq_same, map_ofNat]
  have hX0_mem : Ideal.Quotient.mk I_cusp (MvPolynomial.X 0) ∈
      Ideal.span (Set.range (cuspEulerDerivation k)) := by
    have hmem3 : algebraMap k (AlpogeCuspRing k) 3 *
        Ideal.Quotient.mk I_cusp (MvPolynomial.X 0) ∈
        Ideal.span (Set.range (cuspEulerDerivation k)) := by
      rw [← h3X0]
      exact Ideal.subset_span ⟨_, rfl⟩
    have hmem6 : algebraMap k (AlpogeCuspRing k) 6 *
        Ideal.Quotient.mk I_cusp (MvPolynomial.X 0) ∈
        Ideal.span (Set.range (cuspEulerDerivation k)) := by
      have h6eq : (6 : k) = 2 * 3 := by norm_num
      rw [h6eq, map_mul, mul_assoc]
      exact (Ideal.span (Set.range (cuspEulerDerivation k))).mul_mem_left
        (algebraMap k (AlpogeCuspRing k) 2) hmem3
    have hinv := (Ideal.span (Set.range (cuspEulerDerivation k))).mul_mem_left
      (algebraMap k (AlpogeCuspRing k) (↑u6⁻¹ : k)) hmem6
    rw [← mul_assoc, ← map_mul, ← hu6, Units.inv_mul, map_one, one_mul] at hinv
    exact hinv
  have hX1_mem : Ideal.Quotient.mk I_cusp (MvPolynomial.X 1) ∈
      Ideal.span (Set.range (cuspEulerDerivation k)) := by
    have hmem2 : algebraMap k (AlpogeCuspRing k) 2 *
        Ideal.Quotient.mk I_cusp (MvPolynomial.X 1) ∈
        Ideal.span (Set.range (cuspEulerDerivation k)) := by
      rw [← h2X1]
      exact Ideal.subset_span ⟨_, rfl⟩
    have hmem6 : algebraMap k (AlpogeCuspRing k) 6 *
        Ideal.Quotient.mk I_cusp (MvPolynomial.X 1) ∈
        Ideal.span (Set.range (cuspEulerDerivation k)) := by
      have h6eq : (6 : k) = 3 * 2 := by norm_num
      rw [h6eq, map_mul, mul_assoc]
      exact (Ideal.span (Set.range (cuspEulerDerivation k))).mul_mem_left
        (algebraMap k (AlpogeCuspRing k) 3) hmem2
    have hinv := (Ideal.span (Set.range (cuspEulerDerivation k))).mul_mem_left
      (algebraMap k (AlpogeCuspRing k) (↑u6⁻¹ : k)) hmem6
    rw [← mul_assoc, ← map_mul, ← hu6, Units.inv_mul, map_one, one_mul] at hinv
    exact hinv
  intro q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, rfl⟩
  | add r₁ r₂ hr₁ hr₂ =>
      obtain ⟨a₁, ha₁⟩ := hr₁
      obtain ⟨a₂, ha₂⟩ := hr₂
      refine ⟨a₁ + a₂, ?_⟩
      rw [map_add, map_add, map_add, ha₁, ha₂]
  | mul_X r₁ idx _ =>
      refine ⟨0, ?_⟩
      rw [map_zero, map_mul, map_mul]
      have hz : Ideal.Quotient.mk (Ideal.span (Set.range (cuspEulerDerivation k)))
          (Ideal.Quotient.mk I_cusp (MvPolynomial.X idx)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        fin_cases idx
        · exact hX0_mem
        · exact hX1_mem
      rw [hz, mul_zero]

/-- **Separate `IsDualising` and `IsNodal` Witnesses on `AlpogeCuspRing k`**:
over every characteristic-zero field `k`, `AlpogeCuspRing k` admits both an `AlpogeIsDualising`
derivation (`cuspDualisingDerivation k`) and an `AlpogeIsNodal` derivation (`cuspEulerDerivation k`),
whereas every `AlpogeCuspRing k`-multiple of `cuspDualisingDerivation k` fails `AlpogeIsNodal`
(witnessing `AlpogeIsDualising ∧ ¬ AlpogeIsNodal`, while leaving open whether another presentation
witnesses `AlpogeIsDualising (cuspEulerDerivation k)`). -/
theorem cuspRing_separates_isDualising_and_isNodal (k : Type) [Field k] [CharZero k] :
    AlpogeIsDualising (cuspDualisingDerivation k) ∧
    AlpogeIsNodal (cuspEulerDerivation k) ∧
    ∀ c : AlpogeCuspRing k, ¬ AlpogeIsNodal (c • cuspDualisingDerivation k) :=
  ⟨alpogeIsDualising_cuspDualisingDerivation k,
   alpogeIsNodal_cuspEulerDerivation (IsUnit.mk0 (6 : k) (by norm_num)),
   not_alpogeIsNodal_smul_cuspDualisingDerivation k⟩

end TruthMines.BmyDualisingNodalChartsAndBoundsCollapse
