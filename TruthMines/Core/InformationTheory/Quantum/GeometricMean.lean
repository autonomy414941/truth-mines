module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import TruthMines.Core.LinearAlgebra.Unitary

/-!
# Kubo–Ando Operator Geometric Mean and Pusz–Woronowicz Extremal Theorem

Shared matrix-inequality infrastructure for Target 2 (*Lieb concavity & strong subadditivity of von
Neumann entropy*) of the approved `quantum-many-body-info` Core track:
- The **Kubo–Ando Operator Geometric Mean** `geomMean A B = A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2}`
  built directly on Mathlib's `CFC.conjSqrt`, `CFC.sqrt`, `CFC.rpow`, and `Ring.inverse`;
- Strict positivity preservation `(geomMean A B).PosDef`, the Riccati identity
  `geomMean A B * Ring.inverse B * geomMean A B = A`, and the **Pusz–Woronowicz Extremal Theorem**
  (`0 ≤ W` and `W * Ring.inverse B * W ≤ A ⟹ W ≤ geomMean A B`);
- Quadratic-form characterization `riccati_le_iff_quadForm` (`W * Ring.inverse B * W ≤ A` iff
  `2 Re⟨x, W y⟩ ≤ Re⟨x, A x⟩ + Re⟨y, B y⟩` for all vectors `x, y`);
- **Joint Operator Monotonicity** (`geomMean_mono`) and **Joint Operator Concavity**
  (`geomMean_concave`) of `(A, B) ↦ geomMean A B` on positive-definite matrices, together with
  square-root evaluation rule `geomMean_eq_of_conjSqrt_sq` without a commutation hypothesis.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder

namespace TruthMines.Core.InformationTheory.Quantum

open TruthMines.Core.LinearAlgebra

section KuboAndoGeometricMean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Kubo–Ando Operator Geometric Mean** `A # B = A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2}`,
defined via Mathlib's continuous functional calculus `CFC.conjSqrt`, `CFC.sqrt`, and
`Ring.inverse`. -/
noncomputable def geomMean (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  CFC.conjSqrt A (CFC.sqrt (CFC.conjSqrt (Ring.inverse A) B))

theorem geomMean_nonneg (A B : Matrix ι ι ℂ) : 0 ≤ geomMean A B := by
  unfold geomMean
  simpa only [map_zero] using
    CFC.conjSqrt_le_conjSqrt (c := A) (CFC.sqrt_nonneg (CFC.conjSqrt (Ring.inverse A) B))

theorem geomMean_posSemidef (A B : Matrix ι ι ℂ) : (geomMean A B).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (geomMean_nonneg A B)

theorem geomMean_isHermitian (A B : Matrix ι ι ℂ) : (geomMean A B).IsHermitian :=
  (geomMean_posSemidef A B).isHermitian

private theorem cfc_sqrt_mul_sqrt_inverse {X : Matrix ι ι ℂ} (hX : X.PosDef) :
    CFC.sqrt X * CFC.sqrt (Ring.inverse X) = 1 := by
  rw [CFC.sqrt_ringInverse]
  exact Ring.mul_inverse_cancel _ (IsStrictlyPositive.sqrt _ hX.isStrictlyPositive).isUnit

private theorem cfc_sqrt_inverse_mul_sqrt {X : Matrix ι ι ℂ} (hX : X.PosDef) :
    CFC.sqrt (Ring.inverse X) * CFC.sqrt X = 1 := by
  rw [CFC.sqrt_ringInverse]
  exact Ring.inverse_mul_cancel _ (IsStrictlyPositive.sqrt _ hX.isStrictlyPositive).isUnit

theorem posDef_ringInverse {X : Matrix ι ι ℂ} (hX : X.PosDef) : (Ring.inverse X).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp hX.isStrictlyPositive.ringInverse

theorem posDef_conjSqrt {X Y : Matrix ι ι ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    (CFC.conjSqrt X Y).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp ((CFC.isStrictlyPositive_conjSqrt_iff X Y hX.isStrictlyPositive).mpr hY.isStrictlyPositive)

theorem geomMean_posDef {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (geomMean A B).PosDef :=
  posDef_conjSqrt hA (Matrix.isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt _ (posDef_conjSqrt (posDef_ringInverse hA) hB).isStrictlyPositive))

/-- **Riccati Equation of the Operator Geometric Mean**:
For positive-definite `A, B`, `(A # B) B⁻¹ (A # B) = A`. -/
theorem geomMean_riccati {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    geomMean A B * Ring.inverse B * geomMean A B = A := by
  let C : Matrix ι ι ℂ := CFC.conjSqrt (Ring.inverse A) B
  have hC : C.PosDef := posDef_conjSqrt (posDef_ringInverse hA) hB
  have hCinv : CFC.sqrt A * Ring.inverse B * CFC.sqrt A = Ring.inverse C := by
    change _ = Ring.inverse (CFC.conjSqrt (Ring.inverse A) B)
    rw [CFC.ringInverse_conjSqrt _ _ hA.isStrictlyPositive.ringInverse,
      Ring.inverse_inverse hA.isUnit, CFC.conjSqrt_apply]
  have hmid : CFC.sqrt C * Ring.inverse C * CFC.sqrt C = 1 := by
    have hCi_sq : CFC.sqrt (Ring.inverse C) * CFC.sqrt (Ring.inverse C) = Ring.inverse C :=
      CFC.sqrt_mul_sqrt_self _ (posDef_ringInverse hC).posSemidef.nonneg
    rw [← hCi_sq]
    calc CFC.sqrt C * (CFC.sqrt (Ring.inverse C) * CFC.sqrt (Ring.inverse C)) * CFC.sqrt C
        = (CFC.sqrt C * CFC.sqrt (Ring.inverse C)) *
            (CFC.sqrt (Ring.inverse C) * CFC.sqrt C) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [cfc_sqrt_mul_sqrt_inverse hC, cfc_sqrt_inverse_mul_sqrt hC, mul_one]
  unfold geomMean
  change (CFC.sqrt A * CFC.sqrt C * CFC.sqrt A) * Ring.inverse B *
      (CFC.sqrt A * CFC.sqrt C * CFC.sqrt A) = A
  calc CFC.sqrt A * CFC.sqrt C * CFC.sqrt A * Ring.inverse B *
          (CFC.sqrt A * CFC.sqrt C * CFC.sqrt A)
      = CFC.sqrt A * (CFC.sqrt C * (CFC.sqrt A * Ring.inverse B * CFC.sqrt A) * CFC.sqrt C) *
          CFC.sqrt A := by simp only [Matrix.mul_assoc]
    _ = CFC.sqrt A * (CFC.sqrt C * Ring.inverse C * CFC.sqrt C) * CFC.sqrt A := by rw [hCinv]
    _ = CFC.sqrt A * CFC.sqrt A := by rw [hmid, mul_one]
    _ = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg

/-- **Pusz–Woronowicz Riccati Extremal Theorem (Pusz & Woronowicz 1975)**:
If `A, B` are positive definite, `0 ≤ W`, and `W B⁻¹ W ≤ A`, then `W ≤ geomMean A B`. -/
theorem le_geomMean_of_riccati {A B W : Matrix ι ι ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hW : 0 ≤ W)
    (hRic : W * Ring.inverse B * W ≤ A) :
    W ≤ geomMean A B := by
  let C : Matrix ι ι ℂ := CFC.conjSqrt (Ring.inverse A) B
  have hC : C.PosDef := posDef_conjSqrt (posDef_ringInverse hA) hB
  let W' : Matrix ι ι ℂ := CFC.conjSqrt (Ring.inverse A) W
  have hW' : 0 ≤ W' := by
    simpa only [map_zero] using CFC.conjSqrt_le_conjSqrt (c := Ring.inverse A) hW
  have hstep1 : W' * Ring.inverse C * W' ≤ 1 := by
    have hconj := CFC.conjSqrt_le_conjSqrt (c := Ring.inverse A) hRic
    have hRHS : CFC.conjSqrt (Ring.inverse A) A = 1 :=
      CFC.conjSqrt_ringInverse_self A hA.isStrictlyPositive
    have hLHS : W' * Ring.inverse C * W' =
        CFC.conjSqrt (Ring.inverse A) (W * Ring.inverse B * W) := by
      rw [CFC.ringInverse_conjSqrt (Ring.inverse A) B hA.isStrictlyPositive.ringInverse,
        Ring.inverse_inverse hA.isUnit]
      simp only [W', CFC.conjSqrt_apply]
      calc CFC.sqrt (Ring.inverse A) * W * CFC.sqrt (Ring.inverse A) *
              (CFC.sqrt A * Ring.inverse B * CFC.sqrt A) *
              (CFC.sqrt (Ring.inverse A) * W * CFC.sqrt (Ring.inverse A))
          = CFC.sqrt (Ring.inverse A) * W *
              (CFC.sqrt (Ring.inverse A) * CFC.sqrt A) * Ring.inverse B *
              (CFC.sqrt A * CFC.sqrt (Ring.inverse A)) * W *
              CFC.sqrt (Ring.inverse A) := by simp only [Matrix.mul_assoc]
        _ = CFC.sqrt (Ring.inverse A) * (W * Ring.inverse B * W) *
              CFC.sqrt (Ring.inverse A) := by
            rw [cfc_sqrt_inverse_mul_sqrt hA, cfc_sqrt_mul_sqrt_inverse hA, mul_one, mul_one]
            simp only [Matrix.mul_assoc]
    rwa [← hLHS, hRHS] at hconj
  let Z : Matrix ι ι ℂ := CFC.conjSqrt (Ring.inverse C) W'
  have hZ : 0 ≤ Z := by
    simpa only [map_zero] using CFC.conjSqrt_le_conjSqrt (c := Ring.inverse C) hW'
  have hZ_sq : Z * Z ≤ Ring.inverse C := by
    have hconj := CFC.conjSqrt_le_conjSqrt (c := Ring.inverse C) hstep1
    have hRHS : CFC.conjSqrt (Ring.inverse C) 1 = Ring.inverse C :=
      CFC.conjSqrt_one (Ring.inverse C) (posDef_ringInverse hC).posSemidef.nonneg
    have hLHS : Z * Z = CFC.conjSqrt (Ring.inverse C) (W' * Ring.inverse C * W') := by
      have hCi_sq : CFC.sqrt (Ring.inverse C) * CFC.sqrt (Ring.inverse C) = Ring.inverse C :=
        CFC.sqrt_mul_sqrt_self _ (posDef_ringInverse hC).posSemidef.nonneg
      simp only [Z, CFC.conjSqrt_apply]
      calc CFC.sqrt (Ring.inverse C) * W' * CFC.sqrt (Ring.inverse C) *
              (CFC.sqrt (Ring.inverse C) * W' * CFC.sqrt (Ring.inverse C))
          = CFC.sqrt (Ring.inverse C) *
              (W' * (CFC.sqrt (Ring.inverse C) * CFC.sqrt (Ring.inverse C)) * W') *
              CFC.sqrt (Ring.inverse C) := by simp only [Matrix.mul_assoc]
        _ = CFC.sqrt (Ring.inverse C) * (W' * Ring.inverse C * W') *
              CFC.sqrt (Ring.inverse C) := by rw [hCi_sq]
    rwa [← hLHS, hRHS] at hconj
  have hZ_le : Z ≤ CFC.sqrt (Ring.inverse C) := by
    have hsqrt := CFC.sqrt_le_sqrt _ _ hZ_sq
    rwa [CFC.sqrt_mul_self Z hZ] at hsqrt
  have hW'_le : W' ≤ CFC.sqrt C := by
    have hconj := CFC.conjSqrt_le_conjSqrt (c := C) hZ_le
    have hLHS : CFC.conjSqrt C Z = W' :=
      CFC.conjSqrt_conjSqrt_ringInverse C W' hC.isStrictlyPositive
    have hRHS : CFC.conjSqrt C (CFC.sqrt (Ring.inverse C)) = CFC.sqrt C := by
      simp only [CFC.conjSqrt_apply]
      calc CFC.sqrt C * CFC.sqrt (Ring.inverse C) * CFC.sqrt C
          = (CFC.sqrt C * CFC.sqrt (Ring.inverse C)) * CFC.sqrt C := by simp only [Matrix.mul_assoc]
        _ = CFC.sqrt C := by rw [cfc_sqrt_mul_sqrt_inverse hC, one_mul]
    rwa [hLHS, hRHS] at hconj
  have hW_le := CFC.conjSqrt_le_conjSqrt (c := A) hW'_le
  have hLHS : CFC.conjSqrt A W' = W :=
    CFC.conjSqrt_conjSqrt_ringInverse A W hA.isStrictlyPositive
  rwa [hLHS] at hW_le

/-- **Quadratic-Form Characterization of the Riccati Inequality**:
For positive-definite `A, B` and Hermitian `W`, `W B⁻¹ W ≤ A` if and only if
`2 Re⟨x, W y⟩ ≤ Re⟨x, A x⟩ + Re⟨y, B y⟩` for all `x, y : ι → ℂ`. -/
theorem riccati_le_iff_quadForm {A B W : Matrix ι ι ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hW : W.IsHermitian) :
    W * Ring.inverse B * W ≤ A ↔
      ∀ x y : ι → ℂ,
        2 * (star x ⬝ᵥ (W *ᵥ y)).re ≤
          (star x ⬝ᵥ (A *ᵥ x)).re + (star y ⬝ᵥ (B *ᵥ y)).re := by
  let RB : Matrix ι ι ℂ := CFC.sqrt B
  let RBi : Matrix ι ι ℂ := CFC.sqrt (Ring.inverse B)
  have hRB_herm : RBᴴ = RB :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hRBi_herm : RBiᴴ = RBi :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Ring.inverse B))).isHermitian.eq
  have hRB_sq : RB * RB = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hRBi_sq : RBi * RBi = Ring.inverse B :=
    CFC.sqrt_mul_sqrt_self (Ring.inverse B) (posDef_ringInverse hB).posSemidef.nonneg
  have hRB_inv : RB * RBi = 1 := cfc_sqrt_mul_sqrt_inverse hB
  have hRBi_inv : RBi * RB = 1 := cfc_sqrt_inverse_mul_sqrt hB
  have hsquare : ∀ x y : ι → ℂ,
      (star x ⬝ᵥ (A *ᵥ x)).re + (star y ⬝ᵥ (B *ᵥ y)).re - 2 * (star x ⬝ᵥ (W *ᵥ y)).re =
        (star x ⬝ᵥ ((A - W * Ring.inverse B * W) *ᵥ x)).re +
          ∑ i : ι, ‖(RB *ᵥ y - RBi *ᵥ (W *ᵥ x)) i‖ ^ 2 := by
    intro x y
    let z : ι → ℂ := RB *ᵥ y - RBi *ᵥ (W *ᵥ x)
    have hznorm : ∑ i : ι, ‖z i‖ ^ 2 = (star z ⬝ᵥ z).re := by
      have hc : (∑ i : ι, ((‖z i‖ ^ 2 : ℝ) : ℂ)) = star z ⬝ᵥ z := by
        simp only [dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun i _ => (complex_star_mul_eq_norm_sq _).symm
      rw [← hc, ← Complex.ofReal_sum, Complex.ofReal_re]
    have hz_exp :
        star z ⬝ᵥ z =
          star y ⬝ᵥ (B *ᵥ y) + star x ⬝ᵥ ((W * Ring.inverse B * W) *ᵥ x) -
            (star (star x ⬝ᵥ (W *ᵥ y)) + star x ⬝ᵥ (W *ᵥ y)) := by
      have ht1 : star (RB *ᵥ y) ⬝ᵥ (RB *ᵥ y) = star y ⬝ᵥ (B *ᵥ y) := by
        calc star (RB *ᵥ y) ⬝ᵥ (RB *ᵥ y)
            = (star y ᵥ* RBᴴ) ⬝ᵥ (RB *ᵥ y) := by rw [Matrix.star_mulVec]
          _ = star y ⬝ᵥ (RBᴴ *ᵥ (RB *ᵥ y)) := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star y ⬝ᵥ ((RB * RB) *ᵥ y) := by rw [hRB_herm, Matrix.mulVec_mulVec]
          _ = star y ⬝ᵥ (B *ᵥ y) := by rw [hRB_sq]
      have ht2 :
          star (RBi *ᵥ (W *ᵥ x)) ⬝ᵥ (RBi *ᵥ (W *ᵥ x)) =
            star x ⬝ᵥ ((W * Ring.inverse B * W) *ᵥ x) := by
        calc star (RBi *ᵥ (W *ᵥ x)) ⬝ᵥ (RBi *ᵥ (W *ᵥ x))
            = (star (W *ᵥ x) ᵥ* RBiᴴ) ⬝ᵥ (RBi *ᵥ (W *ᵥ x)) := by rw [Matrix.star_mulVec]
          _ = ((star x ᵥ* Wᴴ) ᵥ* RBi) ⬝ᵥ (RBi *ᵥ (W *ᵥ x)) := by
              rw [Matrix.star_mulVec, hRBi_herm]
          _ = star x ⬝ᵥ ((W * (RBi * RBi) * W) *ᵥ x) := by
              rw [hW.eq, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
                Matrix.mulVec_mulVec]
              simp only [Matrix.mul_assoc]
          _ = star x ⬝ᵥ ((W * Ring.inverse B * W) *ᵥ x) := by rw [hRBi_sq]
      have ht3 : star (RB *ᵥ y) ⬝ᵥ (RBi *ᵥ (W *ᵥ x)) = star (star x ⬝ᵥ (W *ᵥ y)) := by
        calc star (RB *ᵥ y) ⬝ᵥ (RBi *ᵥ (W *ᵥ x))
            = (star y ᵥ* RBᴴ) ⬝ᵥ (RBi *ᵥ (W *ᵥ x)) := by rw [Matrix.star_mulVec]
          _ = star y ⬝ᵥ ((RB * RBi) *ᵥ (W *ᵥ x)) := by
              rw [hRB_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = star y ⬝ᵥ (W *ᵥ x) := by rw [hRB_inv, Matrix.one_mulVec]
          _ = star (star x ⬝ᵥ (W *ᵥ y)) := by
              have hst : star (star x ⬝ᵥ (W *ᵥ y)) = star (W *ᵥ y) ⬝ᵥ x := by
                simp [dotProduct, mul_comm]
              rw [hst, Matrix.star_mulVec, hW.eq, ← Matrix.dotProduct_mulVec]
      have ht4 : star (RBi *ᵥ (W *ᵥ x)) ⬝ᵥ (RB *ᵥ y) = star x ⬝ᵥ (W *ᵥ y) := by
        calc star (RBi *ᵥ (W *ᵥ x)) ⬝ᵥ (RB *ᵥ y)
            = ((star x ᵥ* Wᴴ) ᵥ* RBiᴴ) ⬝ᵥ (RB *ᵥ y) := by
              rw [Matrix.star_mulVec, Matrix.star_mulVec]
          _ = star x ⬝ᵥ ((W * (RBi * RB)) *ᵥ y) := by
              rw [hW.eq, hRBi_herm, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
                Matrix.mulVec_mulVec]
              simp only [Matrix.mul_assoc]
          _ = star x ⬝ᵥ (W *ᵥ y) := by rw [hRBi_inv, mul_one]
      dsimp [z]
      rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, ht1, ht2, ht3, ht4]
      simp only [Complex.star_def]
      ring
    rw [hznorm, hz_exp, Matrix.sub_mulVec, dotProduct_sub]
    simp only [Complex.sub_re, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  constructor
  · intro hle x y
    have hpsd : (A - W * Ring.inverse B * W).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
    have h1 : 0 ≤ (star x ⬝ᵥ ((A - W * Ring.inverse B * W) *ᵥ x)).re :=
      (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg x)).1
    have h2 : 0 ≤ ∑ i : ι, ‖(RB *ᵥ y - RBi *ᵥ (W *ᵥ x)) i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hsquare x y]
  · intro hquad
    rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef]
    have hHerm : (A - W * Ring.inverse B * W).IsHermitian := by
      refine hA.isHermitian.sub ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hW.eq,
        (posDef_ringInverse hB).isHermitian.eq, Matrix.mul_assoc]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
    let y : ι → ℂ := Ring.inverse B *ᵥ (W *ᵥ x)
    have hy_cancel : RB *ᵥ y - RBi *ᵥ (W *ᵥ x) = 0 := by
      dsimp [y]
      rw [← hRBi_sq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRB_inv, one_mul, sub_self]
    have hre : 0 ≤ (star x ⬝ᵥ ((A - W * Ring.inverse B * W) *ᵥ x)).re := by
      have hsq_xy := hsquare x y
      rw [hy_cancel] at hsq_xy
      simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero, add_zero] at hsq_xy
      linarith [hquad x y]
    have him : (star x ⬝ᵥ ((A - W * Ring.inverse B * W) *ᵥ x)).im = 0 := by
      have hconj : star (star x ⬝ᵥ ((A - W * Ring.inverse B * W) *ᵥ x)) =
          star x ⬝ᵥ ((A - W * Ring.inverse B * W) *ᵥ x) := by
        have h1 : star (star x ⬝ᵥ ((A - W * Ring.inverse B * W) *ᵥ x)) =
            star ((A - W * Ring.inverse B * W) *ᵥ x) ⬝ᵥ x := by
          simp [dotProduct, mul_comm]
        rw [h1, Matrix.star_mulVec, hHerm.eq, ← Matrix.dotProduct_mulVec]
      have him_eq := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him_eq
      linarith
    exact RCLike.nonneg_iff.mpr ⟨hre, him⟩

/-- **Joint Operator Monotonicity of the Kubo–Ando Geometric Mean**:
If `0 < A₁ ≤ A₂` and `0 < B₁ ≤ B₂`, then `geomMean A₁ B₁ ≤ geomMean A₂ B₂`. -/
theorem geomMean_mono {A₁ A₂ B₁ B₂ : Matrix ι ι ℂ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    geomMean A₁ B₁ ≤ geomMean A₂ B₂ := by
  apply le_geomMean_of_riccati hA₂ hB₂ (geomMean_posDef hA₁ hB₁).posSemidef.nonneg
  rw [riccati_le_iff_quadForm hA₂ hB₂ (geomMean_isHermitian A₁ B₁)]
  have h1 : geomMean A₁ B₁ * Ring.inverse B₁ * geomMean A₁ B₁ ≤ A₁ := by
    rw [geomMean_riccati hA₁ hB₁]
  rw [riccati_le_iff_quadForm hA₁ hB₁ (geomMean_isHermitian A₁ B₁)] at h1
  intro x y
  have hAx : (star x ⬝ᵥ (A₁ *ᵥ x)).re ≤ (star x ⬝ᵥ (A₂ *ᵥ x)).re := by
    have hpsd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hA)
    have h0 : 0 ≤ (star x ⬝ᵥ ((A₂ - A₁) *ᵥ x)).re :=
      (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg x)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at h0
    linarith
  have hBy : (star y ⬝ᵥ (B₁ *ᵥ y)).re ≤ (star y ⬝ᵥ (B₂ *ᵥ y)).re := by
    have hpsd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hB)
    have h0 : 0 ≤ (star y ⬝ᵥ ((B₂ - B₁) *ᵥ y)).re :=
      (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg y)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at h0
    linarith
  linarith [h1 x y]

omit [Fintype ι] [DecidableEq ι] in
theorem posDef_convex_comb {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) • X₁ + t • X₂).PosDef := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa using hX₁
  · have h2 : (t • X₂).PosDef := hX₂.smul ht_pos
    have h1 : ((1 - t) • X₁).PosSemidef := hX₁.posSemidef.smul (sub_nonneg.mpr ht1)
    rw [add_comm]
    exact h2.add_posSemidef h1

/-- **Joint Operator Concavity of the Kubo–Ando Geometric Mean (Ando 1979)**:
For any positive-definite `A₁, A₂, B₁, B₂` and `t ∈ [0, 1]`,
`(1 - t) (A₁ # B₁) + t (A₂ # B₂) ≤ ((1 - t) A₁ + t A₂) # ((1 - t) B₁ + t B₂)`. -/
theorem geomMean_concave {A₁ A₂ B₁ B₂ : Matrix ι ι ℂ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • geomMean A₁ B₁ + t • geomMean A₂ B₂ ≤
      geomMean ((1 - t) • A₁ + t • A₂) ((1 - t) • B₁ + t • B₂) := by
  have hA : ((1 - t) • A₁ + t • A₂).PosDef := posDef_convex_comb hA₁ hA₂ ht0 ht1
  have hB : ((1 - t) • B₁ + t • B₂).PosDef := posDef_convex_comb hB₁ hB₂ ht0 ht1
  let W : Matrix ι ι ℂ := (1 - t) • geomMean A₁ B₁ + t • geomMean A₂ B₂
  have hW_nn : 0 ≤ W :=
    add_nonneg (smul_nonneg (sub_nonneg.mpr ht1) (geomMean_nonneg A₁ B₁))
      (smul_nonneg ht0 (geomMean_nonneg A₂ B₂))
  have hW_herm : W.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hW_nn).isHermitian
  apply le_geomMean_of_riccati hA hB hW_nn
  rw [riccati_le_iff_quadForm hA hB hW_herm]
  have h1 : geomMean A₁ B₁ * Ring.inverse B₁ * geomMean A₁ B₁ ≤ A₁ := by
    rw [geomMean_riccati hA₁ hB₁]
  have h2 : geomMean A₂ B₂ * Ring.inverse B₂ * geomMean A₂ B₂ ≤ A₂ := by
    rw [geomMean_riccati hA₂ hB₂]
  rw [riccati_le_iff_quadForm hA₁ hB₁ (geomMean_isHermitian A₁ B₁)] at h1
  rw [riccati_le_iff_quadForm hA₂ hB₂ (geomMean_isHermitian A₂ B₂)] at h2
  intro x y
  have hre_lin : ∀ (M₁ M₂ : Matrix ι ι ℂ) (u v : ι → ℂ),
      (star u ⬝ᵥ (((1 - t) • M₁ + t • M₂) *ᵥ v)).re =
        (1 - t) * (star u ⬝ᵥ (M₁ *ᵥ v)).re + t * (star u ⬝ᵥ (M₂ *ᵥ v)).re := by
    intro M₁ M₂ u v
    have hsmul : ∀ (r : ℝ) (M : Matrix ι ι ℂ),
        star u ⬝ᵥ ((r • M) *ᵥ v) = ((r : ℝ) : ℂ) * (star u ⬝ᵥ (M *ᵥ v)) := by
      intro r M
      have hrc : r • M = ((r : ℝ) : ℂ) • M := by ext i j; simp [Complex.real_smul]
      rw [hrc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [Matrix.add_mulVec, dotProduct_add, hsmul (1 - t) M₁, hsmul t M₂]
    simp [Complex.add_re, Complex.mul_re]
  dsimp [W]
  rw [hre_lin (geomMean A₁ B₁) (geomMean A₂ B₂) x y, hre_lin A₁ A₂ x x, hre_lin B₁ B₂ y y]
  nlinarith [sub_nonneg.mpr ht1, h1 x y, h2 x y]

/-- Closed-form evaluation of `geomMean A B` whenever an explicit positive-semidefinite square root
`M` (`0 ≤ M`) of `CFC.conjSqrt (Ring.inverse A) B` is given. -/
theorem geomMean_eq_of_conjSqrt_sq {A B M : Matrix ι ι ℂ}
    (hM : 0 ≤ M) (hsq : M * M = CFC.conjSqrt (Ring.inverse A) B) :
    geomMean A B = CFC.conjSqrt A M := by
  unfold geomMean
  rw [CFC.sqrt_unique hsq hM]

end KuboAndoGeometricMean

end TruthMines.Core.InformationTheory.Quantum
