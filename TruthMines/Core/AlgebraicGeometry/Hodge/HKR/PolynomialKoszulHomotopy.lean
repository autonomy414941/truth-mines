module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulDifferential
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.PolynomialKoszulCoefficients

/-!
# Polynomial Koszul contraction without inverses of integers

Under the centered polynomial chart, use single-variable division with
remainder and exterior insertion together. The contraction deforms the
complex to its augmentation one variable at a time, over any
commutative base ring.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TensorProduct MvPolynomial

namespace TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

universe u v

variable {A : Type u} [CommRing A] {I : Type v} [Fintype I] [DecidableEq I]

/-- The scalar-extended term in the centered chart. -/
abbrev PolyTerm (A : Type u) [CommRing A] (I : Type v) (n : ℕ) :=
  Term A (MvPolynomial I A) I n

/-- The differential in the chart in which the diagonal is at zero. -/
abbrev polynomialD (n : ℕ) : PolyTerm A I (n + 1) →ₗ[MvPolynomial I A] PolyTerm A I n :=
  differential (fun i => (X i : MvPolynomial I A)) n

/-- Apply both the polynomial and exterior projections onto the surviving coordinates. -/
def project (s : Finset I) (n : ℕ) : PolyTerm A I n →ₗ[A] PolyTerm A I n :=
  TensorProduct.map (killVariables s).toLinearMap (eraseWedge s n)

/-- Single-coordinate insertion composed with polynomial division by that coordinate. -/
def insertHomotopy (i : I) (n : ℕ) : PolyTerm A I n →ₗ[A] PolyTerm A I (n + 1) :=
  TensorProduct.map (divideVariable i) (wedge (Pi.basisFun A I i) n)

omit [Fintype I] in
@[simp] theorem project_tmul (s : Finset I) (n : ℕ) (p : MvPolynomial I A)
    (w : ⋀[A]^n (I → A)) :
    project s n (p ⊗ₜ[A] w) = killVariables s p ⊗ₜ[A] eraseWedge s n w := rfl

omit [DecidableEq I] in
@[simp] theorem insertHomotopy_tmul (i : I) (n : ℕ) (p : MvPolynomial I A)
    (w : ⋀[A]^n (I → A)) :
    insertHomotopy i n (p ⊗ₜ[A] w) = divideVariable i p ⊗ₜ[A] wedge (Pi.basisFun A I i) n w :=
  rfl

omit [Fintype I] in
@[simp] theorem project_empty (n : ℕ) (x : PolyTerm A I n) :
    project ∅ n x = x := by
  induction x using TensorProduct.inductionOn with
  | add p q hp hq => simp [hp, hq]
  | tmul p w => simp

omit [Fintype I] in
theorem project_insert (s : Finset I) (i : I) (n : ℕ) (x : PolyTerm A I n) :
    project (insert i s) n x = project {i} n (project s n x) := by
  induction x using TensorProduct.inductionOn with
  | add p q hp hq => simp [hp, hq]
  | tmul p w => simp [killVariables_insert, eraseWedge_insert]

@[simp] theorem project_univ_succ (n : ℕ) (x : PolyTerm A I (n + 1)) :
    project Finset.univ (n + 1) x = 0 := by
  induction x using TensorProduct.inductionOn with
  | add p q hp hq => simp [hp, hq]
  | tmul p w => simp [eraseWedge_univ_succ]

private theorem coordinateEval_basis (i j : I) :
    (LinearMap.proj (R := A) j : (I → A) →ₗ[A] A) (Pi.basisFun A I i) =
      if j = i then 1 else 0 := by
  change Pi.basisFun A I i j = _
  by_cases h : j = i <;> simp [h]

omit [Fintype I] [DecidableEq I] in
private theorem divideVariable_X_mul_same (i : I) (p : MvPolynomial I A) :
    divideVariable i (X i * p) = p :=
  (congrArg (divideVariable i) (mul_comm (X i) p)).trans (divideVariable_mul_self i p)

omit [Fintype I] in
private theorem divideVariable_X_mul_different {i j : I} (h : j ≠ i) (p : MvPolynomial I A) :
    divideVariable i (X j * p) = X j * divideVariable i p := by
  rw [mul_comm (X j), divideVariable_mul_other h, mul_comm]

theorem contraction_zero (i : I) (z : PolyTerm A I 0) :
    polynomialD 0 (insertHomotopy i 0 z) = z - project {i} 0 z := by
  induction z using TensorProduct.inductionOn with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    abel
  | tmul p w =>
    simp only [insertHomotopy_tmul, differential_tmul, contract_wedge_zero, coordinateEval_basis]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, one_smul, project_tmul, eraseWedge_zero, killVariable_eq_sub, sub_tmul]
      abel
    · intro j _ hj
      simp [hj]
    · simp

/-- The coordinate homotopy identity in positive degree. -/
theorem contraction_succ (i : I) (n : ℕ) (z : PolyTerm A I (n + 1)) :
    polynomialD (n + 1) (insertHomotopy i (n + 1) z) +
      insertHomotopy i n (polynomialD n z) = z - project {i} (n + 1) z := by
  induction z using TensorProduct.inductionOn with
  | add p q hp hq =>
    simp only [map_add]
    rw [add_add_add_comm, hp, hq]
    abel
  | tmul p w =>
    simp only [insertHomotopy_tmul, differential_tmul, map_sum, project_tmul]
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · simp only [contract_wedge_succ, coordinateEval_basis, ite_true, one_smul,
        divideVariable_X_mul_same, eraseWedge_singleton_succ, killVariable_eq_sub, sub_tmul, tmul_sub]
      abel
    · intro j _ hj
      simp only [contract_wedge_succ, coordinateEval_basis, ite_eq_right hj, zero_smul, zero_sub,
        tmul_neg, divideVariable_X_mul_different hj, neg_add_cancel]
    · simp

private theorem project_singleton_cycle (i : I) (n : ℕ) (z : PolyTerm A I (n + 1))
    (hz : polynomialD n z = 0) :
    polynomialD n (project {i} (n + 1) z) = 0 := by
  have hh := contraction_succ i n z
  rw [hz, map_zero, add_zero] at hh
  have he : project {i} (n + 1) z = z - polynomialD (n + 1) (insertHomotopy i (n + 1) z) := by
    rw [hh]; abel
  rw [he, map_sub, hz, differential_sq, sub_zero]

private theorem project_cycle_and_boundary (s : Finset I) (n : ℕ)
    (z : PolyTerm A I (n + 1)) (hz : polynomialD n z = 0) :
    polynomialD n (project s (n + 1) z) = 0 ∧
      ∃ b, polynomialD (n + 1) b = z - project s (n + 1) z := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simpa using hz, ⟨0, by simp⟩⟩
  | insert i s _ ih =>
    obtain ⟨hc, b, hb⟩ := ih
    rw [project_insert]
    refine ⟨project_singleton_cycle i n _ hc, ⟨b + insertHomotopy i (n + 1) (project s (n + 1) z), ?_⟩⟩
    have hh := contraction_succ i n (project s (n + 1) z)
    rw [hc, map_zero, add_zero] at hh
    rw [map_add, hb, hh]
    abel

/-- The polynomial-variable Koszul complex is exact at every positive term. -/
theorem polynomial_exact_succ (n : ℕ) :
    Function.Exact (polynomialD (A := A) (I := I) (n + 1)) (polynomialD n) := by
  intro z
  constructor
  · intro hz
    obtain ⟨_, b, hb⟩ := project_cycle_and_boundary Finset.univ n z hz
    exact ⟨b, by simpa using hb⟩
  · rintro ⟨b, rfl⟩
    exact differential_sq _ n b

/-- Evaluation of the coefficient at the origin in the degree-zero term. -/
def zeroAugmentation : PolyTerm A I 0 →ₗ[A] A :=
  (TensorProduct.lid A A).toLinearMap ∘ₗ
    TensorProduct.map ((aeval (fun _ : I => (0 : A)) :
      MvPolynomial I A →ₐ[A] A).toLinearMap) (exteriorPower.zeroEquiv A (I → A)).toLinearMap

omit [Fintype I] [DecidableEq I] in
@[simp] theorem zeroAugmentation_tmul (p : MvPolynomial I A) (w : ⋀[A]^0 (I → A)) :
    zeroAugmentation (p ⊗ₜ[A] w) =
      aeval (fun _ : I => (0 : A)) p * exteriorPower.zeroEquiv A (I → A) w := rfl

omit [DecidableEq I] in
private theorem zeroAugmentation_d (b : PolyTerm A I 1) :
    zeroAugmentation (polynomialD 0 b) = 0 := by
  induction b using TensorProduct.inductionOn with
  | add p q hp hq => simp [hp, hq]
  | tmul p w => simp

/-- Inclusion of the constant degree-zero term, viewed over the coefficient ring. -/
def zeroSection : A →ₗ[A] PolyTerm A I 0 :=
  (TensorProduct.map (Algebra.ofId A (MvPolynomial I A)).toLinearMap
    (exteriorPower.zeroEquiv A (I → A)).symm.toLinearMap) ∘ₗ
      (TensorProduct.lid A A).symm.toLinearMap

private theorem project_univ_zero (z : PolyTerm A I 0) :
    project Finset.univ 0 z = zeroSection (zeroAugmentation z) := by
  induction z using TensorProduct.inductionOn with
  | add p q hp hq => simp [hp, hq]
  | tmul p w =>
    rw [project_tmul, killVariables_univ, eraseWedge_zero, zeroAugmentation_tmul]
    change C (aeval (fun _ : I => (0 : A)) p) ⊗ₜ[A] w = _
    simp only [zeroSection, LinearMap.comp_apply]
    -- Express the scalar product as the single tensor in the scalar module.
    rw [show aeval (fun _ : I => (0 : A)) p * exteriorPower.zeroEquiv A (I → A) w =
          TensorProduct.lid A A
            (aeval (fun _ : I => (0 : A)) p ⊗ₜ[A] exteriorPower.zeroEquiv A (I → A) w)
          by rfl]
    simp
    rw [← smul_eq_mul, map_smul, LinearEquiv.symm_apply_apply, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]

private theorem zero_project_boundary (s : Finset I) (z : PolyTerm A I 0) :
    ∃ b, polynomialD 0 b = z - project s 0 z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b + insertHomotopy i 0 (project s 0 z), ?_⟩
    rw [map_add, hb, contraction_zero, project_insert]
    abel

/-- Exactness at degree zero with the genuine polynomial evaluation augmentation. -/
theorem polynomial_exact_zero :
    Function.Exact (polynomialD (A := A) (I := I) 0) zeroAugmentation := by
  intro z
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := zero_project_boundary Finset.univ z
    refine ⟨b, ?_⟩
    rwa [project_univ_zero, hz, map_zero, sub_zero] at hb
  · rintro ⟨b, rfl⟩
    exact zeroAugmentation_d b

end TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul
