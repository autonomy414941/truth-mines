import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TruthMines.JacobianConjecture.Defs

/-!
# Planar Tangent-Sweep Maps, Double-Contact Geometry, and the 3D Monomial-Twist Contrast

Formalizes the normalized planar tangent-sweep mechanism isolated by David E. Speyer
(*The geometry and structure of Gallagher's counterexamples to the Jacobian conjecture*,
July 23, 2026) and systematized by Shuhong Gao (`arXiv:2608.00222v2`, Section 3, revised
November 4, 2026) behind the 2026 three- and higher-dimensional counterexamples to Keller's
Jacobian Conjecture (Alpöge, July 19, 2026; Gallagher, `doi:10.5281/zenodo.21479195`,
July 20, 2026):

Given univariate polynomials `p, q ∈ K[w]` with `deg p = d ≥ 1` satisfying the tangent-slope
normalization `2 q'(w) = w p'(w)`, the planar tangent sweep
`S(γ, w) = (p(w) + 2 γ, q(w) + γ w)` maps `𝔸² → 𝔸²` with linear Jacobian determinant
`[S₁, S₂] = 2 γ` and tangency base polynomial `B(w) = q(w) - (1/2) w p(w)` of exact degree
`d + 1` satisfying `B'(w) = -(1/2) p(w)` and `S₂(γ, w) = B(w) + (1/2) S₁(γ, w) w`.

This module establishes:
1. `IsPlanarTangentSweepCurve`: degree, leading-coefficient, and derivative identities for
   `q` and `tangencyBasePoly p q`;
2. `jacobianBracket_sweepCoords`: `[S₁(γ, w), S₂(γ, w)] = 2 γ`;
3. `double_gamma_vanishing_of_dvd_sweep`: every target polynomial `f ∈ K[X, Y]` divisible by `γ`
   after pullback along `S` is divisible by `γ²` (tangency double-contact along `{γ = 0}`);
4. `natDegree_eq_one_of_aut_vanishing_on_sweep_curve`: for every 2D polynomial automorphism
   `α ∈ Aut_K(K[X, Y])`, if `α(X)(p(w), q(w)) = 0` then `deg p = 1` (no swept curve of degree
   `d ≥ 2` is rectifiable by any planar polynomial automorphism);
5. `alpoge_three_dim_counterexample`: explicit 3D contrast witness showing that the `d = 2`
   cuspidal-cubic tangent sweep `p(w) = -3 w² + 4 w, q(w) = -w³ + w²`, when padded to `𝔸³` and
   twisted by the `(1, 2)` monomial blow-down `(C, u₂, u₃) ↦ (C, C u₂, C² u₃)`, yields Alpöge's
   polynomial map `𝔸³ → 𝔸³` with constant Jacobian determinant `-2` and three distinct preimages
   of `(-1/4, 0, 0)`.
-/

set_option autoImplicit false

namespace TruthMines.JacobianTangentSweep

open Polynomial MvPolynomial TruthMines.JacobianConjecture

section TangentSweepCurve

variable {K : Type*} [Field K]

/-- A pair `(p, q)` of univariate polynomials over `K` defines a normalized planar tangent-sweep
curve (`arXiv:2608.00222v2`, Eq. (3.1)) if `deg p ≥ 1` and `2 q'(w) = w p'(w)` (allowing arbitrary
integration constants `p(0), q(0) ∈ K`). -/
def IsPlanarTangentSweepCurve (p q : Polynomial K) : Prop :=
  1 ≤ p.natDegree ∧ Polynomial.C (2 : K) * q.derivative = Polynomial.X * p.derivative

/-- First coordinate `S₁(γ, w) = p(w) + 2 γ` of the planar tangent sweep evaluated in any
commutative `R`-algebra `A`. -/
noncomputable def sweepCoord1 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : Polynomial R) (γ w : A) : A :=
  Polynomial.aeval w p + algebraMap R A 2 * γ

/-- Second coordinate `S₂(γ, w) = q(w) + γ w` of the planar tangent sweep evaluated in any
commutative `R`-algebra `A`. -/
noncomputable def sweepCoord2 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : Polynomial R) (γ w : A) : A :=
  Polynomial.aeval w q + γ * w

/-- The tangency base polynomial `B(w) = q(w) - (1/2) w p(w)` (`arXiv:2608.00222v2`, Eq. (3.2)),
for which `S₂(γ, w) = B(w) + (1/2) S₁(γ, w) w`. -/
noncomputable def tangencyBasePoly (p q : Polynomial K) : Polynomial K :=
  q - Polynomial.C (2⁻¹ : K) * Polynomial.X * p

theorem IsPlanarTangentSweepCurve.p_ne_zero {p q : Polynomial K}
    (h : IsPlanarTangentSweepCurve p q) : p ≠ 0 := by
  intro hp
  have h1 := h.1
  rw [hp, Polynomial.natDegree_zero] at h1
  omega

theorem IsPlanarTangentSweepCurve.map {L : Type*} [Field L] (f : K →+* L)
    {p q : Polynomial K} (h : IsPlanarTangentSweepCurve p q) :
    IsPlanarTangentSweepCurve (p.map f) (q.map f) := by
  refine ⟨?_, ?_⟩
  · simpa [Polynomial.natDegree_map_eq_of_injective f.injective] using h.1
  · have h2 : Polynomial.map f (Polynomial.C (2 : K) * q.derivative) =
        Polynomial.map f (Polynomial.X * p.derivative) := congrArg (Polynomial.map f) h.2
    simpa [Polynomial.map_mul, Polynomial.map_C, map_ofNat, Polynomial.map_X,
      Polynomial.derivative_map] using h2

section CharZeroCurve

variable [CharZero K]

theorem IsPlanarTangentSweepCurve.q_derivative_eq {p q : Polynomial K}
    (h : IsPlanarTangentSweepCurve p q) :
    q.derivative = Polynomial.C (2⁻¹ : K) * (Polynomial.X * p.derivative) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hmul := congrArg (fun f => Polynomial.C (2⁻¹ : K) * f) h.2
  simpa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ h2] using hmul

theorem IsPlanarTangentSweepCurve.derivative_p_ne_zero {p q : Polynomial K}
    (h : IsPlanarTangentSweepCurve p q) : p.derivative ≠ 0 := by
  intro hderiv
  have hp1 := h.1
  have hd : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h.p_ne_zero
  have hc : p.derivative.coeff (p.natDegree - 1) = (p.natDegree : K) * p.coeff p.natDegree := by
    have h1 : p.natDegree - 1 + 1 = p.natDegree := Nat.sub_add_cancel hp1
    rw [Polynomial.coeff_derivative, h1]
    have hcast : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
      exact_mod_cast h1
    rw [hcast]
    ring
  rw [hderiv, Polynomial.coeff_zero] at hc
  have hnat : (p.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hnat hd hc.symm

theorem IsPlanarTangentSweepCurve.derivative_tangencyBasePoly {p q : Polynomial K}
    (h : IsPlanarTangentSweepCurve p q) :
    (tangencyBasePoly p q).derivative = -Polynomial.C (2⁻¹ : K) * p := by
  unfold tangencyBasePoly
  rw [map_sub, mul_assoc, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
    Polynomial.derivative_X, one_mul, h.q_derivative_eq]
  ring

omit [CharZero K] in
theorem IsPlanarTangentSweepCurve.coeff_q_succ {p q : Polynomial K}
    (h : IsPlanarTangentSweepCurve p q) (k : ℕ) :
    (2 : K) * ((k + 1 : ℕ) : K) * q.coeff (k + 1) = (k : K) * p.coeff k := by
  have hcoeff := congrArg (fun f : Polynomial K => f.coeff k) h.2
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_derivative] at hcoeff
  cases k with
  | zero =>
    have hX0 : (Polynomial.X * p.derivative).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp
    rw [hX0] at hcoeff
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, mul_one, zero_mul] at hcoeff ⊢
    linear_combination hcoeff
  | succ m =>
    have hX : (Polynomial.X * p.derivative).coeff (m + 1) = p.derivative.coeff m := by
      rw [mul_comm, Polynomial.coeff_mul_X]
    rw [hX, Polynomial.coeff_derivative] at hcoeff
    push_cast at hcoeff ⊢
    linear_combination hcoeff

theorem IsPlanarTangentSweepCurve.natDegree_q {p q : Polynomial K}
    (h : IsPlanarTangentSweepCurve p q) :
    q.natDegree = p.natDegree + 1 := by
  have hp1 := h.1
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    cases N with
    | zero => omega
    | succ k =>
      have hk : p.natDegree < k := by omega
      have hpk : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk
      have hq := h.coeff_q_succ k
      rw [hpk, mul_zero] at hq
      have h2k : (2 : K) * ((k + 1 : ℕ) : K) ≠ 0 :=
        mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      exact (mul_eq_zero.mp hq).resolve_left h2k
  · have hq := h.coeff_q_succ p.natDegree
    intro hzero
    rw [hzero, mul_zero] at hq
    have hd : (p.natDegree : K) * p.coeff p.natDegree ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (Polynomial.leadingCoeff_ne_zero.mpr h.p_ne_zero)
    exact hd hq.symm

theorem IsPlanarTangentSweepCurve.coeff_tangencyBasePoly_top {p q : Polynomial K}
    (h : IsPlanarTangentSweepCurve p q) :
    (tangencyBasePoly p q).coeff (p.natDegree + 1) =
      -p.leadingCoeff / ((2 : K) * ((p.natDegree + 1 : ℕ) : K)) := by
  unfold tangencyBasePoly
  have hX : (Polynomial.C (2⁻¹ : K) * Polynomial.X * p).coeff (p.natDegree + 1) =
      (2⁻¹ : K) * p.coeff p.natDegree := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  rw [Polynomial.coeff_sub, hX]
  have hq := h.coeff_q_succ p.natDegree
  have h2d : (2 : K) * ((p.natDegree + 1 : ℕ) : K) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have h2 : (2⁻¹ : K) * 2 = 1 := inv_mul_cancel₀ two_ne_zero
  rw [Polynomial.leadingCoeff, eq_div_iff h2d]
  push_cast at hq ⊢
  linear_combination hq - ((p.natDegree : K) + 1) * p.coeff p.natDegree * h2

theorem IsPlanarTangentSweepCurve.natDegree_tangencyBasePoly {p q : Polynomial K}
    (h : IsPlanarTangentSweepCurve p q) :
    (tangencyBasePoly p q).natDegree = p.natDegree + 1 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    unfold tangencyBasePoly
    have hqN : q.coeff N = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [h.natDegree_q]
      exact hN
    cases N with
    | zero => omega
    | succ k =>
      have hk : p.natDegree < k := by omega
      have hpk : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk
      rw [Polynomial.coeff_sub, hqN, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        hpk, mul_zero, sub_zero]
  · rw [h.coeff_tangencyBasePoly_top]
    apply div_ne_zero
    · exact neg_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr h.p_ne_zero)
    · exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))

theorem IsPlanarTangentSweepCurve.tangencyBasePoly_ne_zero {p q : Polynomial K}
    (h : IsPlanarTangentSweepCurve p q) :
    tangencyBasePoly p q ≠ 0 := by
  intro hB
  have hdeg := h.natDegree_tangencyBasePoly
  rw [hB, Polynomial.natDegree_zero] at hdeg
  omega

theorem IsPlanarTangentSweepCurve.leadingCoeff_tangencyBasePoly {p q : Polynomial K}
    (h : IsPlanarTangentSweepCurve p q) :
    (tangencyBasePoly p q).leadingCoeff =
      -p.leadingCoeff / ((2 : K) * ((p.natDegree + 1 : ℕ) : K)) := by
  rw [Polynomial.leadingCoeff, h.natDegree_tangencyBasePoly, h.coeff_tangencyBasePoly_top]

theorem sweepCoord2_eq_tangencyBasePoly {A : Type*} [CommRing A] [Algebra K A]
    (p q : Polynomial K) (γ w : A) :
    sweepCoord2 q γ w =
      Polynomial.aeval w (tangencyBasePoly p q) +
        algebraMap K A (2⁻¹ : K) * sweepCoord1 p γ w * w := by
  unfold sweepCoord1 sweepCoord2 tangencyBasePoly
  have h2 : algebraMap K A (2⁻¹ : K) * algebraMap K A (2 : K) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), map_one]
  simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  calc
    (Polynomial.aeval w) q + γ * w
        = (Polynomial.aeval w) q - (algebraMap K A) 2⁻¹ * w * (Polynomial.aeval w) p +
            (algebraMap K A) 2⁻¹ * (Polynomial.aeval w) p * w +
            ((algebraMap K A) 2⁻¹ * (algebraMap K A) 2) * γ * w := by
          rw [h2]; ring
    _ = (Polynomial.aeval w) q - (algebraMap K A) 2⁻¹ * w * (Polynomial.aeval w) p +
          (algebraMap K A) 2⁻¹ * ((Polynomial.aeval w) p + (algebraMap K A) 2 * γ) * w := by
          ring

end CharZeroCurve

end TangentSweepCurve

/-! ### Planar sweep Jacobian, double-contact tangency, and non-rectifiability -/

section PlanarSweepGeometry

variable {R : Type*} [CommRing R]

theorem pderiv_aeval_polynomial {σ : Type*} [DecidableEq σ] (i : σ)
    (w : MvPolynomial σ R) (f : Polynomial R) :
    pderiv i (Polynomial.aeval w f) = Polynomial.aeval w f.derivative * pderiv i w := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂, add_mul]
  | monomial n a =>
    cases n with
    | zero =>
      simp [Polynomial.monomial_zero_left]
    | succ m =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial, algebraMap_eq]
      simp only [pderiv_C_mul, Derivation.leibniz_pow, Nat.add_sub_cancel,
        smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      ring

theorem pderiv_aeval_mvPolynomial {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (j : τ) (g : σ → MvPolynomial τ R) (f : MvPolynomial σ R) :
    pderiv j (MvPolynomial.aeval g f) =
      ∑ i : σ, MvPolynomial.aeval g (pderiv i f) * pderiv j (g i) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂, ← Finset.sum_add_distrib, add_mul]
  | mul_X f i₀ ih =>
    have hsingle :
        ∀ i : σ, MvPolynomial.aeval g (pderiv i (X i₀ : MvPolynomial σ R)) =
          if i = i₀ then 1 else 0 := by
      intro i
      by_cases hi : i = i₀ <;> simp [pderiv_X, Pi.single_apply, hi]
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul,
      map_add, hsingle]
    rw [ih]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

theorem jacobianBracket_aeval_fin2 (g₀ g₁ f₀ f₁ : MvPolynomial (Fin 2) R) :
    jacobianBracket (MvPolynomial.aeval ![g₀, g₁] f₀) (MvPolynomial.aeval ![g₀, g₁] f₁) =
      MvPolynomial.aeval ![g₀, g₁] (jacobianBracket f₀ f₁) * jacobianBracket g₀ g₁ := by
  unfold jacobianBracket
  simp only [pderiv_aeval_mvPolynomial, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_sub, map_mul]
  ring

theorem dvd_X0_iff_aeval_zero_eq_zero (F : MvPolynomial (Fin 2) R) :
    (X (0 : Fin 2) : MvPolynomial (Fin 2) R) ∣ F ↔
      MvPolynomial.aeval ![(0 : Polynomial R), Polynomial.X] F = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩
    simp
  · intro h0
    let φ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
      MvPolynomial.aeval ![(0 : MvPolynomial (Fin 2) R), X 1]
    have hφF : φ F = 0 := by
      let liftY : Polynomial R →ₐ[R] MvPolynomial (Fin 2) R :=
        Polynomial.aeval (X (1 : Fin 2))
      have hcomp : liftY.comp (MvPolynomial.aeval ![(0 : Polynomial R), Polynomial.X]) = φ := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [liftY, φ]
      have h1 : liftY ((MvPolynomial.aeval ![(0 : Polynomial R), Polynomial.X]) F) = 0 := by
        rw [h0, map_zero]
      simpa [← AlgHom.comp_apply, hcomp] using h1
    have hsub : ∀ G : MvPolynomial (Fin 2) R, X (0 : Fin 2) ∣ (G - φ G) := by
      intro G
      induction G using MvPolynomial.induction_on with
      | C a =>
        simp [φ]
      | add f₁ f₂ ih₁ ih₂ =>
        rw [map_add, add_sub_add_comm]
        exact dvd_add ih₁ ih₂
      | mul_X f i ih =>
        fin_cases i
        · simp [φ]
        · simp only [Fin.mk_one, map_mul]
          have hX1 : φ (X 1) = X 1 := by simp [φ]
          rw [hX1, ← sub_mul]
          exact dvd_mul_of_dvd_left ih (X 1)
    simpa [hφF] using hsub F

end PlanarSweepGeometry

section PlanarSweepField

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- On `𝔸²_{(γ, w)}` (`γ = X 0`, `w = X 1`), every normalized planar tangent sweep satisfies
`[S₁, S₂] = 2 γ` (`arXiv:2608.00222v2`, Section 3.1). -/
theorem jacobianBracket_sweepCoords {p q : Polynomial K}
    (h : IsPlanarTangentSweepCurve p q) :
    jacobianBracket
      (sweepCoord1 p (X (0 : Fin 2)) (X (1 : Fin 2)))
      (sweepCoord2 q (X (0 : Fin 2)) (X (1 : Fin 2))) =
    MvPolynomial.C (2 : K) * X (0 : Fin 2) := by
  unfold jacobianBracket sweepCoord1 sweepCoord2
  have ha2 : (algebraMap K (MvPolynomial (Fin 2) K)) 2 = MvPolynomial.C (2 : K) := rfl
  rw [ha2]
  simp only [map_add, Derivation.leibniz, pderiv_aeval_polynomial, pderiv_C, pderiv_X,
    Pi.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add]
  have hrel := congrArg (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)) h.2
  simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ha2] at hrel
  linear_combination hrel

/-- **Tangency double-contact theorem**: for every target polynomial `f ∈ K[X, Y]`, if `γ`
(`X 0`) divides `f(S₁(γ, w), S₂(γ, w))` then `γ²` divides `f(S₁(γ, w), S₂(γ, w))`. -/
theorem double_gamma_vanishing_of_dvd_sweep {p q : Polynomial K}
    (h : IsPlanarTangentSweepCurve p q) (f : MvPolynomial (Fin 2) K)
    (hdvd : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∣
      MvPolynomial.aeval
        ![sweepCoord1 p (X (0 : Fin 2)) (X (1 : Fin 2)),
          sweepCoord2 q (X (0 : Fin 2)) (X (1 : Fin 2))] f) :
    (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2 ∣
      MvPolynomial.aeval
        ![sweepCoord1 p (X (0 : Fin 2)) (X (1 : Fin 2)),
          sweepCoord2 q (X (0 : Fin 2)) (X (1 : Fin 2))] f := by
  set S₁ : MvPolynomial (Fin 2) K := sweepCoord1 p (X (0 : Fin 2)) (X (1 : Fin 2))
  set S₂ : MvPolynomial (Fin 2) K := sweepCoord2 q (X (0 : Fin 2)) (X (1 : Fin 2))
  set F : MvPolynomial (Fin 2) K := MvPolynomial.aeval ![S₁, S₂] f
  obtain ⟨Q, hF⟩ := hdvd
  suffices hQ : X (0 : Fin 2) ∣ Q by
    obtain ⟨R, rfl⟩ := hQ
    refine ⟨R, ?_⟩
    rw [hF]
    ring
  rw [dvd_X0_iff_aeval_zero_eq_zero]
  let ev₀ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X]
  have hev_poly : ∀ r : Polynomial K, ev₀ (Polynomial.aeval (X (1 : Fin 2)) r) = r := by
    intro r
    have hcomp : ev₀.comp (Polynomial.aeval (X (1 : Fin 2))) = AlgHom.id K (Polynomial K) := by
      ext
      simp [ev₀]
    exact congrFun (congrArg DFunLike.coe hcomp) r
  have hevS₁ : ev₀ S₁ = p := by
    simp [ev₀, S₁, sweepCoord1, hev_poly]
  have hevS₂ : ev₀ S₂ = q := by
    simp [ev₀, S₂, sweepCoord2, hev_poly]
  have hev_comp : ev₀.comp (MvPolynomial.aeval ![S₁, S₂]) = MvPolynomial.aeval ![p, q] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simpa using hevS₁
    · simpa using hevS₂
  have hfpq : MvPolynomial.aeval ![p, q] f = 0 := by
    have h0 : ev₀ F = 0 := (dvd_X0_iff_aeval_zero_eq_zero F).mp ⟨Q, hF⟩
    dsimp only [F] at h0
    rw [← AlgHom.comp_apply, hev_comp] at h0
    exact h0
  -- Differentiate `f(p(w), q(w)) = 0` with respect to `w` in `Polynomial K`.
  have hderiv_pq :
      ∀ g : MvPolynomial (Fin 2) K,
        (MvPolynomial.aeval ![p, q] g).derivative =
          MvPolynomial.aeval ![p, q] (pderiv 0 g) * p.derivative +
            MvPolynomial.aeval ![p, q] (pderiv 1 g) * q.derivative := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
      ring
    | mul_X g i ih =>
      have hv0 : (![p, q] : Fin 2 → _) 0 = p := rfl
      have hv1 : (![p, q] : Fin 2 → _) 1 = q := rfl
      have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
      have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by
        simp [pderiv_X, Pi.single_apply]
      have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by
        simp [pderiv_X, Pi.single_apply]
      have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
      fin_cases i
      · simp only [Fin.zero_eta, map_mul, MvPolynomial.aeval_X, hv0,
          Polynomial.derivative_mul, ih, Derivation.leibniz, hp00, hp10,
          smul_eq_mul, map_add, map_one, map_zero]
        ring
      · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, hv1,
          Polynomial.derivative_mul, ih, Derivation.leibniz, hp01, hp11,
          smul_eq_mul, map_add, map_one, map_zero]
        ring
  have hdf_w :
      MvPolynomial.aeval ![p, q] (pderiv 0 f) * p.derivative +
        MvPolynomial.aeval ![p, q] (pderiv 1 f) * q.derivative = 0 := by
    have := congrArg Polynomial.derivative hfpq
    rw [hderiv_pq, Polynomial.derivative_zero] at this
    exact this
  have htan :
      (MvPolynomial.aeval ![p, q] (pderiv 0 f) * Polynomial.C (2 : K) +
        MvPolynomial.aeval ![p, q] (pderiv 1 f) * Polynomial.X) * p.derivative = 0 := by
    calc
      (MvPolynomial.aeval ![p, q] (pderiv 0 f) * Polynomial.C (2 : K) +
          MvPolynomial.aeval ![p, q] (pderiv 1 f) * Polynomial.X) * p.derivative
          = Polynomial.C (2 : K) * (MvPolynomial.aeval ![p, q] (pderiv 0 f) * p.derivative) +
              MvPolynomial.aeval ![p, q] (pderiv 1 f) * (Polynomial.X * p.derivative) := by ring
      _ = Polynomial.C (2 : K) * (MvPolynomial.aeval ![p, q] (pderiv 0 f) * p.derivative) +
            MvPolynomial.aeval ![p, q] (pderiv 1 f) * (Polynomial.C (2 : K) * q.derivative) := by
          rw [← h.2]
      _ = Polynomial.C (2 : K) *
            (MvPolynomial.aeval ![p, q] (pderiv 0 f) * p.derivative +
              MvPolynomial.aeval ![p, q] (pderiv 1 f) * q.derivative) := by ring
      _ = 0 := by rw [hdf_w, mul_zero]
  have htan0 :
      MvPolynomial.aeval ![p, q] (pderiv 0 f) * Polynomial.C (2 : K) +
        MvPolynomial.aeval ![p, q] (pderiv 1 f) * Polynomial.X = 0 :=
    (mul_eq_zero.mp htan).resolve_right h.derivative_p_ne_zero
  -- Now compare with `ev₀ (pderiv 0 F)`.
  have hpF_lhs : pderiv (0 : Fin 2) F = Q + X (0 : Fin 2) * pderiv (0 : Fin 2) Q := by
    rw [hF, Derivation.leibniz, pderiv_X_self]
    simp only [smul_eq_mul]
    ring
  have hpS₁ : pderiv (0 : Fin 2) S₁ = MvPolynomial.C (2 : K) := by
    unfold S₁ sweepCoord1
    have ha2 : (algebraMap K (MvPolynomial (Fin 2) K)) 2 = MvPolynomial.C (2 : K) := rfl
    rw [ha2, map_add, pderiv_aeval_polynomial]
    simp [pderiv_X, Pi.single_apply]
  have hpS₂ : pderiv (0 : Fin 2) S₂ = X (1 : Fin 2) := by
    unfold S₂ sweepCoord2
    rw [map_add, pderiv_aeval_polynomial]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply]
  have hpF_rhs :
      pderiv (0 : Fin 2) F =
        MvPolynomial.aeval ![S₁, S₂] (pderiv 0 f) * MvPolynomial.C (2 : K) +
          MvPolynomial.aeval ![S₁, S₂] (pderiv 1 f) * X (1 : Fin 2) := by
    unfold F
    rw [pderiv_aeval_mvPolynomial, Fin.sum_univ_two]
    simp [hpS₁, hpS₂]
  have hev_pF := congrArg ev₀ (hpF_lhs.symm.trans hpF_rhs)
  have hev_lhs : ev₀ (Q + X 0 * pderiv 0 Q) = ev₀ Q := by
    simp [ev₀]
  have hev_rhs :
      ev₀ (MvPolynomial.aeval ![S₁, S₂] (pderiv 0 f) * MvPolynomial.C (2 : K) +
        MvPolynomial.aeval ![S₁, S₂] (pderiv 1 f) * X (1 : Fin 2)) =
      MvPolynomial.aeval ![p, q] (pderiv 0 f) * Polynomial.C (2 : K) +
        MvPolynomial.aeval ![p, q] (pderiv 1 f) * Polynomial.X := by
    simp only [map_add, map_mul]
    have h0' : ev₀ ((MvPolynomial.aeval ![S₁, S₂]) (pderiv 0 f)) =
        (MvPolynomial.aeval ![p, q]) (pderiv 0 f) := by
      rw [← AlgHom.comp_apply, hev_comp]
    have h1' : ev₀ ((MvPolynomial.aeval ![S₁, S₂]) (pderiv 1 f)) =
        (MvPolynomial.aeval ![p, q]) (pderiv 1 f) := by
      rw [← AlgHom.comp_apply, hev_comp]
    have hC2 : ev₀ (MvPolynomial.C (2 : K)) = Polynomial.C (2 : K) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]
    have hX1' : ev₀ (X (1 : Fin 2)) = Polynomial.X := by simp [ev₀]
    rw [h0', h1', hC2, hX1']
  rw [hev_lhs, hev_rhs, htan0] at hev_pF
  exact hev_pF

/-- **Non-rectifiability of planar tangent-sweep curves of degree `d ≥ 2`**: if a polynomial
automorphism `α ∈ Aut_K(K[X, Y])` maps the swept curve `t ↦ (p(t), q(t))` into `{X = 0}`, then
`deg p = 1`. -/
theorem natDegree_eq_one_of_aut_vanishing_on_sweep_curve {p q : Polynomial K}
    (h : IsPlanarTangentSweepCurve p q)
    (α : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (hvan : MvPolynomial.aeval ![p, q] (α (X (0 : Fin 2))) = 0) :
    p.natDegree = 1 := by
  let G₀ : MvPolynomial (Fin 2) K := α.symm (X 0)
  let G₁ : MvPolynomial (Fin 2) K := α.symm (X 1)
  let A₀ : MvPolynomial (Fin 2) K := α (X 0)
  let A₁ : MvPolynomial (Fin 2) K := α (X 1)
  let hpoly : Polynomial K := MvPolynomial.aeval ![p, q] A₁
  let P₀ : Polynomial K := MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X] G₀
  let P₁ : Polynomial K := MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X] G₁
  have hα_eq : ∀ F : MvPolynomial (Fin 2) K, α F = MvPolynomial.aeval ![A₀, A₁] F := by
    intro F
    have hcomp : α.toAlgHom = MvPolynomial.aeval ![A₀, A₁] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [A₀, A₁]
    exact congrFun (congrArg DFunLike.coe hcomp) F
  have hX0 : MvPolynomial.aeval ![A₀, A₁] G₀ = X 0 := by
    rw [← hα_eq G₀]
    exact α.apply_symm_apply (X 0)
  have hX1 : MvPolynomial.aeval ![A₀, A₁] G₁ = X 1 := by
    rw [← hα_eq G₁]
    exact α.apply_symm_apply (X 1)
  have hev_comp :
      (MvPolynomial.aeval ![p, q]).comp (MvPolynomial.aeval ![A₀, A₁]) =
        MvPolynomial.aeval ![(0 : Polynomial K), hpoly] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simpa [A₀] using hvan
    · simp [A₁, hpoly]
  have hcomp_G :
      ∀ G : MvPolynomial (Fin 2) K,
        MvPolynomial.aeval ![(0 : Polynomial K), hpoly] G =
          (MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X] G).comp hpoly := by
    intro G
    have hv1 : (![(0 : Polynomial K), hpoly] : Fin 2 → _) 1 = hpoly := rfl
    have hvX : (![(0 : Polynomial K), Polynomial.X] : Fin 2 → _) 1 = Polynomial.X := rfl
    induction G using MvPolynomial.induction_on with
    | C a =>
      simp
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂, Polynomial.add_comp]
    | mul_X g i ih =>
      fin_cases i
      · simp
      · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, hv1, hvX, ih,
          Polynomial.mul_comp, Polynomial.X_comp]
  have hP₀_comp : p = P₀.comp hpoly := by
    have h1 := congrArg (MvPolynomial.aeval ![p, q]) hX0
    simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero] at h1
    rw [← AlgHom.comp_apply, hev_comp] at h1
    rw [← h1, hcomp_G]
  have hP₁_comp : q = P₁.comp hpoly := by
    have h1 := congrArg (MvPolynomial.aeval ![p, q]) hX1
    have hvq : (![p, q] : Fin 2 → _) 1 = q := rfl
    simp only [MvPolynomial.aeval_X, hvq] at h1
    rw [← AlgHom.comp_apply, hev_comp] at h1
    rw [← h1, hcomp_G]
  -- `hpoly.natDegree` divides both `p.natDegree` and `q.natDegree = p.natDegree + 1`, hence equals `1`.
  have hh_deg : hpoly.natDegree = 1 := by
    have hdvd_p : hpoly.natDegree ∣ p.natDegree := by
      rw [hP₀_comp, Polynomial.natDegree_comp]
      exact dvd_mul_left _ _
    have hdvd_q : hpoly.natDegree ∣ p.natDegree + 1 := by
      rw [← h.natDegree_q, hP₁_comp, Polynomial.natDegree_comp]
      exact dvd_mul_left _ _
    have hdvd_one : hpoly.natDegree ∣ 1 := by
      have := Nat.dvd_sub hdvd_q hdvd_p
      simpa using this
    exact Nat.dvd_one.mp hdvd_one
  -- `hpoly'` is a nonzero constant `C c₁`.
  have hh_deriv_deg : hpoly.derivative.natDegree = 0 := by
    have := Polynomial.natDegree_derivative_lt (by omega : hpoly.natDegree ≠ 0)
    omega
  set c₁ : K := hpoly.derivative.coeff 0
  have hh_deriv_eq : hpoly.derivative = Polynomial.C c₁ :=
    Polynomial.eq_C_of_natDegree_eq_zero hh_deriv_deg
  have hc₁_ne : c₁ ≠ 0 := by
    have hcoeff : hpoly.derivative.coeff 0 = hpoly.coeff 1 := by
      simpa using Polynomial.coeff_derivative hpoly 0
    rw [← hh_deg] at hcoeff
    intro hc0
    have hlc : hpoly.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, ← hcoeff]
      exact hc0
    have hh0 : hpoly = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
    rw [hh0, Polynomial.natDegree_zero] at hh_deg
    omega
  -- Chain rule on `α ∘ α.symm = id` gives unit ideal generation for `P₀.derivative` and `P₁.derivative`.
  have hjac_id :
      MvPolynomial.aeval ![A₀, A₁] (jacobianBracket G₀ G₁) * jacobianBracket A₀ A₁ = 1 := by
    have := jacobianBracket_aeval_fin2 A₀ A₁ G₀ G₁
    rw [hX0, hX1] at this
    have hbrX : jacobianBracket (X (0 : Fin 2) : MvPolynomial (Fin 2) K) (X 1) = 1 := by
      unfold jacobianBracket
      simp [pderiv_X]
    rw [hbrX] at this
    exact this.symm
  let evY : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X]
  have hevY_pderiv1 :
      ∀ G : MvPolynomial (Fin 2) K, evY (pderiv 1 G) = (evY G).derivative := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a => simp [evY]
    | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X g i ih =>
      fin_cases i
      · simp [evY, Derivation.leibniz, pderiv_X]
      · simp only [Fin.mk_one, Derivation.leibniz, pderiv_X, Pi.single_apply, ↓reduceIte,
          smul_eq_mul, map_add, map_mul, map_one, ih]
        have hX : evY (X 1) = Polynomial.X := by simp [evY]
        rw [hX, Polynomial.derivative_mul, Polynomial.derivative_X]
        ring
  have hunit_poly :
      ∃ U₀ U₁ : Polynomial K, U₀ * P₀.derivative + U₁ * P₁.derivative = 1 := by
    have hsymm := congrArg α.symm hjac_id
    simp only [map_mul, map_one] at hsymm
    have hback : α.symm (MvPolynomial.aeval ![A₀, A₁] (jacobianBracket G₀ G₁)) =
        jacobianBracket G₀ G₁ := by
      rw [← hα_eq (jacobianBracket G₀ G₁)]
      exact α.symm_apply_apply _
    rw [hback] at hsymm
    set W : MvPolynomial (Fin 2) K := α.symm (jacobianBracket A₀ A₁)
    have hevW := congrArg evY hsymm
    simp only [jacobianBracket, map_mul, map_sub, map_one, hevY_pderiv1] at hevW
    refine ⟨-(evY W * evY (pderiv 0 G₁)), evY W * evY (pderiv 0 G₀), ?_⟩
    change -(evY W * evY (pderiv 0 G₁)) * P₀.derivative +
      evY W * evY (pderiv 0 G₀) * P₁.derivative = 1
    dsimp only [P₀, P₁]
    linear_combination hevW
  obtain ⟨U₀, U₁, hbez⟩ := hunit_poly
  have hbez_comp := congrArg (fun f : Polynomial K => Polynomial.C c₁ * f.comp hpoly) hbez
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp, mul_one] at hbez_comp
  have hp_der : p.derivative = P₀.derivative.comp hpoly * Polynomial.C c₁ := by
    rw [hP₀_comp, Polynomial.derivative_comp, hh_deriv_eq]
    ring
  have hq_der : q.derivative = P₁.derivative.comp hpoly * Polynomial.C c₁ := by
    rw [hP₁_comp, Polynomial.derivative_comp, hh_deriv_eq]
    ring
  have hbez_pq :
      Polynomial.C (2 : K) * (U₀.comp hpoly) * p.derivative +
        (U₁.comp hpoly) * (Polynomial.C (2 : K) * q.derivative) =
      Polynomial.C (2 * c₁) := by
    rw [Polynomial.C_mul]
    calc
      Polynomial.C (2 : K) * U₀.comp hpoly * p.derivative +
          U₁.comp hpoly * (Polynomial.C (2 : K) * q.derivative)
          = Polynomial.C (2 : K) *
              (Polynomial.C c₁ *
                (U₀.comp hpoly * P₀.derivative.comp hpoly +
                  U₁.comp hpoly * P₁.derivative.comp hpoly)) := by
            rw [hp_der, hq_der]; ring
      _ = Polynomial.C (2 : K) * Polynomial.C c₁ := by rw [hbez_comp]
  rw [h.2] at hbez_pq
  have hdvd_const : p.derivative ∣ Polynomial.C (2 * c₁) := by
    refine ⟨Polynomial.C (2 : K) * U₀.comp hpoly + U₁.comp hpoly * Polynomial.X, ?_⟩
    linear_combination -hbez_pq
  have h2c₁ : (2 : K) * c₁ ≠ 0 := mul_ne_zero two_ne_zero hc₁_ne
  have hdeg_pder : p.derivative.natDegree = 0 :=
    Nat.eq_zero_of_le_zero
      ((Polynomial.natDegree_le_of_dvd hdvd_const (Polynomial.C_ne_zero.mpr h2c₁)).trans
        (Polynomial.natDegree_C _).le)
  have hp1 := h.1
  have hc_top :
      p.derivative.coeff (p.natDegree - 1) = (p.natDegree : K) * p.coeff p.natDegree := by
    have h1 : p.natDegree - 1 + 1 = p.natDegree := Nat.sub_add_cancel hp1
    rw [Polynomial.coeff_derivative, h1]
    have hcast : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
      exact_mod_cast h1
    rw [hcast]
    ring
  have hne_top : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
    rw [hc_top]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Polynomial.leadingCoeff_ne_zero.mpr h.p_ne_zero)
  have hle_top := Polynomial.le_natDegree_of_ne_zero hne_top
  omega

end PlanarSweepField

/-! ### Three-dimensional contrast: Alpöge's `(1, 2)`-twisted `d = 2` tangent sweep on `𝔸³` -/

section AlpogeThreeDimContrast

variable {K : Type*} [Field K] [CharZero K]

/-- Cuspidal-cubic sweep polynomial `p(w) = -3 w² + 4 w` (`arXiv:2608.00222v2`, Section 3.4). -/
noncomputable def alpogeP : Polynomial K :=
  -Polynomial.C (3 : K) * Polynomial.X ^ 2 + Polynomial.C (4 : K) * Polynomial.X

/-- Cuspidal-cubic sweep polynomial `q(w) = -w³ + w²` (`arXiv:2608.00222v2`, Section 3.4). -/
noncomputable def alpogeQ : Polynomial K :=
  -Polynomial.X ^ 3 + Polynomial.X ^ 2

theorem isPlanarTangentSweepCurve_alpoge :
    IsPlanarTangentSweepCurve (alpogeP (K := K)) (alpogeQ (K := K)) := by
  have hp_eq :
      alpogeP (K := K) =
        Polynomial.C (-3 : K) * Polynomial.X ^ 2 + Polynomial.C (4 : K) * Polynomial.X := by
    unfold alpogeP
    simp only [map_neg]
  refine ⟨?_, ?_⟩
  · have hdeg : (alpogeP (K := K)).natDegree = 2 := by
      rw [hp_eq]
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        have hN2 : N ≠ 2 := by omega
        have h1N : 1 ≠ N := by omega
        simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, hN2, h1N]
      · simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X]
    omega
  · rw [hp_eq]
    unfold alpogeQ
    simp only [map_add, Polynomial.derivative_neg, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_X, map_neg, map_ofNat]
    ring

/-- First component `f₁(x, y, z) = (1 + x y)³ z + y² (1 + x y) (4 + 3 x y)` of Alpöge's 3D
counterexample (`arXiv:2608.00222v2`, Section 3.4). -/
noncomputable def alpogeF1 : MvPolynomial (Fin 3) K :=
  (1 + X 0 * X 1) ^ 3 * X 2 +
    X 1 ^ 2 * (1 + X 0 * X 1) * (MvPolynomial.C (4 : K) + MvPolynomial.C (3 : K) * X 0 * X 1)

/-- Second component `f₂(x, y, z) = y + 3 x (1 + x y)² z + 3 x y² (4 + 3 x y)` of Alpöge's 3D
counterexample. -/
noncomputable def alpogeF2 : MvPolynomial (Fin 3) K :=
  X 1 + MvPolynomial.C (3 : K) * X 0 * (1 + X 0 * X 1) ^ 2 * X 2 +
    MvPolynomial.C (3 : K) * X 0 * X 1 ^ 2 *
      (MvPolynomial.C (4 : K) + MvPolynomial.C (3 : K) * X 0 * X 1)

/-- Third component `f₃(x, y, z) = 2 x - 3 x² y - x³ z` of Alpöge's 3D counterexample. -/
noncomputable def alpogeF3 : MvPolynomial (Fin 3) K :=
  MvPolynomial.C (2 : K) * X 0 - MvPolynomial.C (3 : K) * X 0 ^ 2 * X 1 - X 0 ^ 3 * X 2

/-- In dimension `3` (unlike dimension `2`), padding the `d = 2` tangent sweep `(alpogeP, alpogeQ)`
with `x = X 0` and twisting by the `(1, 2)` monomial blow-down `(C, u₂, u₃) ↦ (C, C u₂, C² u₃)`
produces a genuine polynomial map `𝔸³ → 𝔸³` with constant Jacobian determinant `-2` and three
distinct preimages of `(-1/4, 0, 0)`. -/
theorem alpoge_three_dim_counterexample :
    IsPlanarTangentSweepCurve (alpogeP (K := K)) (alpogeQ (K := K)) ∧
    (let γ : MvPolynomial (Fin 3) K :=
        MvPolynomial.C (2 : K) - MvPolynomial.C (3 : K) * X 0 * X 1 - X 0 ^ 2 * X 2
     let w : MvPolynomial (Fin 3) K := γ * (1 + X 0 * X 1)
     alpogeF3 = γ * X 0 ∧
     alpogeF3 * alpogeF2 = sweepCoord1 (alpogeP (K := K)) γ w ∧
     alpogeF3 ^ 2 * alpogeF1 = sweepCoord2 (alpogeQ (K := K)) γ w) ∧
    (Matrix.of fun i j : Fin 3 =>
      pderiv j (![alpogeF1 (K := K), alpogeF2, alpogeF3] i)).det =
        -MvPolynomial.C (2 : K) ∧
    (∃ P₁ P₂ P₃ : Fin 3 → K,
      P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧
      (fun i => MvPolynomial.eval P₁ (![alpogeF1 (K := K), alpogeF2, alpogeF3] i)) =
        ![-(4⁻¹ : K), 0, 0] ∧
      (fun i => MvPolynomial.eval P₂ (![alpogeF1 (K := K), alpogeF2, alpogeF3] i)) =
        ![-(4⁻¹ : K), 0, 0] ∧
      (fun i => MvPolynomial.eval P₃ (![alpogeF1 (K := K), alpogeF2, alpogeF3] i)) =
        ![-(4⁻¹ : K), 0, 0]) := by
  refine ⟨isPlanarTangentSweepCurve_alpoge, ?_, ?_, ?_⟩
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · unfold alpogeF3; ring
    · unfold alpogeF3 alpogeF2 sweepCoord1 alpogeP
      simp only [map_add, map_neg, map_mul, map_pow, Polynomial.aeval_X,
        algebraMap_eq, map_ofNat]
      ring
    · unfold alpogeF3 alpogeF1 sweepCoord2 alpogeQ
      simp only [map_add, map_neg, map_pow, Polynomial.aeval_X, map_ofNat]
      ring
  · have hpderiv :
        ∀ j : Fin 3,
          let δ0 : MvPolynomial (Fin 3) K := if (0 : Fin 3) = j then 1 else 0
          let δ1 : MvPolynomial (Fin 3) K := if (1 : Fin 3) = j then 1 else 0
          let δ2 : MvPolynomial (Fin 3) K := if (2 : Fin 3) = j then 1 else 0
          let u : MvPolynomial (Fin 3) K := 1 + X 0 * X 1
          let du : MvPolynomial (Fin 3) K := X 0 * δ1 + X 1 * δ0
          pderiv j (alpogeF1 (K := K)) =
            3 * u ^ 2 * du * X 2 + u ^ 3 * δ2 +
              (2 * X 1 * δ1 * u + X 1 ^ 2 * du) * (4 + 3 * X 0 * X 1) +
              X 1 ^ 2 * u * (3 * du) ∧
          pderiv j (alpogeF2 (K := K)) =
            δ1 + 3 * δ0 * u ^ 2 * X 2 + 6 * X 0 * u * du * X 2 + 3 * X 0 * u ^ 2 * δ2 +
              (3 * δ0 * X 1 ^ 2 + 6 * X 0 * X 1 * δ1) * (4 + 3 * X 0 * X 1) +
              3 * X 0 * X 1 ^ 2 * (3 * du) ∧
          pderiv j (alpogeF3 (K := K)) =
            2 * δ0 - 6 * X 0 * δ0 * X 1 - 3 * X 0 ^ 2 * δ1 -
              3 * X 0 ^ 2 * δ0 * X 2 - X 0 ^ 3 * δ2 := by
      intro j
      dsimp only
      unfold alpogeF1 alpogeF2 alpogeF3
      simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
        Derivation.map_one_eq_zero, pderiv_C, pderiv_X, Pi.single_apply,
        smul_eq_mul, nsmul_eq_mul]
      simp only [map_ofNat]
      exact ⟨by ring, by ring, by ring⟩
    obtain ⟨h10, h20, h30⟩ := hpderiv 0
    obtain ⟨h11, h21, h31⟩ := hpderiv 1
    obtain ⟨h12, h22, h32⟩ := hpderiv 2
    rw [Matrix.det_fin_three]
    have hv0 : (![alpogeF1 (K := K), alpogeF2, alpogeF3] : Fin 3 → _) 0 = alpogeF1 := rfl
    have hv1 : (![alpogeF1 (K := K), alpogeF2, alpogeF3] : Fin 3 → _) 1 = alpogeF2 := rfl
    have hv2 : (![alpogeF1 (K := K), alpogeF2, alpogeF3] : Fin 3 → _) 2 = alpogeF3 := rfl
    simp only [Matrix.of_apply, hv0, hv1, hv2, h10, h20, h30, h11, h21, h31, h12, h22, h32,
      Fin.reduceEq, ↓reduceIte, map_ofNat]
    ring
  · refine ⟨![0, 0, -(4⁻¹ : K)], ![1, -(3 / 2 : K), (13 / 2 : K)],
      ![-1, (3 / 2 : K), (13 / 2 : K)], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      norm_num at this
    · intro h
      have := congrFun h 0
      norm_num at this
    · intro h
      have := congrFun h 0
      norm_num at this
    · ext i
      fin_cases i <;> simp [alpogeF1, alpogeF2, alpogeF3]
    · ext i
      fin_cases i <;>
      · simp [alpogeF1, alpogeF2, alpogeF3]
        norm_num
    · ext i
      fin_cases i <;>
      · simp [alpogeF1, alpogeF2, alpogeF3]
        norm_num

end AlpogeThreeDimContrast

end TruthMines.JacobianTangentSweep
