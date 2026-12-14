import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Dimension.Constructions
import TruthMines.PlanarJacobianCremona.WangQuadratic

/-!
# General Planar Tangent Sweeps and Even Ramification Valuation

For any non-collinear polynomial plane curve `w ↦ (p(w), q(w))` over a characteristic-zero field
`K` (characterized equivalently by the Wronskian condition `p' q'' ≠ q' p''` and by not lying on any
affine straight line `a X + b Y = c`) and any nonzero tangent-parallel velocity `(u(w), v(w))`
satisfying `p'(w) v(w) = q'(w) u(w)` (`u ≠ 0`, covering both Speyer's canonical tangent sweep
`T₀(γ, w) = (p(w) + γ p'(w), q(w) + γ q'(w))` and reduced-velocity sweeps), we prove:

1. **Non-Collinearity Equivalence (`wronskian_ne_zero_iff_not_collinear`)**:
   `p' q'' ≠ q' p''` holds if and only if `(p(w), q(w))` does not lie on any affine line in `𝔸²_K`.
2. **Jacobian & Algebraic Independence of Tangent Sweeps**
   (`jacobianBracket_sweep`, `aeval_sweep_injective`):
   `[T₁, T₂] = γ (u v' - v u') ≠ 0`, and `T₁, T₂` are algebraically independent over `K`.
3. **Minimal Defining Curve Polynomial & Exact Order-2 Contact**
   (`exists_irreducible_curve_relation`, `natTrailingDegree_sweep_curve_relation`):
   `(p(w), q(w))` generates a principal prime kernel `(H)` in `K[X, Y]` whose pullback `H(T₁, T₂)`
   has exact `γ`-adic valuation `2`.
4. **Universal Even Ramification Valuation (`even_gammaValuation_of_mem_sweepSubfield`)**:
   along the `γ`-adic discrete valuation `gammaValuation : K(γ, w) → ℤ` (for which
   `gammaValuation γ = 1` is odd), every nonzero rational function `z ∈ K(T₁, T₂)ˣ` has **even**
   `γ`-adic valuation `Even (gammaValuation z)`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

section WronskianAndCollinearity

variable {K : Type*} [Field K] [CharZero K]

/-- In characteristic zero, a polynomial with zero derivative is constant. -/
theorem eq_C_of_derivative_eq_zero {f : Polynomial K} (hf : f.derivative = 0) :
    f = Polynomial.C (f.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ k =>
    have hc := congrArg (fun g : Polynomial K => g.coeff k) hf
    simp only [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hc
    have hk : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hfk : f.coeff (k + 1) = 0 := (mul_eq_zero.mp hc).resolve_right hk
    simp [hfk]

/-- In characteristic zero, two nonzero polynomials with zero Wronskian `A * B' = B * A'` are
scalar multiples of each other. -/
theorem exists_C_mul_of_wronskian_eq_zero {A B : Polynomial K} (hA : A ≠ 0) (hB : B ≠ 0)
    (hw : A * B.derivative = B * A.derivative) :
    ∃ α : K, α ≠ 0 ∧ B = Polynomial.C α * A := by
  have hdeg_eq : ∀ {P Q : Polynomial K}, P ≠ 0 → Q ≠ 0 →
      P * Q.derivative = Q * P.derivative → P.natDegree = Q.natDegree := by
    intro P Q hP hQ hPQ
    by_cases hdQ : Q.natDegree = 0
    · have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdQ
      have hQd : Q.derivative = 0 := by rw [hQC, Polynomial.derivative_C]
      rw [hQd, mul_zero] at hPQ
      have hPd : P.derivative = 0 := (mul_eq_zero.mp hPQ.symm).resolve_left hQ
      rw [eq_C_of_derivative_eq_zero hPd, Polynomial.natDegree_C, hdQ]
    · have hQd_ne : Q.derivative ≠ 0 := by
        intro h0
        have hQC := eq_C_of_derivative_eq_zero h0
        rw [hQC, Polynomial.natDegree_C] at hdQ
        exact hdQ rfl
      have hPd_ne : P.derivative ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hPQ
        exact mul_ne_zero hP hQd_ne hPQ
      have hdP : P.natDegree ≠ 0 := by
        intro h0
        exact hPd_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
      have hlc : (P * Q.derivative).leadingCoeff = (Q * P.derivative).leadingCoeff :=
        congrArg Polynomial.leadingCoeff hPQ
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_derivative, Polynomial.leadingCoeff_derivative] at hlc
      have hA_lc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
      have hB_lc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
      have hcast : (Q.natDegree : K) = (P.natDegree : K) := by
        apply mul_left_cancel₀ (mul_ne_zero hA_lc hB_lc)
        linear_combination hlc
      exact_mod_cast hcast.symm
  have hdAB : A.natDegree = B.natDegree := hdeg_eq hA hB hw
  let α : K := B.leadingCoeff / A.leadingCoeff
  have hα_ne : α ≠ 0 := div_ne_zero
    (Polynomial.leadingCoeff_ne_zero.mpr hB)
    (Polynomial.leadingCoeff_ne_zero.mpr hA)
  refine ⟨α, hα_ne, ?_⟩
  let B₁ : Polynomial K := B - Polynomial.C α * A
  suffices hB₁0 : B₁ = 0 by
    linear_combination hB₁0
  by_contra hB₁_ne
  have hw₁ : A * B₁.derivative = B₁ * A.derivative := by
    dsimp [B₁]
    rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul]
    linear_combination hw
  have hd₁ : A.natDegree = B₁.natDegree := hdeg_eq hA hB₁_ne hw₁
  have hlt : B₁.natDegree < A.natDegree := by
    have hle : B₁.natDegree ≤ max B.natDegree (Polynomial.C α * A).natDegree :=
      Polynomial.natDegree_sub_le B (Polynomial.C α * A)
    have hCA_deg : (Polynomial.C α * A).natDegree = A.natDegree :=
      Polynomial.natDegree_C_mul hα_ne
    by_contra hnot_lt
    have heq : B₁.natDegree = A.natDegree := by omega
    have hcoeff : B₁.coeff A.natDegree = 0 := by
      dsimp [B₁]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have h1 : B.coeff A.natDegree = B.leadingCoeff := by
        rw [hdAB]; rfl
      have h2 : A.coeff A.natDegree = A.leadingCoeff := rfl
      rw [h1, h2]
      dsimp [α]
      rw [div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hA), sub_self]
    rw [← heq] at hcoeff
    exact Polynomial.leadingCoeff_ne_zero.mpr hB₁_ne hcoeff
  omega

/-- **Geometric Characterization of Non-Collinear Polynomial Curves**:
`p' q'' ≠ q' p''` holds if and only if `(p(w), q(w))` does not lie on any affine straight line
`a X + b Y = c` (`(a, b) ≠ (0, 0)`) in `𝔸²_K`. -/
theorem wronskian_ne_zero_iff_not_collinear (p q : Polynomial K) :
    p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative ↔
      ¬ ∃ a b c : K, (a ≠ 0 ∨ b ≠ 0) ∧
          Polynomial.C a * p + Polynomial.C b * q = Polynomial.C c := by
  constructor
  · rintro hne ⟨a, b, c, hab, hline⟩
    apply hne
    have hd1 := congrArg Polynomial.derivative hline
    simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_C]
      at hd1
    have hd2 := congrArg Polynomial.derivative hd1
    simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_zero]
      at hd2
    rcases hab with ha | hb
    · have hp1 : p.derivative = Polynomial.C (-b / a) * q.derivative := by
        apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr ha)
        rw [← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ ha]
        simp only [map_neg]
        linear_combination hd1
      have hp2 : p.derivative.derivative = Polynomial.C (-b / a) * q.derivative.derivative := by
        rw [hp1, Polynomial.derivative_C_mul]
      rw [hp2, hp1]
      ring
    · have hq1 : q.derivative = Polynomial.C (-a / b) * p.derivative := by
        apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hb)
        rw [← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ hb]
        simp only [map_neg]
        linear_combination hd1
      have hq2 : q.derivative.derivative = Polynomial.C (-a / b) * p.derivative.derivative := by
        rw [hq1, Polynomial.derivative_C_mul]
      rw [hq2, hq1]
      ring
  · intro hnot hw
    apply hnot
    by_cases hp' : p.derivative = 0
    · exact ⟨1, 0, p.coeff 0, Or.inl one_ne_zero, by
        simp [← eq_C_of_derivative_eq_zero hp']⟩
    by_cases hq' : q.derivative = 0
    · exact ⟨0, 1, q.coeff 0, Or.inr one_ne_zero, by
        simp [← eq_C_of_derivative_eq_zero hq']⟩
    obtain ⟨α, hα, hqp⟩ := exists_C_mul_of_wronskian_eq_zero hp' hq' hw
    have hd0 : (q - Polynomial.C α * p).derivative = 0 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, hqp, sub_self]
    have hC := eq_C_of_derivative_eq_zero hd0
    refine ⟨-α, 1, (q - Polynomial.C α * p).coeff 0, Or.inr one_ne_zero, ?_⟩
    simp only [map_neg, map_one, one_mul]
    linear_combination hC

end WronskianAndCollinearity

section SweepDefinitionsAndJacobian

variable {K : Type*} [Field K] [CharZero K]

/-- First coordinate `T₁(γ, w) = p(w) + γ u(w)` of a planar tangent sweep in `K[γ, w]`
(`X 0 = γ`, `X 1 = w`). -/
noncomputable def sweepT₁ (p u : Polynomial K) : MvPolynomial (Fin 2) K :=
  Polynomial.aeval (X (1 : Fin 2)) p + X (0 : Fin 2) * Polynomial.aeval (X (1 : Fin 2)) u

/-- Second coordinate `T₂(γ, w) = q(w) + γ v(w)` of a planar tangent sweep in `K[γ, w]`
(`X 0 = γ`, `X 1 = w`). -/
noncomputable def sweepT₂ (q v : Polynomial K) : MvPolynomial (Fin 2) K :=
  Polynomial.aeval (X (1 : Fin 2)) q + X (0 : Fin 2) * Polynomial.aeval (X (1 : Fin 2)) v

omit [CharZero K] in
theorem pderiv_zero_aeval_X_one (f : Polynomial K) :
    pderiv (0 : Fin 2) (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    induction n with
    | zero => simp
    | succ k ih =>
      have hm : (Polynomial.monomial (k + 1) a) =
          Polynomial.monomial k a * Polynomial.X := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ]
        ring
      rw [hm, map_mul, Polynomial.aeval_X, Derivation.leibniz, ih]
      simp [pderiv_X]

omit [CharZero K] in
theorem pderiv_one_aeval_X_one (f : Polynomial K) :
    pderiv (1 : Fin 2) (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) f.derivative := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    induction n with
    | zero => simp
    | succ k ih =>
      have hm : (Polynomial.monomial (k + 1) a) =
          Polynomial.monomial k a * Polynomial.X := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ]
        ring
      rw [hm, map_mul, Polynomial.aeval_X, Derivation.leibniz, ih, pderiv_X_self,
        Polynomial.derivative_mul, Polynomial.derivative_X, map_add, map_mul, map_mul,
        Polynomial.aeval_X]
      simp only [smul_eq_mul, map_one]
      ring

omit [CharZero K] in
/-- Explicit Jacobian determinant of a tangent sweep `(p(w) + γ u(w), q(w) + γ v(w))`
satisfying `p' v = q' u`: `[T₁, T₂] = γ · (u v' - v u')(w)`. -/
theorem jacobianBracket_sweep {p q u v : Polynomial K}
    (hpar : p.derivative * v = q.derivative * u) :
    jacobianBracket (sweepT₁ p u) (sweepT₂ q v) =
      X (0 : Fin 2) * Polynomial.aeval (X (1 : Fin 2)) (u * v.derivative - v * u.derivative) := by
  have hpar_ev := congrArg (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)) hpar
  simp only [map_mul] at hpar_ev
  unfold jacobianBracket sweepT₁ sweepT₂
  simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_self,
    show pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 by
      rw [pderiv_X]; simp,
    pderiv_zero_aeval_X_one, pderiv_one_aeval_X_one, map_sub, map_mul]
  linear_combination -hpar_ev

omit [CharZero K] in
theorem velocity_wronskian_ne_zero {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) :
    u * v.derivative - v * u.derivative ≠ 0 := by
  have hd := congrArg Polynomial.derivative hpar
  simp only [Polynomial.derivative_mul] at hd
  have hid : p.derivative ^ 2 * (u * v.derivative - v * u.derivative) =
      (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) * u ^ 2 := by
    calc p.derivative ^ 2 * (u * v.derivative - v * u.derivative)
        = p.derivative * u * (p.derivative * v.derivative) -
            p.derivative * (p.derivative * v) * u.derivative := by ring
      _ = p.derivative * u *
            (q.derivative.derivative * u + q.derivative * u.derivative -
              p.derivative.derivative * v) -
            p.derivative * (q.derivative * u) * u.derivative := by
          rw [show p.derivative * v.derivative =
            q.derivative.derivative * u + q.derivative * u.derivative -
              p.derivative.derivative * v by linear_combination hd]
          rw [hpar]
      _ = p.derivative * q.derivative.derivative * u ^ 2 -
            p.derivative.derivative * (p.derivative * v) * u := by ring
      _ = (p.derivative * q.derivative.derivative -
            q.derivative * p.derivative.derivative) * u ^ 2 := by
          rw [hpar]; ring
  intro h0
  rw [h0, mul_zero] at hid
  have hsub_ne :
      p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative ≠ 0 :=
    sub_ne_zero.mpr hwr
  exact mul_ne_zero hsub_ne (pow_ne_zero 2 hu) hid.symm

omit [CharZero K] in
theorem aeval_X_one_injective :
    Function.Injective
      (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) :
        Polynomial K →ₐ[K] MvPolynomial (Fin 2) K) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h1 := congrArg (bivToPolyPoly K) hf
  rw [map_zero, ← bivToPolyPoly_symm_C, AlgEquiv.apply_symm_apply] at h1
  exact Polynomial.C_injective (by simpa using h1)

omit [CharZero K] in
theorem jacobianBracket_sweep_ne_zero {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) :
    jacobianBracket (sweepT₁ p u) (sweepT₂ q v) ≠ 0 := by
  rw [jacobianBracket_sweep hpar]
  have hw_ne := velocity_wronskian_ne_zero hwr hpar hu
  have hev_ne : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)
      (u * v.derivative - v * u.derivative) ≠ 0 := fun h0 =>
    hw_ne (aeval_X_one_injective (by simpa using h0))
  exact mul_ne_zero (MvPolynomial.X_ne_zero 0) hev_ne

/-- Any two bivariate polynomials `T₁, T₂` over a characteristic-zero field `K` with nonzero
Jacobian determinant `[T₁, T₂] ≠ 0` are algebraically independent over `K`. -/
theorem aeval_injective_of_jacobianBracket_ne_zero {T₁ T₂ : MvPolynomial (Fin 2) K}
    (hjb_ne : jacobianBracket T₁ T₂ ≠ 0) :
    Function.Injective
      (MvPolynomial.aeval ![T₁, T₂] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  induction hn : P.totalDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hP0 : P = 0
    · exact hP0
    · exfalso
      by_cases hn0 : n = 0
      · have htd : P.totalDegree = 0 := hn.trans hn0
        have hPC : P = MvPolynomial.C (P.coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
        rw [hPC, MvPolynomial.aeval_C] at hP
        have hc0 : P.coeff 0 = 0 :=
          (RingHom.injective (algebraMap K (MvPolynomial (Fin 2) K)))
            (hP.trans (map_zero _).symm)
        exact hP0 (by rw [hPC, hc0, map_zero])
      · have hpos : 0 < P.totalDegree := by omega
        rcases exists_pderiv_ne_zero_of_totalDegree_pos hpos with hd0 | hd1
        · have hjb := jacobianBracket_X_right T₁ T₂ P
          rw [hP, show jacobianBracket 0 T₂ = 0 by unfold jacobianBracket; simp] at hjb
          have hev0 : MvPolynomial.aeval ![T₁, T₂] (pderiv 0 P) = 0 :=
            (mul_eq_zero.mp hjb.symm).resolve_right hjb_ne
          exact hd0 (ih _ (hn ▸ totalDegree_pderiv_lt_of_ne_zero hd0) (pderiv 0 P) hev0 rfl)
        · have hjb := jacobianBracket_X_left T₁ T₂ P
          rw [hP, show jacobianBracket T₁ 0 = 0 by unfold jacobianBracket; simp] at hjb
          have hev1 : MvPolynomial.aeval ![T₁, T₂] (pderiv 1 P) = 0 :=
            (mul_eq_zero.mp hjb.symm).resolve_right hjb_ne
          exact hd1 (ih _ (hn ▸ totalDegree_pderiv_lt_of_ne_zero hd1) (pderiv 1 P) hev1 rfl)

theorem aeval_sweep_injective {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) :
    Function.Injective
      (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] :
        MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K) :=
  aeval_injective_of_jacobianBracket_ne_zero (jacobianBracket_sweep_ne_zero hwr hpar hu)

end SweepDefinitionsAndJacobian

section TaylorAndEvenValuation

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem bivToPolyPoly_X_zero :
    bivToPolyPoly K (X 0) = Polynomial.X := by
  let e₀ : MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K :=
    (MvPolynomial.finSuccEquiv K 0).trans
      (Polynomial.mapAlgEquiv (R := K) (MvPolynomial.isEmptyAlgEquiv K (Fin 0)))
  change Polynomial.mapAlgEquiv (R := K) e₀ ((MvPolynomial.finSuccEquiv K 1) (X 0)) =
    Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_zero]
  change Polynomial.X.map e₀.toAlgHom.toRingHom = Polynomial.X
  simp

omit [CharZero K] in
theorem bivToPolyPoly_aeval_X_one (f : Polynomial K) :
    bivToPolyPoly K (Polynomial.aeval (X (1 : Fin 2)) f) = Polynomial.C f := by
  rw [← bivToPolyPoly_symm_C K f, AlgEquiv.apply_symm_apply]

omit [CharZero K] in
theorem bivToPolyPoly_sweepT₁ (p u : Polynomial K) :
    bivToPolyPoly K (sweepT₁ p u) = Polynomial.C p + Polynomial.X * Polynomial.C u := by
  unfold sweepT₁
  rw [map_add, map_mul, bivToPolyPoly_aeval_X_one, bivToPolyPoly_aeval_X_one,
    bivToPolyPoly_X_zero]

omit [CharZero K] in
theorem bivToPolyPoly_sweepT₂ (q v : Polynomial K) :
    bivToPolyPoly K (sweepT₂ q v) = Polynomial.C q + Polynomial.X * Polynomial.C v := by
  unfold sweepT₂
  rw [map_add, map_mul, bivToPolyPoly_aeval_X_one, bivToPolyPoly_aeval_X_one,
    bivToPolyPoly_X_zero]

omit [CharZero K] in
/-- Univariate derivative chain rule for `P(p(w), q(w))`. -/
theorem derivative_aeval_curve (p q : Polynomial K) (P : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval ![p, q] P).derivative =
      MvPolynomial.aeval ![p, q] (pderiv 0 P) * p.derivative +
        MvPolynomial.aeval ![p, q] (pderiv 1 P) * q.derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ h1 h2 =>
    simp only [map_add, h1, h2]
    ring
  | mul_X P₁ j ih =>
    fin_cases j
    · simp only [Fin.zero_eta, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Polynomial.derivative_mul, Derivation.leibniz, pderiv_X_self,
        show pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 by
          rw [pderiv_X]; simp,
        smul_eq_mul, map_add, map_one, map_zero, ih]
      ring
    · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
        Polynomial.derivative_mul, Derivation.leibniz, pderiv_X_self,
        show pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) K) = 0 by
          rw [pderiv_X]; simp,
        smul_eq_mul, map_add, map_one, map_zero, ih]
      ring

omit [CharZero K] in
/-- Exact Taylor coefficients in `γ^0, γ^1, γ^2` of `P(p(w) + γ u(w), q(w) + γ v(w))`
inside `(Polynomial K)[γ]`. -/
theorem coeff_bivToPolyPoly_aeval_sweep (p q u v : Polynomial K) (P : MvPolynomial (Fin 2) K) :
    let g := bivToPolyPoly K (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P)
    g.coeff 0 = MvPolynomial.aeval ![p, q] P ∧
    g.coeff 1 = MvPolynomial.aeval ![p, q] (pderiv 0 P) * u +
      MvPolynomial.aeval ![p, q] (pderiv 1 P) * v ∧
    (2 : Polynomial K) * g.coeff 2 =
      MvPolynomial.aeval ![p, q] (pderiv 0 (pderiv 0 P)) * u ^ 2 +
        (2 : Polynomial K) * MvPolynomial.aeval ![p, q] (pderiv 0 (pderiv 1 P)) * u * v +
        MvPolynomial.aeval ![p, q] (pderiv 1 (pderiv 1 P)) * v ^ 2 := by
  have hlin_mul : ∀ (g : Polynomial (Polynomial K)) (a b : Polynomial K),
      (g * (Polynomial.C a + Polynomial.X * Polynomial.C b)).coeff 0 = g.coeff 0 * a ∧
      (g * (Polynomial.C a + Polynomial.X * Polynomial.C b)).coeff 1 =
        g.coeff 1 * a + g.coeff 0 * b ∧
      (2 : Polynomial K) * (g * (Polynomial.C a + Polynomial.X * Polynomial.C b)).coeff 2 =
        ((2 : Polynomial K) * g.coeff 2) * a + (2 : Polynomial K) * g.coeff 1 * b := by
    intro g a b
    have hXC : Polynomial.X * Polynomial.C b = Polynomial.C b * Polynomial.X := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, hXC, ← mul_assoc,
        Polynomial.coeff_mul_X_zero, add_zero]
    · rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, hXC, ← mul_assoc,
        Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    · rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, hXC, ← mul_assoc,
        Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      ring
  induction P using MvPolynomial.induction_on with
  | C a =>
    dsimp
    have h1 : MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (MvPolynomial.C a) =
        MvPolynomial.C a := by simp [MvPolynomial.algebraMap_eq]
    have h2 : bivToPolyPoly K (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      rfl
    rw [h1, h2]
    simp [Polynomial.algebraMap_eq]
  | add P₁ P₂ h1 h2 =>
    dsimp at h1 h2 ⊢
    rcases h1 with ⟨h10, h11, h12⟩
    rcases h2 with ⟨h20, h21, h22⟩
    simp only [map_add, Polynomial.coeff_add, h10, h20, h11, h21]
    refine ⟨trivial, by ring, ?_⟩
    calc (2 : Polynomial K) *
          ((bivToPolyPoly K (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P₁)).coeff 2 +
            (bivToPolyPoly K (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P₂)).coeff 2)
        = (2 : Polynomial K) *
            (bivToPolyPoly K (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P₁)).coeff 2 +
          (2 : Polynomial K) *
            (bivToPolyPoly K (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P₂)).coeff 2 := by
          ring
      _ = _ := by rw [h12, h22]; ring
  | mul_X P₁ j ih =>
    dsimp at ih ⊢
    rcases ih with ⟨ih0, ih1, ih2⟩
    fin_cases j
    · simp only [Fin.zero_eta, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        bivToPolyPoly_sweepT₁]
      obtain ⟨hm0, hm1, hm2⟩ :=
        hlin_mul (bivToPolyPoly K (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P₁)) p u
      simp only [Derivation.leibniz, pderiv_X_self,
        show pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 by
          rw [pderiv_X]; simp,
        smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, map_add, map_mul,
        MvPolynomial.aeval_X, Matrix.cons_val_zero]
      rw [hm0, hm1, hm2, ih0, ih1, ih2]
      exact ⟨rfl, by ring, by ring⟩
    · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
        bivToPolyPoly_sweepT₂]
      obtain ⟨hm0, hm1, hm2⟩ :=
        hlin_mul (bivToPolyPoly K (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P₁)) q v
      simp only [Derivation.leibniz, pderiv_X_self,
        show pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) K) = 0 by
          rw [pderiv_X]; simp,
        smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, map_add, map_mul,
        MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hm0, hm1, hm2, ih0, ih1, ih2]
      exact ⟨rfl, by ring, by ring⟩

omit [CharZero K] in
/-- Every polynomial curve `(p(w), q(w))` satisfies a nonzero algebraic relation `H(p, q) = 0`,
and any relation of minimal total degree generates the prime kernel of `aeval ![p, q]`. -/
theorem exists_irreducible_curve_relation {p q : Polynomial K}
    (hp' : p.derivative ≠ 0) :
    ∃ H : MvPolynomial (Fin 2) K,
      Irreducible H ∧
      (∀ P : MvPolynomial (Fin 2) K, MvPolynomial.aeval ![p, q] P = 0 ↔ H ∣ P) := by
  classical
  have hex_rel : ∃ H₀ : MvPolynomial (Fin 2) K, H₀ ≠ 0 ∧ MvPolynomial.aeval ![p, q] H₀ = 0 := by
    let D : ℕ := max p.natDegree q.natDegree + 1
    let N : ℕ := 2 * D + 2
    let B : ℕ := N * D + N * D + 1
    have hcard_gt : B < Fintype.card (Fin (N + 1) × Fin (N + 1)) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      dsimp only [B, N]
      nlinarith
    let trunc : Polynomial K →ₗ[K] (Fin B → K) :=
      { toFun := fun f k => f.coeff k.1
        map_add' := fun f g => by ext k; simp
        map_smul' := fun c f => by ext k; simp }
    let vecs : Fin (N + 1) × Fin (N + 1) → (Fin B → K) :=
      fun ij => trunc (p ^ ij.1.1 * q ^ ij.2.1)
    have hdep : ¬ LinearIndependent K vecs := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      rw [Module.finrank_pi, Fintype.card_fin] at hle
      omega
    rw [Fintype.not_linearIndependent_iff] at hdep
    rcases hdep with ⟨c, hc_sum, ij₀, hij₀⟩
    let H₀ : MvPolynomial (Fin 2) K :=
      ∑ ij : Fin (N + 1) × Fin (N + 1), monomXY ij.1.1 ij.2.1 (c ij)
    have hH₀_ne : H₀ ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun G : MvPolynomial (Fin 2) K => coeffXY G ij₀.1.1 ij₀.2.1) h0
      dsimp [H₀, coeffXY, monomXY] at hcoeff
      rw [MvPolynomial.coeff_sum] at hcoeff
      have hsum_eq : (∑ ij : Fin (N + 1) × Fin (N + 1),
          (MvPolynomial.monomial (xyExp ij.1.1 ij.2.1) (c ij)).coeff
            (xyExp ij₀.1.1 ij₀.2.1)) = c ij₀ := by
        rw [Finset.sum_eq_single ij₀]
        · simp [MvPolynomial.coeff_monomial]
        · intro ij _ hij_ne
          rw [MvPolynomial.coeff_monomial]
          split_ifs with hxy
          · rcases xyExp_inj hxy with ⟨h1, h2⟩
            exact False.elim (hij_ne (Prod.ext (Fin.ext h1) (Fin.ext h2)))
          · rfl
        · intro hmem; exact False.elim (hmem (Finset.mem_univ ij₀))
      rw [hsum_eq] at hcoeff
      exact hij₀ hcoeff
    refine ⟨H₀, hH₀_ne, ?_⟩
    have hevH₀_eq : MvPolynomial.aeval ![p, q] H₀ = ∑ ij : Fin (N + 1) × Fin (N + 1),
        Polynomial.C (c ij) * (p ^ ij.1.1 * q ^ ij.2.1) := by
      dsimp [H₀, monomXY]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp [xyExp]
    have hdeg_le : ∀ ij : Fin (N + 1) × Fin (N + 1),
        (Polynomial.C (c ij) * (p ^ ij.1.1 * q ^ ij.2.1)).natDegree < B := by
      intro ij
      have h1 : (Polynomial.C (c ij) * (p ^ ij.1.1 * q ^ ij.2.1)).natDegree ≤
          (Polynomial.C (c ij)).natDegree + (p ^ ij.1.1 * q ^ ij.2.1).natDegree :=
        Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_C, zero_add] at h1
      have h2 : (p ^ ij.1.1 * q ^ ij.2.1).natDegree ≤
          (p ^ ij.1.1).natDegree + (q ^ ij.2.1).natDegree := Polynomial.natDegree_mul_le
      have h3 : (p ^ ij.1.1).natDegree ≤ ij.1.1 * p.natDegree := Polynomial.natDegree_pow_le
      have h4 : (q ^ ij.2.1).natDegree ≤ ij.2.1 * q.natDegree := Polynomial.natDegree_pow_le
      have hij1 : ij.1.1 ≤ N := Nat.le_of_lt_succ ij.1.2
      have hij2 : ij.2.1 ≤ N := Nat.le_of_lt_succ ij.2.2
      have hpD : p.natDegree ≤ D := le_trans (le_max_left _ _) (Nat.le_succ _)
      have hqD : q.natDegree ≤ D := le_trans (le_max_right _ _) (Nat.le_succ _)
      have hmul1 : ij.1.1 * p.natDegree ≤ N * D := Nat.mul_le_mul hij1 hpD
      have hmul2 : ij.2.1 * q.natDegree ≤ N * D := Nat.mul_le_mul hij2 hqD
      dsimp [B]
      omega
    ext m
    rw [Polynomial.coeff_zero]
    by_cases hm : m < B
    · have htr := congrArg (fun f : Fin B → K => f ⟨m, hm⟩) hc_sum
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at htr
      rw [hevH₀_eq, Polynomial.finsetSum_coeff]
      simpa [trunc, vecs, Polynomial.coeff_C_mul] using htr
    · rw [hevH₀_eq, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro ij _
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hdeg_le ij) (by omega))
  have hex_deg : ∃ d : ℕ, ∃ H : MvPolynomial (Fin 2) K,
      H ≠ 0 ∧ MvPolynomial.aeval ![p, q] H = 0 ∧ H.totalDegree = d := by
    rcases hex_rel with ⟨H₀, h0, hev⟩
    exact ⟨H₀.totalDegree, H₀, h0, hev, rfl⟩
  let d_min := Nat.find hex_deg
  obtain ⟨H, hH_ne, hH_ev, hH_deg⟩ := Nat.find_spec hex_deg
  have hH_min : ∀ Q : MvPolynomial (Fin 2) K,
      Q ≠ 0 → MvPolynomial.aeval ![p, q] Q = 0 → H.totalDegree ≤ Q.totalDegree := by
    intro Q hQ_ne hQ_ev
    rw [hH_deg]
    exact Nat.find_min' hex_deg ⟨Q, hQ_ne, hQ_ev, rfl⟩
  have hH_nu : ¬ IsUnit H := by
    intro hu
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
    rcases hu with ⟨c, hc_u, hHc⟩
    rw [hHc, MvPolynomial.aeval_C, Polynomial.algebraMap_eq] at hH_ev
    exact hc_u.ne_zero (Polynomial.C_injective (by simpa using hH_ev))
  have hH_irr : Irreducible H := by
    refine ⟨hH_nu, ?_⟩
    intro A B hAB
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hAu, hBu⟩
    have hA_ne : A ≠ 0 := by rintro rfl; simp at hAB; exact hH_ne hAB
    have hB_ne : B ≠ 0 := by rintro rfl; simp at hAB; exact hH_ne hAB
    have hAtd : 0 < A.totalDegree := by
      by_contra hle
      have h0 : A.totalDegree = 0 := Nat.eq_zero_of_not_pos hle
      have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have hc0 : A.coeff 0 ≠ 0 := fun hc => hA_ne (by rw [hAC, hc, map_zero])
      exact hAu (hAC ▸ (Ne.isUnit hc0).map MvPolynomial.C)
    have hBtd : 0 < B.totalDegree := by
      by_contra hle
      have h0 : B.totalDegree = 0 := Nat.eq_zero_of_not_pos hle
      have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have hc0 : B.coeff 0 ≠ 0 := fun hc => hB_ne (by rw [hBC, hc, map_zero])
      exact hBu (hBC ▸ (Ne.isUnit hc0).map MvPolynomial.C)
    have htd_mul : H.totalDegree = A.totalDegree + B.totalDegree := by
      rw [hAB, MvPolynomial.totalDegree_mul_of_isDomain hA_ne hB_ne]
    have hev_mul : MvPolynomial.aeval ![p, q] A * MvPolynomial.aeval ![p, q] B = 0 := by
      rw [← map_mul, ← hAB, hH_ev]
    rcases mul_eq_zero.mp hev_mul with hA_ev | hB_ev
    · have := hH_min A hA_ne hA_ev; omega
    · have := hH_min B hB_ne hB_ev; omega
  refine ⟨H, hH_irr, fun P => ⟨?_, ?_⟩⟩
  · intro hP_ev
    by_contra hndvd
    have hrel : IsRelPrime H P := (Irreducible.isRelPrime_iff_not_dvd hH_irr).mpr hndvd
    obtain ⟨⟨A₁, B₁, R₁, hR₁_ne, hEq₁⟩, _⟩ := exists_univariate_eliminants_of_isRelPrime hrel
    have hev₁ := congrArg (MvPolynomial.aeval (R := K) ![p, q]) hEq₁
    have haev_R₁ : MvPolynomial.aeval ![p, q]
        (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) R₁) =
        Polynomial.aeval p R₁ := by
      have hcomp : (MvPolynomial.aeval ![p, q]).comp
          (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K)) =
          Polynomial.aeval p := by
        apply Polynomial.algHom_ext
        simp
      exact congrArg (fun f : Polynomial K →ₐ[K] Polynomial K => f R₁) hcomp
    simp only [map_add, map_mul, hH_ev, hP_ev, mul_zero, add_zero, haev_R₁] at hev₁
    have hp_deg : 0 < p.natDegree := by
      by_contra hle
      have h0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos hle
      exact hp' (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
    by_cases hR₁_deg : R₁.natDegree = 0
    · have hRC := Polynomial.eq_C_of_natDegree_eq_zero hR₁_deg
      have hc0 : R₁.coeff 0 ≠ 0 := fun h0 => hR₁_ne (by rw [hRC, h0, Polynomial.C_0])
      rw [hRC, Polynomial.aeval_C, Polynomial.algebraMap_eq] at hev₁
      exact hc0 (Polynomial.C_injective (by simpa using hev₁.symm))
    · have haev_eq_comp : ∀ R : Polynomial K, Polynomial.aeval p R = R.comp p := by
        intro R
        induction R using Polynomial.induction_on' with
        | add f g hf hg => simp [map_add, Polynomial.add_comp, hf, hg]
        | monomial n a =>
          simp [Polynomial.monomial_comp, Polynomial.aeval_monomial, Polynomial.algebraMap_eq]
      have hnd_pos : (Polynomial.aeval p R₁).natDegree = R₁.natDegree * p.natDegree := by
        rw [haev_eq_comp R₁, Polynomial.natDegree_comp]
      rw [← hev₁, Polynomial.natDegree_zero] at hnd_pos
      exact mul_ne_zero hR₁_deg (Nat.ne_of_gt hp_deg) hnd_pos.symm
  · rintro ⟨Q, rfl⟩
    rw [map_mul, hH_ev, zero_mul]

/-- The minimal curve relation `H` of a non-collinear curve `(p, q)` pulls back under the tangent
sweep `(T₁, T₂)` to have exact `γ`-adic trailing degree `2`. -/
theorem natTrailingDegree_sweep_curve_relation {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    {H : MvPolynomial (Fin 2) K} (hH_irr : Irreducible H)
    (hH_ker : ∀ P : MvPolynomial (Fin 2) K, MvPolynomial.aeval ![p, q] P = 0 ↔ H ∣ P) :
    (bivToPolyPoly K (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] H)).natTrailingDegree = 2 := by
  have hp' : p.derivative ≠ 0 := by
    intro h0
    apply hwr
    simp [h0]
  let g := bivToPolyPoly K (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] H)
  have hg_ne : g ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] H = 0 :=
      (bivToPolyPoly K).injective (by simpa [g] using h0)
    exact hH_irr.ne_zero (aeval_sweep_injective hwr hpar hu (by simpa using h1))
  obtain ⟨hc0, hc1, hc2⟩ := coeff_bivToPolyPoly_aeval_sweep p q u v H
  change g.coeff 0 = _ at hc0
  change g.coeff 1 = _ at hc1
  change (2 : Polynomial K) * g.coeff 2 = _ at hc2
  have hH_ev : MvPolynomial.aeval ![p, q] H = 0 := (hH_ker H).mpr dvd_rfl
  have hg0 : g.coeff 0 = 0 := hc0.trans hH_ev
  have hd_ev : MvPolynomial.aeval ![p, q] (pderiv 0 H) * p.derivative +
      MvPolynomial.aeval ![p, q] (pderiv 1 H) * q.derivative = 0 := by
    rw [← derivative_aeval_curve, hH_ev, Polynomial.derivative_zero]
  have hg1 : g.coeff 1 = 0 := by
    apply mul_left_cancel₀ hp'
    rw [mul_zero, hc1]
    calc p.derivative *
          (MvPolynomial.aeval ![p, q] (pderiv 0 H) * u +
            MvPolynomial.aeval ![p, q] (pderiv 1 H) * v)
        = MvPolynomial.aeval ![p, q] (pderiv 0 H) * p.derivative * u +
            MvPolynomial.aeval ![p, q] (pderiv 1 H) * (p.derivative * v) := by ring
      _ = (MvPolynomial.aeval ![p, q] (pderiv 0 H) * p.derivative +
            MvPolynomial.aeval ![p, q] (pderiv 1 H) * q.derivative) * u := by
          rw [hpar]; ring
      _ = 0 := by rw [hd_ev, zero_mul]
  have hHY_ne : MvPolynomial.aeval ![p, q] (pderiv 1 H) ≠ 0 := by
    intro hHY0
    have hHX0 : MvPolynomial.aeval ![p, q] (pderiv 0 H) = 0 := by
      rw [hHY0, zero_mul, add_zero] at hd_ev
      exact (mul_eq_zero.mp hd_ev).resolve_right hp'
    have hd1_zero : pderiv (1 : Fin 2) H = 0 := by
      by_contra hne
      rcases (hH_ker (pderiv 1 H)).mp hHY0 with ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := fun h0 => hne (by simp [hQ, h0])
      have hlt := totalDegree_pderiv_lt_of_ne_zero hne
      have htd := MvPolynomial.totalDegree_mul_of_isDomain hH_irr.ne_zero hQ_ne
      rw [← hQ] at htd
      omega
    have hd0_zero : pderiv (0 : Fin 2) H = 0 := by
      by_contra hne
      rcases (hH_ker (pderiv 0 H)).mp hHX0 with ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := fun h0 => hne (by simp [hQ, h0])
      have hlt := totalDegree_pderiv_lt_of_ne_zero hne
      have htd := MvPolynomial.totalDegree_mul_of_isDomain hH_irr.ne_zero hQ_ne
      rw [← hQ] at htd
      omega
    have hH_td : 0 < H.totalDegree := by
      by_contra hle
      have h0 : H.totalDegree = 0 := Nat.eq_zero_of_not_pos hle
      have hHC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have hc : H.coeff 0 ≠ 0 := fun h => hH_irr.ne_zero (by rw [hHC, h, map_zero])
      exact hH_irr.not_isUnit (hHC ▸ (Ne.isUnit hc).map MvPolynomial.C)
    rcases exists_pderiv_ne_zero_of_totalDegree_pos hH_td with h0 | h1
    · exact h0 hd0_zero
    · exact h1 hd1_zero
  have hd2_ev := congrArg Polynomial.derivative hd_ev
  rw [Polynomial.derivative_zero, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_mul,
    derivative_aeval_curve, derivative_aeval_curve] at hd2_ev
  have hpderiv_comm : pderiv (1 : Fin 2) (pderiv 0 H) = pderiv 0 (pderiv 1 H) := by
    ext m
    have hs10 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = 0 := by simp
    have hs01 : (Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = 0 := by simp
    simp only [MvPolynomial.coeff_pderiv]
    rw [show m + Finsupp.single 0 1 + Finsupp.single 1 1 =
      m + Finsupp.single 1 1 + Finsupp.single 0 1 by abel]
    simp only [Finsupp.add_apply, hs10, hs01, add_zero]
    ring
  rw [hpderiv_comm] at hd2_ev
  have hg2_ne : g.coeff 2 ≠ 0 := by
    intro hg20
    have hprod : p.derivative ^ 3 * ((2 : Polynomial K) * g.coeff 2) =
        -MvPolynomial.aeval ![p, q] (pderiv 1 H) *
          (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) *
          u ^ 2 := by
      rw [hc2]
      have hrel1 : MvPolynomial.aeval ![p, q] (pderiv 0 H) * p.derivative =
          -MvPolynomial.aeval ![p, q] (pderiv 1 H) * q.derivative := by
        linear_combination hd_ev
      have hrel2 :
          MvPolynomial.aeval ![p, q] (pderiv 0 (pderiv 0 H)) * p.derivative ^ 2 +
            (2 : Polynomial K) * MvPolynomial.aeval ![p, q] (pderiv 0 (pderiv 1 H)) *
              p.derivative * q.derivative +
            MvPolynomial.aeval ![p, q] (pderiv 1 (pderiv 1 H)) * q.derivative ^ 2 =
          -(MvPolynomial.aeval ![p, q] (pderiv 0 H) * p.derivative.derivative +
            MvPolynomial.aeval ![p, q] (pderiv 1 H) * q.derivative.derivative) := by
        linear_combination hd2_ev
      calc p.derivative ^ 3 *
            (MvPolynomial.aeval ![p, q] (pderiv 0 (pderiv 0 H)) * u ^ 2 +
              (2 : Polynomial K) * MvPolynomial.aeval ![p, q] (pderiv 0 (pderiv 1 H)) * u * v +
              MvPolynomial.aeval ![p, q] (pderiv 1 (pderiv 1 H)) * v ^ 2)
          = p.derivative *
              (MvPolynomial.aeval ![p, q] (pderiv 0 (pderiv 0 H)) * p.derivative ^ 2 * u ^ 2 +
                (2 : Polynomial K) * MvPolynomial.aeval ![p, q] (pderiv 0 (pderiv 1 H)) *
                  p.derivative * u * (p.derivative * v) +
                MvPolynomial.aeval ![p, q] (pderiv 1 (pderiv 1 H)) * (p.derivative * v) ^ 2) := by
            ring
        _ = p.derivative *
              ((MvPolynomial.aeval ![p, q] (pderiv 0 (pderiv 0 H)) * p.derivative ^ 2 +
                (2 : Polynomial K) * MvPolynomial.aeval ![p, q] (pderiv 0 (pderiv 1 H)) *
                  p.derivative * q.derivative +
                MvPolynomial.aeval ![p, q] (pderiv 1 (pderiv 1 H)) * q.derivative ^ 2) *
                u ^ 2) := by
            rw [hpar]; ring
        _ = -((MvPolynomial.aeval ![p, q] (pderiv 0 H) * p.derivative) *
              p.derivative.derivative +
              MvPolynomial.aeval ![p, q] (pderiv 1 H) * p.derivative *
                q.derivative.derivative) * u ^ 2 := by
            rw [hrel2]; ring
        _ = -MvPolynomial.aeval ![p, q] (pderiv 1 H) *
              (p.derivative * q.derivative.derivative -
                q.derivative * p.derivative.derivative) * u ^ 2 := by
            rw [hrel1]; ring
    rw [hg20, mul_zero, mul_zero] at hprod
    exact mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr hHY_ne) (sub_ne_zero.mpr hwr))
      (pow_ne_zero 2 hu) hprod.symm
  apply le_antisymm
  · exact Polynomial.natTrailingDegree_le_of_ne_zero hg2_ne
  · refine Polynomial.le_natTrailingDegree hg_ne ?_
    intro m hm
    interval_cases m
    · exact hg0
    · exact hg1

/-- **Even Polynomial `γ`-Trailing Degree Theorem**:
for every nonzero bivariate polynomial `P ∈ K[X, Y]`, `P(T₁, T₂)` has even `γ`-adic trailing
degree in `(Polynomial K)[γ]`. -/
theorem even_natTrailingDegree_aeval_sweep {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) :
    Even (bivToPolyPoly K (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P)).natTrailingDegree := by
  have hp' : p.derivative ≠ 0 := fun h0 => hwr (by simp [h0])
  obtain ⟨H, hH_irr, hH_ker⟩ := exists_irreducible_curve_relation hp'
  have hH_ntd := natTrailingDegree_sweep_curve_relation hwr hpar hu hH_irr hH_ker
  have hH_td : 0 < H.totalDegree := by
    by_contra hle
    have h0 : H.totalDegree = 0 := Nat.eq_zero_of_not_pos hle
    have hHC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hc : H.coeff 0 ≠ 0 := fun h => hH_irr.ne_zero (by rw [hHC, h, map_zero])
    exact hH_irr.not_isUnit (hHC ▸ (Ne.isUnit hc).map MvPolynomial.C)
  induction hn : P.totalDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hdvd : H ∣ P
    · rcases hdvd with ⟨Q, rfl⟩
      have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul hP
      have htd_mul := MvPolynomial.totalDegree_mul_of_isDomain hH_irr.ne_zero hQ_ne
      have hgH_ne : bivToPolyPoly K (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] H) ≠ 0 :=
        fun h0 => hH_irr.ne_zero (aeval_sweep_injective hwr hpar hu
          ((bivToPolyPoly K).injective (by simpa using h0)))
      have hgQ_ne : bivToPolyPoly K (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) ≠ 0 :=
        fun h0 => hQ_ne (aeval_sweep_injective hwr hpar hu
          ((bivToPolyPoly K).injective (by simpa using h0)))
      rw [map_mul, map_mul, Polynomial.natTrailingDegree_mul hgH_ne hgQ_ne, hH_ntd]
      exact Even.add ⟨1, rfl⟩ (ih Q.totalDegree (by omega) hQ_ne rfl)
    · have hP_ev_ne : MvPolynomial.aeval ![p, q] P ≠ 0 := fun h0 => hdvd ((hH_ker P).mp h0)
      obtain ⟨hc0, _, _⟩ := coeff_bivToPolyPoly_aeval_sweep p q u v P
      have hcc_ne : Polynomial.constantCoeff
          (bivToPolyPoly K (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P)) ≠ 0 := by
        rw [Polynomial.constantCoeff_apply, hc0]
        exact hP_ev_ne
      rw [Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hcc_ne]
      exact Even.zero

end TaylorAndEvenValuation

section DiscreteGammaValuation

variable {K : Type*} [Field K]

/-- Nonnegative `γ`-adic order of a bivariate polynomial `G ∈ K[γ, w]`. -/
noncomputable def gammaOrdPoly (G : MvPolynomial (Fin 2) K) : ℕ :=
  (bivToPolyPoly K G).natTrailingDegree

theorem gammaOrdPoly_mul {A B : MvPolynomial (Fin 2) K} (hA : A ≠ 0) (hB : B ≠ 0) :
    gammaOrdPoly (A * B) = gammaOrdPoly A + gammaOrdPoly B := by
  unfold gammaOrdPoly
  have hA' : bivToPolyPoly K A ≠ 0 := fun h0 => hA ((bivToPolyPoly K).injective (by simpa using h0))
  have hB' : bivToPolyPoly K B ≠ 0 := fun h0 => hB ((bivToPolyPoly K).injective (by simpa using h0))
  rw [map_mul, Polynomial.natTrailingDegree_mul hA' hB']

theorem gammaOrdPoly_add_ge_min {A B : MvPolynomial (Fin 2) K}
    (hAB : A + B ≠ 0) :
    min (gammaOrdPoly A) (gammaOrdPoly B) ≤ gammaOrdPoly (A + B) := by
  unfold gammaOrdPoly
  have hAB' : bivToPolyPoly K (A + B) ≠ 0 := fun h0 =>
    hAB ((bivToPolyPoly K).injective (by simpa using h0))
  refine Polynomial.le_natTrailingDegree hAB' ?_
  intro m hm
  rw [map_add, Polynomial.coeff_add,
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hm (min_le_left _ _)),
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hm (min_le_right _ _)),
    add_zero]

theorem gammaOrdPoly_X_zero : gammaOrdPoly (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 1 := by
  unfold gammaOrdPoly
  rw [bivToPolyPoly_X_zero, Polynomial.natTrailingDegree_X]

/-- Well-defined `ℤ`-valued `γ`-adic discrete valuation on `K(γ, w)`
(`0` at `0`, and `ord_γ(A) - ord_γ(B)` for `z = A / B` with `A, B ≠ 0`). -/
noncomputable def gammaValuation (z : FractionRing (MvPolynomial (Fin 2) K)) : ℤ := by
  classical
  exact if hz : z = 0 then 0 else
    let A := (IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) z).choose
    let B := (IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) z).choose_spec.choose
    (gammaOrdPoly A : ℤ) - (gammaOrdPoly B : ℤ)

theorem gammaValuation_eq_sub {z : FractionRing (MvPolynomial (Fin 2) K)}
    {A B : MvPolynomial (Fin 2) K} (hA : A ≠ 0) (hB : B ≠ 0)
    (hz : z = algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) A /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B) :
    gammaValuation z = (gammaOrdPoly A : ℤ) - (gammaOrdPoly B : ℤ) := by
  classical
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hAF : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) A ≠ 0 :=
    fun h0 => hA (hinj (by simpa using h0))
  have hBF : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B ≠ 0 :=
    fun h0 => hB (hinj (by simpa using h0))
  have hz_ne : z ≠ 0 := by rw [hz]; exact div_ne_zero hAF hBF
  simp only [gammaValuation, hz_ne, ↓reduceDIte]
  let hdiv_z := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) z
  let A₀ := hdiv_z.choose
  let B₀ := hdiv_z.choose_spec.choose
  obtain ⟨hB₀_mem, hAB₀⟩ :
      B₀ ∈ nonZeroDivisors (MvPolynomial (Fin 2) K) ∧
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) A₀ /
          algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B₀ = z :=
    hdiv_z.choose_spec.choose_spec
  change (gammaOrdPoly A₀ : ℤ) - (gammaOrdPoly B₀ : ℤ) =
    (gammaOrdPoly A : ℤ) - (gammaOrdPoly B : ℤ)
  have hB₀_ne : B₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB₀_mem
  have hB₀F : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B₀ ≠ 0 :=
    fun h0 => hB₀_ne (hinj (by simpa using h0))
  have hA₀_ne : A₀ ≠ 0 := by
    intro h0
    apply hz_ne
    rw [← hAB₀, h0, map_zero, zero_div]
  have hcross : A₀ * B = A * B₀ := by
    apply hinj
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hB₀F hBF).mp (hAB₀.trans hz)
  have hord := congrArg gammaOrdPoly hcross
  rw [gammaOrdPoly_mul hA₀_ne hB, gammaOrdPoly_mul hA hB₀_ne] at hord
  omega

theorem gammaValuation_algebraMap {G : MvPolynomial (Fin 2) K} (hG : G ≠ 0) :
    gammaValuation
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G) =
      (gammaOrdPoly G : ℤ) := by
  have h1 : (1 : MvPolynomial (Fin 2) K) ≠ 0 := one_ne_zero
  have hdiv :
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G =
        algebraMap _ _ G / algebraMap _ _ (1 : MvPolynomial (Fin 2) K) := by
    simp
  rw [gammaValuation_eq_sub hG h1 hdiv]
  have hord1 : gammaOrdPoly (1 : MvPolynomial (Fin 2) K) = 0 := by
    unfold gammaOrdPoly
    rw [map_one, Polynomial.natTrailingDegree_one]
  omega

theorem gammaValuation_X_zero :
    gammaValuation
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) = 1 := by
  rw [gammaValuation_algebraMap (MvPolynomial.X_ne_zero 0), gammaOrdPoly_X_zero]
  rfl

theorem gammaValuation_mul {z₁ z₂ : FractionRing (MvPolynomial (Fin 2) K)}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    gammaValuation (z₁ * z₂) = gammaValuation z₁ + gammaValuation z₂ := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  obtain ⟨A₁, B₁, hB₁_mem, h1⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) z₁
  obtain ⟨A₂, B₂, hB₂_mem, h2⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) z₂
  have hB₁ : B₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB₁_mem
  have hB₂ : B₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB₂_mem
  have hA₁ : A₁ ≠ 0 := fun h0 => hz₁ (by rw [← h1, h0, map_zero, zero_div])
  have hA₂ : A₂ ≠ 0 := fun h0 => hz₂ (by rw [← h2, h0, map_zero, zero_div])
  have hmul : z₁ * z₂ = algebraMap _ _ (A₁ * A₂) / algebraMap _ _ (B₁ * B₂) := by
    rw [← h1, ← h2, map_mul, map_mul, div_mul_div_comm]
  rw [gammaValuation_eq_sub (mul_ne_zero hA₁ hA₂) (mul_ne_zero hB₁ hB₂) hmul,
    gammaValuation_eq_sub hA₁ hB₁ h1.symm,
    gammaValuation_eq_sub hA₂ hB₂ h2.symm,
    gammaOrdPoly_mul hA₁ hA₂, gammaOrdPoly_mul hB₁ hB₂]
  push_cast
  ring

theorem gammaValuation_add_ge_min {z₁ z₂ : FractionRing (MvPolynomial (Fin 2) K)}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hsum : z₁ + z₂ ≠ 0) :
    min (gammaValuation z₁) (gammaValuation z₂) ≤ gammaValuation (z₁ + z₂) := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  obtain ⟨A₁, B₁, hB₁_mem, h1⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) z₁
  obtain ⟨A₂, B₂, hB₂_mem, h2⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) z₂
  have hB₁ : B₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB₁_mem
  have hB₂ : B₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB₂_mem
  have hB₁F : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B₁ ≠ 0 :=
    fun h0 => hB₁ (hinj (by simpa using h0))
  have hB₂F : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B₂ ≠ 0 :=
    fun h0 => hB₂ (hinj (by simpa using h0))
  have hA₁ : A₁ ≠ 0 := fun h0 => hz₁ (by rw [← h1, h0, map_zero, zero_div])
  have hA₂ : A₂ ≠ 0 := fun h0 => hz₂ (by rw [← h2, h0, map_zero, zero_div])
  have hadd_div : z₁ + z₂ = algebraMap _ _ (A₁ * B₂ + A₂ * B₁) / algebraMap _ _ (B₁ * B₂) := by
    rw [← h1, ← h2, div_add_div _ _ hB₁F hB₂F, map_add, map_mul, map_mul, map_mul]
    congr 2
    ring
  have hnum_ne : A₁ * B₂ + A₂ * B₁ ≠ 0 := fun h0 =>
    hsum (by rw [hadd_div, h0, map_zero, zero_div])
  rw [gammaValuation_eq_sub hnum_ne (mul_ne_zero hB₁ hB₂) hadd_div,
    gammaValuation_eq_sub hA₁ hB₁ h1.symm,
    gammaValuation_eq_sub hA₂ hB₂ h2.symm,
    gammaOrdPoly_mul hB₁ hB₂]
  have hmin := gammaOrdPoly_add_ge_min hnum_ne
  rw [gammaOrdPoly_mul hA₁ hB₂, gammaOrdPoly_mul hA₂ hB₁] at hmin
  have hminZ : (min (gammaOrdPoly A₁ + gammaOrdPoly B₂) (gammaOrdPoly A₂ + gammaOrdPoly B₁) : ℤ) ≤
      (gammaOrdPoly (A₁ * B₂ + A₂ * B₁) : ℤ) := by exact_mod_cast hmin
  push_cast at hminZ ⊢
  omega

/-- The rational function subfield `K(T₁, T₂) ⊆ K(γ, w)` generated by a tangent sweep. -/
noncomputable def tangentSweepSubfield (p q u v : Polynomial K) :
    Subfield (FractionRing (MvPolynomial (Fin 2) K)) :=
  Subfield.closure
    (Set.range fun P : MvPolynomial (Fin 2) K =>
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P))

/-- **Universal Even Ramification Valuation Theorem**:
for every non-collinear polynomial curve `(p, q)` and every nonzero tangent-parallel velocity
`(u, v)`, every nonzero rational function `z ∈ K(T₁, T₂)ˣ` has **even** `γ`-adic valuation. -/
theorem even_gammaValuation_of_mem_sweepSubfield [CharZero K] {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    {z : FractionRing (MvPolynomial (Fin 2) K)}
    (hz_mem : z ∈ tangentSweepSubfield p q u v) (hz_ne : z ≠ 0) :
    Even (gammaValuation z) := by
  let ev : MvPolynomial (Fin 2) K →+* FractionRing (MvPolynomial (Fin 2) K) :=
    (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))).comp
      (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v]).toRingHom
  have hev_apply : ∀ P : MvPolynomial (Fin 2) K,
      ev P = algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P) := fun _ => rfl
  have hev_ne : ∀ {Q : MvPolynomial (Fin 2) K}, Q ≠ 0 → ev Q ≠ 0 := by
    intro Q hQ h0
    rw [hev_apply] at h0
    have h1 : MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q = 0 :=
      (IsFractionRing.to_map_eq_zero_iff).mp h0
    exact hQ (aeval_sweep_injective hwr hpar hu (by simpa using h1))
  let S : Subfield (FractionRing (MvPolynomial (Fin 2) K)) :=
    { carrier := {w | ∃ P Q : MvPolynomial (Fin 2) K, Q ≠ 0 ∧ w = ev P / ev Q}
      mul_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
        simp only [map_mul]
        exact div_mul_div_comm _ _ _ _
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
        rw [div_add_div _ _ (hev_ne hQ₁) (hev_ne hQ₂), map_add, map_mul, map_mul, map_mul]
        ring
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨P, Q, hQ, rfl⟩
        exact ⟨-P, Q, hQ, by simp [neg_div]⟩
      inv_mem' := by
        rintro _ ⟨P, Q, hQ, rfl⟩
        by_cases hP : P = 0
        · subst hP; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨Q, P, hP, inv_div _ _⟩ }
  have hle : tangentSweepSubfield p q u v ≤ S := by
    unfold tangentSweepSubfield
    rw [Subfield.closure_le]
    rintro _ ⟨P, rfl⟩
    exact ⟨P, 1, one_ne_zero, by rw [hev_apply, map_one, div_one]⟩
  rcases hle hz_mem with ⟨P, Q, hQ_ne, hdiv⟩
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hz_ne
    rw [hdiv, h0, map_zero, zero_div]
  have hPev_ne : MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P ≠ 0 := fun h0 =>
    hP_ne (aeval_sweep_injective hwr hpar hu (by simpa using h0))
  have hQev_ne : MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q ≠ 0 := fun h0 =>
    hQ_ne (aeval_sweep_injective hwr hpar hu (by simpa using h0))
  rw [hev_apply, hev_apply] at hdiv
  rw [gammaValuation_eq_sub hPev_ne hQev_ne hdiv]
  rcases even_natTrailingDegree_aeval_sweep hwr hpar hu hP_ne with ⟨kP, hkP⟩
  rcases even_natTrailingDegree_aeval_sweep hwr hpar hu hQ_ne with ⟨kQ, hkQ⟩
  refine ⟨(kP : ℤ) - (kQ : ℤ), ?_⟩
  unfold gammaOrdPoly
  rw [hkP, hkQ]
  push_cast
  ring

/-- Non-birationality of every non-collinear planar tangent sweep:
`K(T₁, T₂)` is strictly smaller than `K(γ, w)` because `γ` has odd valuation `1` while every
nonzero element of `K(T₁, T₂)` has even valuation. -/
theorem tangentSweepSubfield_ne_top [CharZero K] {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) :
    tangentSweepSubfield p q u v ≠ ⊤ := by
  intro htop
  have hγ_mem :
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0) ∈
        tangentSweepSubfield p q u v := by
    rw [htop]
    trivial
  have hγ_ne :
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (0 : Fin 2) ((IsFractionRing.to_map_eq_zero_iff).mp h0)
  have heven := even_gammaValuation_of_mem_sweepSubfield hwr hpar hu hγ_mem hγ_ne
  rw [gammaValuation_X_zero] at heven
  rcases heven with ⟨k, hk⟩
  omega

end DiscreteGammaValuation

end TruthMines.PlanarJacobianCremona
