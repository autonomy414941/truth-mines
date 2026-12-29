module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TruthMines.Results.JacobianConjecture.Defs
public import TruthMines.Results.JacobianConjecture.SupportAndPuiseux
public import TruthMines.Results.JacobianConjecture.DarbouxBands
public import TruthMines.Results.JacobianConjecture.QuinticFieldArithmetic
public import TruthMines.Results.JacobianConjecture.BelyiMacaulayCertificates
public import TruthMines.Results.JacobianConjecture.BelyiTopBand
public import TruthMines.Results.JacobianConjecture.CaseTwoExclusion


/-!
# Bivariate Diagonal Rescaling and Universal Top-Band / Right-Edge Normalization for Case 1

For any characteristic-zero field `K` and any two-corner Case 1 solution `(P, Q)` to
`[P, Q] = κ x^2` (`κ ≠ 0`) supported in `inCaseOnePolygonP` and `inCaseOnePolygonQ` with
`coeffXY P 8 14 ≠ 0` and `coeffXY P 8 16 ≠ 0`, we construct an explicit bivariate diagonal
coordinate-and-value rescaling

`Pn(x, y) = M_P · P(λ_x x, λ_y y)`, `Qn(x, y) = M_Q · Q(λ_x x, λ_y y)`

with `λ_x = γ β^{-2}`, `λ_y = β`, `M_P = β^2 (c_7 γ^8)^{-1}`, `M_Q = β^3 (g_{10} γ^{12})^{-1}`
(`β = 2 p_{8, 14} / p_{8, 15}`), preserving `inCaseOnePolygonP/Q` and simultaneously normalizing:
- the top Darboux band `(2i - j = 2, 2i - j = 3)` to `(certCs, certGs)` over `ℤ[w]`,
- the right vertical edge of `Pn` at `x = 8` to `y^{14} (y + 1)^2` (`(1, 2, 1)`), and
- the right vertical edge of `Qn` at `x = 12` to `y^{21} (y + 1)^3` (`(1, 3, 3, 1)`).
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConjecture

section DiagonalScaling

variable {R : Type*} [CommRing R]

/-- Bivariate diagonal coordinate rescaling `(x, y) ↦ (sx · x, sy · y)` on
`MvPolynomial (Fin 2) R`. -/
noncomputable def scaleXY (sx sy : R) : MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.C sx * MvPolynomial.X 0, MvPolynomial.C sy * MvPolynomial.X 1]

@[simp]
theorem scaleXY_C (sx sy r : R) :
    scaleXY sx sy (MvPolynomial.C r) = MvPolynomial.C r := by
  unfold scaleXY
  simp

@[simp]
theorem scaleXY_X_zero (sx sy : R) :
    scaleXY sx sy (MvPolynomial.X 0) = MvPolynomial.C sx * MvPolynomial.X 0 := by
  unfold scaleXY
  simp

@[simp]
theorem scaleXY_X_one (sx sy : R) :
    scaleXY sx sy (MvPolynomial.X 1) = MvPolynomial.C sy * MvPolynomial.X 1 := by
  unfold scaleXY
  simp

theorem scaleXY_monomial_xyExp (sx sy : R) (i j : ℕ) (r : R) :
    scaleXY sx sy (MvPolynomial.monomial (xyExp i j) r) =
      MvPolynomial.monomial (xyExp i j) (r * sx ^ i * sy ^ j) := by
  have hmon :
      MvPolynomial.monomial (xyExp i j) r =
        MvPolynomial.C r * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j := by
    rw [mul_assoc, X_zero_pow_mul_X_one_pow, MvPolynomial.C_mul_monomial, mul_one]
  have hmon_rhs :
      MvPolynomial.monomial (xyExp i j) (r * sx ^ i * sy ^ j) =
        MvPolynomial.C (r * sx ^ i * sy ^ j) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j := by
    conv_rhs => rw [mul_assoc]
    rw [X_zero_pow_mul_X_one_pow, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon, hmon_rhs, map_mul, map_mul, map_pow, map_pow, scaleXY_C, scaleXY_X_zero,
    scaleXY_X_one, mul_pow, mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_pow,
    MvPolynomial.C_mul, MvPolynomial.C_mul]
  ring

theorem coeffXY_scaleXY (sx sy : R) (P : MvPolynomial (Fin 2) R) (i j : ℕ) :
    coeffXY (scaleXY sx sy P) i j = sx ^ i * sy ^ j * coeffXY P i j := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
      have hd : d = xyExp (d 0) (d 1) := (xyExp_eta d).symm
      rw [hd, scaleXY_monomial_xyExp]
      unfold coeffXY
      rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · obtain ⟨hi, hj⟩ := xyExp_inj heq
        subst hi; subst hj
        ring
      · ring
  | add A B ihA ihB =>
      rw [map_add, coeffXY_add, coeffXY_add, ihA, ihB]
      ring

theorem coeffXY_C_mul (c : R) (P : MvPolynomial (Fin 2) R) (i j : ℕ) :
    coeffXY (MvPolynomial.C c * P) i j = c * coeffXY P i j := by
  unfold coeffXY
  exact MvPolynomial.coeff_C_mul (xyExp i j) c P

theorem supportedIn_C_mul_scaleXY {S : ℕ → ℕ → Prop} (M sx sy : R)
    {P : MvPolynomial (Fin 2) R} (hP : SupportedIn S P) :
    SupportedIn S (MvPolynomial.C M * scaleXY sx sy P) := by
  intro d hd
  have hne : coeffXY (MvPolynomial.C M * scaleXY sx sy P) (d 0) (d 1) ≠ 0 := by
    unfold coeffXY
    rw [xyExp_eta]
    exact MvPolynomial.mem_support_iff.mp hd
  rw [coeffXY_C_mul, coeffXY_scaleXY] at hne
  have hP_ne : coeffXY P (d 0) (d 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_zero] at hne
    exact hne rfl
  have hmem : d ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, ← xyExp_eta d]
    exact hP_ne
  exact hP d hmem

theorem pderiv_zero_scaleXY (sx sy : R) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.pderiv (0 : Fin 2) (scaleXY sx sy P) =
      MvPolynomial.C sx * scaleXY sx sy (MvPolynomial.pderiv (0 : Fin 2) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add A B ihA ihB =>
      simp only [map_add, ihA, ihB, mul_add]
  | mul_X A i ihA =>
      rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add,
        map_mul, map_mul, ihA]
      fin_cases i
      · dsimp
        simp only [scaleXY_X_zero, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_X_self, map_one]
        ring
      · dsimp
        have h01 : MvPolynomial.pderiv (0 : Fin 2)
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = 0 :=
          MvPolynomial.pderiv_X_of_ne (by decide)
        simp only [scaleXY_X_one, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, h01,
          map_zero]
        ring

theorem pderiv_one_scaleXY (sx sy : R) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.pderiv (1 : Fin 2) (scaleXY sx sy P) =
      MvPolynomial.C sy * scaleXY sx sy (MvPolynomial.pderiv (1 : Fin 2) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add A B ihA ihB =>
      simp only [map_add, ihA, ihB, mul_add]
  | mul_X A i ihA =>
      rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add,
        map_mul, map_mul, ihA]
      fin_cases i
      · dsimp
        have h10 : MvPolynomial.pderiv (1 : Fin 2)
            (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = 0 :=
          MvPolynomial.pderiv_X_of_ne (by decide)
        simp only [scaleXY_X_zero, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, h10,
          map_zero]
        ring
      · dsimp
        simp only [scaleXY_X_one, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_X_self, map_one]
        ring

theorem jacobianBracket_C_mul_scaleXY (MP MQ sx sy : R)
    (P Q : MvPolynomial (Fin 2) R) :
    jacobianBracket (MvPolynomial.C MP * scaleXY sx sy P)
      (MvPolynomial.C MQ * scaleXY sx sy Q) =
      MvPolynomial.C (MP * MQ * sx * sy) * scaleXY sx sy (jacobianBracket P Q) := by
  unfold jacobianBracket
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
    pderiv_zero_scaleXY, pderiv_one_scaleXY, map_sub, map_mul]
  ring

end DiagonalScaling

section UniversalCaseOneNormalization

private theorem cancel_rightEdge_monomials_norm {K : Type*} [Field K] [CharZero K]
    {u v : Polynomial K}
    (h :
      8 * (Polynomial.X ^ 14 * u) * Polynomial.derivative (Polynomial.X ^ 21 * v) =
        12 * (Polynomial.X ^ 21 * v) * Polynomial.derivative (Polynomial.X ^ 14 * u)) :
    2 * u * Polynomial.derivative v = 3 * Polynomial.derivative u * v := by
  have hd14 :
      Polynomial.derivative ((Polynomial.X : Polynomial K) ^ 14 * u) =
        14 * Polynomial.X ^ 13 * u + Polynomial.X ^ 14 * Polynomial.derivative u := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
  have hd21 :
      Polynomial.derivative ((Polynomial.X : Polynomial K) ^ 21 * v) =
        21 * Polynomial.X ^ 20 * v + Polynomial.X ^ 21 * Polynomial.derivative v := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
  rw [hd21, hd14] at h
  have hp14 : (Polynomial.X : Polynomial K) ^ 14 = Polynomial.X * Polynomial.X ^ 13 := by
    rw [← pow_succ']
  have hp21 : (Polynomial.X : Polynomial K) ^ 21 = Polynomial.X * Polynomial.X ^ 20 := by
    rw [← pow_succ']
  have hp35 :
      (Polynomial.X : Polynomial K) ^ 35 =
        Polynomial.X * Polynomial.X * Polynomial.X ^ 13 * Polynomial.X ^ 20 := by
    have h35 : (35 : ℕ) = 1 + 1 + 13 + 20 := rfl
    rw [h35, pow_add, pow_add, pow_add, pow_one]
  have hX35 :
      Polynomial.X ^ 35 *
        (Polynomial.C (4 : K) *
          (2 * u * Polynomial.derivative v - 3 * Polynomial.derivative u * v)) = 0 := by
    rw [Polynomial.C_ofNat, hp35]
    rw [hp14, hp21] at h
    generalize (Polynomial.X : Polynomial K) ^ 13 = x13 at h ⊢
    generalize (Polynomial.X : Polynomial K) ^ 20 = x20 at h ⊢
    linear_combination h
  have hshift : ∀ (n m : ℕ) (P : Polynomial K), (Polynomial.X ^ n * P).coeff (m + n) = P.coeff m := by
    intro n
    induction n with
    | zero => intro m P; simp
    | succ n ih =>
        intro m P
        rw [pow_succ', mul_assoc, show m + (n + 1) = (m + n) + 1 by omega,
          Polynomial.coeff_X_mul, ih m P]
  refine Polynomial.ext fun m => ?_
  have hm := congrArg (fun p => p.coeff (m + 35)) hX35
  rw [hshift 35 m, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_zero] at hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (by norm_num : (4 : K) ≠ 0))

/-- **Universal diagonal normalization of two-corner Case 1 solutions**:
given any two-corner Case 1 solution `(P, Q)` over a characteristic-zero field `K` (`[P, Q] = κ x^2`,
`κ ≠ 0`, `coeffXY P 8 14 ≠ 0`, `coeffXY P 8 16 ≠ 0`), bivariate diagonal rescaling produces a root
`w ∈ K` of `w^5 - w^4 + 3 w^3 + 3 w^2 + 26 = 0`, a nonzero scalar `κn ∈ K`, and a normalized Case 1
solution `(Pn, Qn)` whose top band equals `(certCs, certGs)` and whose right vertical edges equal
`y^{14} (y + 1)^2` and `y^{21} (y + 1)^3`. -/
theorem exists_normalized_caseOne_pair {K : Type*} [Field K] [CharZero K]
    {P Q : MvPolynomial (Fin 2) K} {κ : K}
    (hκ : κ ≠ 0)
    (hP : SupportedIn inCaseOnePolygonP P)
    (hQ : SupportedIn inCaseOnePolygonQ Q)
    (h814 : coeffXY P 8 14 ≠ 0)
    (h816 : coeffXY P 8 16 ≠ 0)
    (hBr : jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0 ^ 2) :
    ∃ (w κn : K) (Pn Qn : MvPolynomial (Fin 2) K),
      w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0 ∧
      κn ≠ 0 ∧
      SupportedIn inCaseOnePolygonP Pn ∧
      SupportedIn inCaseOnePolygonQ Qn ∧
      jacobianBracket Pn Qn = MvPolynomial.C κn * MvPolynomial.X 0 ^ 2 ∧
      (∀ k < 8, coeffXY Pn (k + 1) (2 * k) = Qw.eval w (QwPoly.coeff k certCs)) ∧
      (∀ k < 11, coeffXY Qn (k + 2) (2 * k + 1) = Qw.eval w (QwPoly.coeff k certGs)) ∧
      coeffXY Pn 8 14 = 1 ∧
      coeffXY Pn 8 15 = 2 ∧
      coeffXY Pn 8 16 = 1 ∧
      coeffXY Qn 12 21 = 1 ∧
      coeffXY Qn 12 22 = 3 ∧
      coeffXY Qn 12 23 = 3 ∧
      coeffXY Qn 12 24 = 1 := by
  obtain ⟨_, h815, hDisc, h12_21, _, _, _⟩ :=
    caseOne_negativeBand_and_boundary_forcing hκ hP hQ h814 h816 hBr
  let C := bandP2 P
  let G := bandQ3 Q
  have hODE4 := (caseOne_darboux_bands hP hQ hBr).1
  have hC_deg : C.natDegree ≤ 7 := natDegree_bandP2_le P
  have hG_deg : G.natDegree ≤ 10 := natDegree_bandQ3_le Q
  have hc7_eq : C.coeff 7 = coeffXY P 8 14 := by
    dsimp [C, bandP2]; rw [coeff_sum_range_C_mul_X_pow]; simp
  have hg10_eq : G.coeff 10 = coeffXY Q 12 21 := by
    dsimp [G, bandQ3]; rw [coeff_sum_range_C_mul_X_pow]; simp
  have hc7 : C.coeff 7 ≠ 0 := hc7_eq ▸ h814
  obtain ⟨hg10, w, γ, hw, hγ_ne, hCs_eq, hGs_eq⟩ :=
    belyi_top_band_classification hκ hC_deg hc7 hG_deg hODE4
  let c7 : K := coeffXY P 8 14
  let b7 : K := coeffXY P 8 15
  let a8 : K := coeffXY P 8 16
  let g10 : K := coeffXY Q 12 21
  let β : K := 2 * c7 * b7⁻¹
  have hc7_ne : c7 ≠ 0 := h814
  have hb7_ne : b7 ≠ 0 := h815
  have hg10_ne : g10 ≠ 0 := h12_21
  have hβ_ne : β ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hc7_ne) (inv_ne_zero hb7_ne)
  let sx : K := γ * (β ^ 2)⁻¹
  let sy : K := β
  let MP : K := β ^ 2 * (c7 * γ ^ 8)⁻¹
  let MQ : K := β ^ 3 * (g10 * γ ^ 12)⁻¹
  have hsx_ne : sx ≠ 0 := mul_ne_zero hγ_ne (inv_ne_zero (pow_ne_zero 2 hβ_ne))
  have hMP_ne : MP ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hβ_ne) (inv_ne_zero (mul_ne_zero hc7_ne (pow_ne_zero 8 hγ_ne)))
  have hMQ_ne : MQ ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hβ_ne) (inv_ne_zero (mul_ne_zero hg10_ne (pow_ne_zero 12 hγ_ne)))
  let Pn : MvPolynomial (Fin 2) K := MvPolynomial.C MP * scaleXY sx sy P
  let Qn : MvPolynomial (Fin 2) K := MvPolynomial.C MQ * scaleXY sx sy Q
  let κn : K := MP * MQ * sx ^ 3 * sy * κ
  have hκn_ne : κn ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hMP_ne hMQ_ne) (pow_ne_zero 3 hsx_ne)) hβ_ne) hκ
  have hPn_supp : SupportedIn inCaseOnePolygonP Pn := supportedIn_C_mul_scaleXY MP sx sy hP
  have hQn_supp : SupportedIn inCaseOnePolygonQ Qn := supportedIn_C_mul_scaleXY MQ sx sy hQ
  have hBr_n : jacobianBracket Pn Qn = MvPolynomial.C κn * MvPolynomial.X 0 ^ 2 := by
    dsimp [Pn, Qn, κn]
    rw [jacobianBracket_C_mul_scaleXY, hBr]
    simp only [map_mul, map_pow, scaleXY_C, scaleXY_X_zero]
    ring
  have hPn_band2 : ∀ k < 8, coeffXY Pn (k + 1) (2 * k) = Qw.eval w (QwPoly.coeff k certCs) := by
    intro k hk
    dsimp [Pn]
    rw [coeffXY_C_mul, coeffXY_scaleXY]
    have hCk : C.coeff k = coeffXY P (k + 1) (2 * k) := by
      dsimp [C, bandP2]; rw [coeff_sum_range_C_mul_X_pow]; simp [hk]
    have hCs_k := congrArg (fun p => p.coeff k) hCs_eq
    rw [Polynomial.coeff_C_mul, coeff_scaleZ, QwPoly.coeff_toPoly, hc7_eq, hCk] at hCs_k
    rw [← hCs_k]
    dsimp [MP, sx, sy, c7]
    have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ_ne
    have hγ8 : γ ^ 8 ≠ 0 := pow_ne_zero 8 hγ_ne
    have hγ7 : γ ^ 7 ≠ 0 := pow_ne_zero 7 hγ_ne
    have hpow_β : (γ * (β ^ 2)⁻¹) ^ (k + 1) * β ^ (2 * k) = γ ^ (k + 1) * (β ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow]
      field_simp [hβ_ne]
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    rw [hpow_β]
    field_simp [hc7_ne, hγ_ne, hβ2, hγ8, hγ7]
    ring
  have hQn_band3 : ∀ k < 11, coeffXY Qn (k + 2) (2 * k + 1) = Qw.eval w (QwPoly.coeff k certGs) := by
    intro k hk
    dsimp [Qn]
    rw [coeffXY_C_mul, coeffXY_scaleXY]
    have hGk : G.coeff k = coeffXY Q (k + 2) (2 * k + 1) := by
      dsimp [G, bandQ3]; rw [coeff_sum_range_C_mul_X_pow]; simp [hk]
    have hGs_k := congrArg (fun p => p.coeff k) hGs_eq
    rw [Polynomial.coeff_C_mul, coeff_scaleZ, QwPoly.coeff_toPoly, hg10_eq, hGk] at hGs_k
    rw [← hGs_k]
    dsimp [MQ, sx, sy, g10]
    have hpow_β :
        (γ * (β ^ 2)⁻¹) ^ (k + 2) * β ^ (2 * k + 1) = γ ^ (k + 2) * (β ^ 3)⁻¹ := by
      rw [mul_pow, inv_pow]
      field_simp [hβ_ne]
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    rw [hpow_β]
    field_simp [hg10_ne, hγ_ne, hβ_ne]
    ring
  have hPn_814 : coeffXY Pn 8 14 = 1 := by
    have h := hPn_band2 7 (by omega)
    simpa [certCs_monic] using h
  have hPn_815 : coeffXY Pn 8 15 = 2 := by
    dsimp [Pn, MP, sx, sy, β, c7, b7]
    rw [coeffXY_C_mul, coeffXY_scaleXY]
    field_simp [hc7_ne, hb7_ne, hγ_ne]
  have hPn_816 : coeffXY Pn 8 16 = 1 := by
    dsimp [Pn, MP, sx, sy, β, c7, b7]
    rw [coeffXY_C_mul, coeffXY_scaleXY]
    have hDisc' : b7 ^ 2 = 4 * coeffXY P 8 16 * c7 := hDisc
    field_simp [hc7_ne, hb7_ne, hγ_ne]
    linear_combination -hDisc'
  have hQn_1221 : coeffXY Qn 12 21 = 1 := by
    have h := hQn_band3 10 (by omega)
    simpa [certGs_monic] using h
  have hv_ne : rightEdgeV Qn ≠ 0 := by
    intro hv0
    have h0 := congrArg (fun p => p.coeff 0) hv0
    unfold rightEdgeV at h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow] at h0
    norm_num [hQn_1221] at h0
  have hEdgeComm :
      2 * rightEdgeU Pn * Polynomial.derivative (rightEdgeV Qn) =
        3 * Polynomial.derivative (rightEdgeU Pn) * rightEdgeV Qn :=
    cancel_rightEdge_monomials_norm (caseOne_rightEdge_commutation hPn_supp hQn_supp hBr_n)
  obtain ⟨_, _, α, _, hu_fac, hv_fac⟩ :=
    rightEdge_square_cube_factorization
      (hPn_814 ▸ one_ne_zero) (hPn_816 ▸ one_ne_zero) hv_ne hEdgeComm
  have hα_eq : α = 1 := by
    have h1 := congrArg (fun p => p.coeff 1) hu_fac
    rw [hPn_814, hPn_815, hPn_816] at h1
    have hsq_exp :
        Polynomial.C (1 : K) * (Polynomial.X + Polynomial.C α) ^ 2 =
          Polynomial.C (α ^ 2) + Polynomial.C (2 * α) * Polynomial.X + Polynomial.X ^ 2 := by
      rw [map_one, one_mul, add_sq, ← Polynomial.C_pow]
      have h2a : 2 * Polynomial.X * Polynomial.C α = Polynomial.C (2 * α) * Polynomial.X := by
        rw [Polynomial.C_mul, Polynomial.C_ofNat]; ring
      rw [h2a]
      ring
    rw [hsq_exp] at h1
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow] at h1
    norm_num at h1
    exact h1
  subst hα_eq
  have hcube_exp :
      Polynomial.C (coeffXY Qn 12 24) * (Polynomial.X + Polynomial.C (1 : K)) ^ 3 =
        Polynomial.C (coeffXY Qn 12 24) +
        Polynomial.C (3 * coeffXY Qn 12 24) * Polynomial.X +
        Polynomial.C (3 * coeffXY Qn 12 24) * Polynomial.X ^ 2 +
        Polynomial.C (coeffXY Qn 12 24) * Polynomial.X ^ 3 := by
    simp only [map_one, Polynomial.C_mul, Polynomial.C_ofNat]
    ring
  rw [hcube_exp] at hv_fac
  have hQn_1224 : coeffXY Qn 12 24 = 1 := by
    have h0 := congrArg (fun p => p.coeff 0) hv_fac
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow] at h0
    norm_num [hQn_1221] at h0
    exact h0.symm
  have hQn_1222 : coeffXY Qn 12 22 = 3 := by
    have h1 := congrArg (fun p => p.coeff 1) hv_fac
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow] at h1
    norm_num [hQn_1224] at h1
    exact h1
  have hQn_1223 : coeffXY Qn 12 23 = 3 := by
    have h2 := congrArg (fun p => p.coeff 2) hv_fac
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow] at h2
    norm_num [hQn_1224] at h2
    exact h2
  exact ⟨w, κn, Pn, Qn, hw, hκn_ne, hPn_supp, hQn_supp, hBr_n, hPn_band2, hQn_band3,
    hPn_814, hPn_815, hPn_816, hQn_1221, hQn_1222, hQn_1223, hQn_1224⟩

end UniversalCaseOneNormalization

end TruthMines.JacobianConjecture
