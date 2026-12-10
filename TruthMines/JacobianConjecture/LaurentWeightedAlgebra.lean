import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TruthMines.JacobianConjecture.Defs

/-!
# Polynomial-Laurent Algebra `K[x^{±1}, y]`, Weighted Leading Forms, and Face Endpoints

Formalization of the bivariate polynomial-Laurent algebra `L^{(1)} = K[x^{±1}, y]`
(`LaurentPolyY K := AddMonoidAlgebra K (ℤ × ℕ)`) underlying Guccione–Guccione–Valqui
(`arXiv:1401.1784`, `[GGV1]`, §1–§2) and Guccione–Guccione–Horruitiner–Valqui
(`arXiv:2204.14178`, `GGHV`, §2–§4):

1. Partial derivations `pderivX`, `pderivY`, the Laurent Jacobian bracket `laurentBracket`,
   and the universal endomorphism Jacobian chain rule
   `[φ(P), φ(Q)] = φ([P, Q]) · [φ(x), φ(y)]` for every `K`-algebra endomorphism
   `φ : LaurentPolyY K →+* LaurentPolyY K`.
2. Canonical injective `K`-algebra embedding `ofPoly : MvPolynomial (Fin 2) K →+* LaurentPolyY K`
   and polynomial extraction `toPoly : LaurentPolyY K → MvPolynomial (Fin 2) K` on non-negative
   `x`-exponent support, commuting with the Jacobian bracket.
3. Weighted `(ρ, σ)`-valuation `vWeight`, leading form `leadForm`, homogeneity `IsWeightedHomog`,
   Euler derivation identity, dehomogenization `dehomX : LaurentPolyY K →+* Polynomial K`
   (`x ↦ 1, y ↦ X`), and the dehomogenized Wronskian identity.
4. Cross-product face endpoints `IsFaceEndpoints` (`st_{ρ,σ}`, `en_{ρ,σ}` via `ρ b - σ a`),
   uniqueness for all `(ρ, σ) ≠ (0, 0)`, agreement with `y`-extremal endpoints for `ρ > 0`,
   multiplicativity of `vWeight` and `leadForm`, commutator leading-form law, `[GGV1]`
   Proposition 2.4 (`extremosalineados`), `[GGV1]` Proposition 2.5 (`extremosnoalineados`),
   and `[GGV1]` Remark 2.5 (`F no es monomio`).
-/

set_option autoImplicit false

namespace TruthMines.JacobianConjecture

open MvPolynomial

/-- The bivariate polynomial-Laurent ring `L^{(1)} = K[x^{±1}, y]`, modeled as the additive
monoid algebra of `ℤ × ℕ` over `K`. By substituting `t = x^{1/l}`, any `L^{(l)} = K[x^{±1/l}, y]`
is isomorphic as a `K`-algebra to `LaurentPolyY K` with rescaled `x`-weight and bracket. -/
abbrev LaurentPolyY (K : Type*) [CommRing K] := AddMonoidAlgebra K (ℤ × ℕ)

namespace LaurentPolyY

section BasicAndDerivations

variable {K : Type*} [CommRing K]

/-- Monomial `c · x^i · y^j` in `LaurentPolyY K` (`i ∈ ℤ`, `j ∈ ℕ`). -/
noncomputable def monom (i : ℤ) (j : ℕ) (c : K) : LaurentPolyY K :=
  AddMonoidAlgebra.single (i, j) c

/-- Coordinate `x = x^1 y^0` in `LaurentPolyY K`. -/
noncomputable def X : LaurentPolyY K := monom 1 0 1

/-- Inverse coordinate `x⁻¹ = x^{-1} y^0` in `LaurentPolyY K`. -/
noncomputable def XInv : LaurentPolyY K := monom (-1) 0 1

/-- Coordinate `y = x^0 y^1` in `LaurentPolyY K`. -/
noncomputable def Y : LaurentPolyY K := monom 0 1 1

/-- Scalar constant `c · x^0 y^0` in `LaurentPolyY K`. -/
noncomputable def C (c : K) : LaurentPolyY K := algebraMap K (LaurentPolyY K) c

theorem C_eq_monom (c : K) : C c = monom 0 0 c := rfl

theorem one_eq_monom : (1 : LaurentPolyY K) = monom 0 0 1 := rfl

@[simp]
theorem C_zero : C (0 : K) = 0 := map_zero _

@[simp]
theorem C_one : C (1 : K) = 1 := map_one _

theorem C_add (a b : K) : C (a + b) = C a + C b := map_add _ a b

theorem C_mul (a b : K) : C (a * b) = C a * C b := map_mul _ a b

@[simp]
theorem monom_zero (i : ℤ) (j : ℕ) : monom i j (0 : K) = 0 :=
  AddMonoidAlgebra.single_zero (i, j)

theorem monom_add (i : ℤ) (j : ℕ) (c₁ c₂ : K) :
    monom i j (c₁ + c₂) = monom i j c₁ + monom i j c₂ :=
  AddMonoidAlgebra.single_add (i, j) c₁ c₂

theorem smul_monom (r : K) (i : ℤ) (j : ℕ) (c : K) :
    r • monom i j c = monom i j (r * c) := by
  unfold monom
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul]

theorem C_mul_eq_smul (r : K) (P : LaurentPolyY K) :
    C r * P = r • P :=
  (Algebra.smul_def r P).symm

theorem monom_mul_monom (i₁ : ℤ) (j₁ : ℕ) (c₁ : K) (i₂ : ℤ) (j₂ : ℕ) (c₂ : K) :
    monom i₁ j₁ c₁ * monom i₂ j₂ c₂ = monom (i₁ + i₂) (j₁ + j₂) (c₁ * c₂) := by
  unfold monom
  rw [AddMonoidAlgebra.single_mul_single]
  rfl

@[simp]
theorem X_mul_XInv : (X : LaurentPolyY K) * XInv = 1 := by
  unfold X XInv
  rw [monom_mul_monom, one_eq_monom]
  simp

@[simp]
theorem XInv_mul_X : (XInv : LaurentPolyY K) * X = 1 := by
  rw [mul_comm, X_mul_XInv]

theorem X_pow_eq_monom (n : ℕ) : (X : LaurentPolyY K) ^ n = monom (n : ℤ) 0 1 := by
  induction n with
  | zero => rw [pow_zero, one_eq_monom]; simp
  | succ n ih =>
    rw [pow_succ, ih, X, monom_mul_monom]
    simp [Nat.cast_add]

theorem XInv_pow_eq_monom (n : ℕ) : (XInv : LaurentPolyY K) ^ n = monom (-(n : ℤ)) 0 1 := by
  induction n with
  | zero => rw [pow_zero, one_eq_monom]; simp
  | succ n ih =>
    rw [pow_succ, ih, XInv, monom_mul_monom]
    have h : -(n : ℤ) + -1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    simp [h]

theorem Y_pow_eq_monom (n : ℕ) : (Y : LaurentPolyY K) ^ n = monom 0 n 1 := by
  induction n with
  | zero => rw [pow_zero, one_eq_monom]
  | succ n ih =>
    rw [pow_succ, ih, Y, monom_mul_monom]
    simp

theorem monom_eq_coords (i : ℤ) (j : ℕ) (c : K) :
    monom i j c =
      C c * (if 0 ≤ i then X ^ i.toNat else XInv ^ (-i).toNat) * Y ^ j := by
  split_ifs with hi
  · rw [C_eq_monom, X_pow_eq_monom, Y_pow_eq_monom, monom_mul_monom, monom_mul_monom]
    have h1 : (0 : ℤ) + (i.toNat : ℤ) + 0 = i := by omega
    rw [h1]
    simp
  · rw [C_eq_monom, XInv_pow_eq_monom, Y_pow_eq_monom, monom_mul_monom, monom_mul_monom]
    have h1 : (0 : ℤ) + -((-i).toNat : ℤ) + 0 = i := by omega
    rw [h1]
    simp

@[simp]
theorem coeff_monom_same (i : ℤ) (j : ℕ) (c : K) :
    (monom i j c).coeff (i, j) = c := by
  unfold monom
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

theorem coeff_monom (i : ℤ) (j : ℕ) (c : K) (p : ℤ × ℕ) :
    (monom i j c).coeff p = if (i, j) = p then c else 0 := by
  unfold monom
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

@[simp]
theorem coeff_zero (p : ℤ × ℕ) : (0 : LaurentPolyY K).coeff p = 0 := rfl

@[simp]
theorem coeff_add (P Q : LaurentPolyY K) (p : ℤ × ℕ) :
    (P + Q).coeff p = P.coeff p + Q.coeff p := rfl

@[simp]
theorem coeff_sub (P Q : LaurentPolyY K) (p : ℤ × ℕ) :
    (P - Q).coeff p = P.coeff p - Q.coeff p := rfl

@[simp]
theorem coeff_neg (P : LaurentPolyY K) (p : ℤ × ℕ) :
    (-P).coeff p = -P.coeff p := rfl

@[simp]
theorem coeff_smul (r : K) (P : LaurentPolyY K) (p : ℤ × ℕ) :
    (r • P).coeff p = r * P.coeff p := rfl

theorem coeff_C_mul (r : K) (P : LaurentPolyY K) (p : ℤ × ℕ) :
    (C r * P).coeff p = r * P.coeff p := by
  rw [C_mul_eq_smul, coeff_smul]

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolyY K) (p : ℤ × ℕ) :
    (∑ x ∈ s, f x).coeff p = ∑ x ∈ s, (f x).coeff p := by
  change (AddMonoidAlgebra.coeffAddEquiv _) p = _
  rw [map_sum]
  simp

theorem ext_coeff {P Q : LaurentPolyY K} (h : ∀ i j, P.coeff (i, j) = Q.coeff (i, j)) :
    P = Q := by
  apply AddMonoidAlgebra.ext
  ext ⟨i, j⟩
  exact h i j

/-- Canonical expansion of `P : LaurentPolyY K` over its finite support. -/
theorem eq_sum_support (P : LaurentPolyY K) :
    P = ∑ p ∈ P.coeff.support, monom p.1 p.2 (P.coeff p) := by
  apply ext_coeff
  intro i j
  rw [coeff_sum]
  by_cases hmem : (i, j) ∈ P.coeff.support
  · rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro b _ hb
      have hbne : (b.1, b.2) ≠ (i, j) := by simpa [Prod.eta] using hb
      simp [coeff_monom, hbne]
    · intro hn; exact absurd hmem hn
  · rw [Finset.sum_eq_zero]
    · exact Finsupp.notMem_support_iff.mp hmem
    · intro b hb
      have hbne : (b.1, b.2) ≠ (i, j) := by
        intro heq; apply hmem; rw [← heq]; simpa [Prod.eta] using hb
      simp [coeff_monom, hbne]

/-- Linear induction principle on `LaurentPolyY K` over monomials `monom i j c`. -/
theorem induction_linear {motive : LaurentPolyY K → Prop}
    (h0 : motive 0)
    (hadd : ∀ P Q, motive P → motive Q → motive (P + Q))
    (hmonom : ∀ (i : ℤ) (j : ℕ) (c : K), motive (monom i j c))
    (P : LaurentPolyY K) : motive P := by
  rw [eq_sum_support P]
  exact Finset.sum_induction _ motive hadd h0 (fun p _ => hmonom p.1 p.2 (P.coeff p))

/-- Partial derivative `∂/∂x` on `LaurentPolyY K` as a `K`-linear map. -/
noncomputable def pderivX : LaurentPolyY K →ₗ[K] LaurentPolyY K :=
  (Finsupp.lsum K fun p : ℤ × ℕ =>
    (LinearMap.id : K →ₗ[K] K).smulRight (monom (p.1 - 1) p.2 (p.1 : K))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- Partial derivative `∂/∂y` on `LaurentPolyY K` as a `K`-linear map. -/
noncomputable def pderivY : LaurentPolyY K →ₗ[K] LaurentPolyY K :=
  (Finsupp.lsum K fun p : ℤ × ℕ =>
    (LinearMap.id : K →ₗ[K] K).smulRight
      (if p.2 = 0 then 0 else monom p.1 (p.2 - 1) (p.2 : K))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp]
theorem pderivX_monom (i : ℤ) (j : ℕ) (c : K) :
    pderivX (monom i j c) = monom (i - 1) j ((i : K) * c) := by
  change (monom i j c).coeff.sum (fun p r => r • monom (p.1 - 1) p.2 (p.1 : K)) = _
  unfold monom
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_comm]

@[simp]
theorem pderivY_monom (i : ℤ) (j : ℕ) (c : K) :
    pderivY (monom i j c) = if j = 0 then 0 else monom i (j - 1) ((j : K) * c) := by
  change (monom i j c).coeff.sum
    (fun p r => r • (if p.2 = 0 then 0 else monom p.1 (p.2 - 1) (p.2 : K))) = _
  have hsingle : (monom i j c).coeff = Finsupp.single (i, j) c :=
    AddMonoidAlgebra.coeff_single _ _
  rw [hsingle, Finsupp.sum_single_index (by simp)]
  split_ifs with hj
  · simp
  · rw [smul_monom, mul_comm]

@[simp]
theorem pderivX_C (c : K) : pderivX (C c) = 0 := by
  rw [C_eq_monom, pderivX_monom]
  simp

@[simp]
theorem pderivY_C (c : K) : pderivY (C c) = 0 := by
  rw [C_eq_monom, pderivY_monom]
  simp

@[simp]
theorem pderivX_one : pderivX (1 : LaurentPolyY K) = 0 := pderivX_C 1

@[simp]
theorem pderivY_one : pderivY (1 : LaurentPolyY K) = 0 := pderivY_C 1

@[simp]
theorem pderivX_X : pderivX (X : LaurentPolyY K) = 1 := by
  unfold X
  rw [pderivX_monom, one_eq_monom]
  simp

@[simp]
theorem pderivY_X : pderivY (X : LaurentPolyY K) = 0 := by
  unfold X
  rw [pderivY_monom]
  simp

@[simp]
theorem pderivX_XInv : pderivX (XInv : LaurentPolyY K) = -monom (-2) 0 1 := by
  unfold XInv
  rw [pderivX_monom]
  have h1 : (-1 : ℤ) - 1 = -2 := by norm_num
  rw [h1]
  apply ext_coeff
  intro i j
  simp [coeff_monom]
  split_ifs <;> ring

@[simp]
theorem pderivY_XInv : pderivY (XInv : LaurentPolyY K) = 0 := by
  unfold XInv
  rw [pderivY_monom]
  simp

@[simp]
theorem pderivX_Y : pderivX (Y : LaurentPolyY K) = 0 := by
  unfold Y
  rw [pderivX_monom]
  simp

@[simp]
theorem pderivY_Y : pderivY (Y : LaurentPolyY K) = 1 := by
  unfold Y
  rw [pderivY_monom, one_eq_monom]
  simp

theorem pderivX_mul (P Q : LaurentPolyY K) :
    pderivX (P * Q) = P * pderivX Q + pderivX P * Q := by
  induction P using induction_linear with
  | h0 => simp
  | hadd P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, ih₁, ih₂]
    ring
  | hmonom i₁ j₁ c₁ =>
    induction Q using induction_linear with
    | h0 => simp
    | hadd Q₁ Q₂ ih₁ ih₂ =>
      rw [mul_add, map_add, map_add, ih₁, ih₂]
      ring
    | hmonom i₂ j₂ c₂ =>
      rw [monom_mul_monom, pderivX_monom, pderivX_monom, pderivX_monom,
        monom_mul_monom, monom_mul_monom]
      have hi1 : i₁ + (i₂ - 1) = i₁ + i₂ - 1 := by omega
      have hi2 : i₁ - 1 + i₂ = i₁ + i₂ - 1 := by omega
      rw [hi1, hi2, ← monom_add]
      congr 1
      push_cast
      ring

theorem pderivY_mul (P Q : LaurentPolyY K) :
    pderivY (P * Q) = P * pderivY Q + pderivY P * Q := by
  induction P using induction_linear with
  | h0 => simp
  | hadd P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, ih₁, ih₂]
    ring
  | hmonom i₁ j₁ c₁ =>
    induction Q using induction_linear with
    | h0 => simp
    | hadd Q₁ Q₂ ih₁ ih₂ =>
      rw [mul_add, map_add, map_add, ih₁, ih₂]
      ring
    | hmonom i₂ j₂ c₂ =>
      rw [monom_mul_monom, pderivY_monom, pderivY_monom, pderivY_monom]
      by_cases hj1 : j₁ = 0 <;> by_cases hj2 : j₂ = 0
      · simp [hj1, hj2]
      · simp only [hj1, hj2, zero_add, ↓reduceIte, zero_mul, add_zero]
        rw [monom_mul_monom, zero_add]
        congr 1; ring
      · simp only [hj1, hj2, add_zero, ↓reduceIte, mul_zero, zero_add]
        rw [monom_mul_monom, add_zero]
        congr 1; ring
      · have hj12 : j₁ + j₂ ≠ 0 := by omega
        simp only [hj1, hj2, hj12, ↓reduceIte]
        rw [monom_mul_monom, monom_mul_monom]
        have he1 : j₁ + (j₂ - 1) = j₁ + j₂ - 1 := by omega
        have he2 : j₁ - 1 + j₂ = j₁ + j₂ - 1 := by omega
        rw [he1, he2, ← monom_add]
        congr 1
        push_cast
        ring

/-- The Laurent Jacobian bracket `[P, Q] = P_x Q_y - P_y Q_x` on `LaurentPolyY K`. -/
noncomputable def laurentBracket (P Q : LaurentPolyY K) : LaurentPolyY K :=
  pderivX P * pderivY Q - pderivY P * pderivX Q

@[simp]
theorem laurentBracket_self (P : LaurentPolyY K) : laurentBracket P P = 0 := by
  unfold laurentBracket; ring

theorem laurentBracket_skew (P Q : LaurentPolyY K) :
    laurentBracket P Q = -laurentBracket Q P := by
  unfold laurentBracket; ring

theorem laurentBracket_add_left (P₁ P₂ Q : LaurentPolyY K) :
    laurentBracket (P₁ + P₂) Q = laurentBracket P₁ Q + laurentBracket P₂ Q := by
  unfold laurentBracket; simp only [map_add]; ring

theorem laurentBracket_add_right (P Q₁ Q₂ : LaurentPolyY K) :
    laurentBracket P (Q₁ + Q₂) = laurentBracket P Q₁ + laurentBracket P Q₂ := by
  unfold laurentBracket; simp only [map_add]; ring

theorem laurentBracket_sub_left (P₁ P₂ Q : LaurentPolyY K) :
    laurentBracket (P₁ - P₂) Q = laurentBracket P₁ Q - laurentBracket P₂ Q := by
  unfold laurentBracket; simp only [map_sub]; ring

theorem laurentBracket_sub_right (P Q₁ Q₂ : LaurentPolyY K) :
    laurentBracket P (Q₁ - Q₂) = laurentBracket P Q₁ - laurentBracket P Q₂ := by
  unfold laurentBracket; simp only [map_sub]; ring

theorem laurentBracket_sum_left {ι : Type*} (s : Finset ι) (f : ι → LaurentPolyY K)
    (Q : LaurentPolyY K) :
    laurentBracket (∑ x ∈ s, f x) Q = ∑ x ∈ s, laurentBracket (f x) Q := by
  unfold laurentBracket
  rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]

theorem laurentBracket_sum_right {ι : Type*} (P : LaurentPolyY K) (s : Finset ι)
    (f : ι → LaurentPolyY K) :
    laurentBracket P (∑ x ∈ s, f x) = ∑ x ∈ s, laurentBracket P (f x) := by
  unfold laurentBracket
  rw [map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]

@[simp]
theorem laurentBracket_zero_left (Q : LaurentPolyY K) : laurentBracket 0 Q = 0 := by
  unfold laurentBracket; simp

@[simp]
theorem laurentBracket_zero_right (P : LaurentPolyY K) : laurentBracket P 0 = 0 := by
  unfold laurentBracket; simp

@[simp]
theorem laurentBracket_C_left (c : K) (Q : LaurentPolyY K) : laurentBracket (C c) Q = 0 := by
  unfold laurentBracket; simp

@[simp]
theorem laurentBracket_C_right (P : LaurentPolyY K) (c : K) : laurentBracket P (C c) = 0 := by
  unfold laurentBracket; simp

@[simp]
theorem laurentBracket_one_left (Q : LaurentPolyY K) : laurentBracket 1 Q = 0 :=
  laurentBracket_C_left 1 Q

@[simp]
theorem laurentBracket_one_right (P : LaurentPolyY K) : laurentBracket P 1 = 0 :=
  laurentBracket_C_right P 1

@[simp]
theorem laurentBracket_X_Y : laurentBracket (X : LaurentPolyY K) Y = 1 := by
  unfold laurentBracket; simp

theorem laurentBracket_C_mul_left (c : K) (P Q : LaurentPolyY K) :
    laurentBracket (C c * P) Q = C c * laurentBracket P Q := by
  rw [C_mul_eq_smul, C_mul_eq_smul]
  unfold laurentBracket
  simp only [map_smul, smul_mul_assoc, smul_sub]

theorem laurentBracket_C_mul_right (P : LaurentPolyY K) (c : K) (Q : LaurentPolyY K) :
    laurentBracket P (C c * Q) = C c * laurentBracket P Q := by
  rw [C_mul_eq_smul, C_mul_eq_smul]
  unfold laurentBracket
  simp only [map_smul, mul_smul_comm, smul_sub]

theorem laurentBracket_mul_left (A B D : LaurentPolyY K) :
    laurentBracket (A * B) D = A * laurentBracket B D + B * laurentBracket A D := by
  unfold laurentBracket
  rw [pderivX_mul, pderivY_mul]
  ring

theorem laurentBracket_mul_right (A B D : LaurentPolyY K) :
    laurentBracket A (B * D) = B * laurentBracket A D + D * laurentBracket A B := by
  unfold laurentBracket
  rw [pderivX_mul, pderivY_mul]
  ring

theorem laurentBracket_pow_right (P Q : LaurentPolyY K) (n : ℕ) :
    laurentBracket P (Q ^ n) = C (n : K) * Q ^ (n - 1) * laurentBracket P Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_succ, laurentBracket_mul_right, ih]
      have hC : C ((m + 1 + 1 : ℕ) : K) = C ((m + 1 : ℕ) : K) + 1 := by
        simp [Nat.cast_add, C_add]
      simp only [Nat.add_sub_cancel, hC]
      ring

theorem laurentBracket_pow_left (P : LaurentPolyY K) (n : ℕ) (Q : LaurentPolyY K) :
    laurentBracket (P ^ n) Q = C (n : K) * P ^ (n - 1) * laurentBracket P Q := by
  rw [laurentBracket_skew, laurentBracket_pow_right, laurentBracket_skew]
  ring

theorem laurentBracket_monom (i₁ : ℤ) (j₁ : ℕ) (c₁ : K) (i₂ : ℤ) (j₂ : ℕ) (c₂ : K) :
    laurentBracket (monom i₁ j₁ c₁) (monom i₂ j₂ c₂) =
      if j₁ = 0 ∧ j₂ = 0 then 0
      else monom (i₁ + i₂ - 1) (j₁ + j₂ - 1)
        (((i₁ * (j₂ : ℤ) - (j₁ : ℤ) * i₂ : ℤ) : K) * (c₁ * c₂)) := by
  unfold laurentBracket
  rw [pderivX_monom, pderivY_monom, pderivY_monom, pderivX_monom]
  by_cases hj1 : j₁ = 0 <;> by_cases hj2 : j₂ = 0
  · simp [hj1, hj2]
  · simp only [hj1, hj2, and_false, ↓reduceIte, zero_mul, sub_zero]
    rw [monom_mul_monom]
    have hi : i₁ - 1 + i₂ = i₁ + i₂ - 1 := by omega
    have hj : 0 + (j₂ - 1) = 0 + j₂ - 1 := by omega
    rw [hi, hj]
    congr 1; push_cast; ring
  · simp only [hj1, hj2, false_and, ↓reduceIte, mul_zero, zero_sub]
    rw [monom_mul_monom]
    have hi : i₁ + (i₂ - 1) = i₁ + i₂ - 1 := by omega
    have hj : j₁ - 1 + 0 = j₁ + 0 - 1 := by omega
    rw [hi, hj]
    apply ext_coeff
    intro a b
    simp only [coeff_neg, coeff_monom]
    split_ifs <;> push_cast <;> ring
  · simp only [hj1, hj2, false_and, ↓reduceIte]
    rw [monom_mul_monom, monom_mul_monom]
    have hi1 : i₁ - 1 + i₂ = i₁ + i₂ - 1 := by omega
    have hi2 : i₁ + (i₂ - 1) = i₁ + i₂ - 1 := by omega
    have hj1' : j₁ + (j₂ - 1) = j₁ + j₂ - 1 := by omega
    have hj2' : j₁ - 1 + j₂ = j₁ + j₂ - 1 := by omega
    rw [hi1, hi2, hj1', hj2']
    apply ext_coeff
    intro a b
    simp only [coeff_sub, coeff_monom]
    split_ifs <;> push_cast <;> ring

/-! ### Universal `K`-algebra endomorphism chain rule on `LaurentPolyY K` -/

theorem pderivX_comp_ringHom (φ : LaurentPolyY K →+* LaurentPolyY K)
    (hC : ∀ r : K, φ (C r) = C r) (P : LaurentPolyY K) :
    pderivX (φ P) = φ (pderivX P) * pderivX (φ X) + φ (pderivY P) * pderivX (φ Y) := by
  let ok : LaurentPolyY K → Prop := fun Q =>
    pderivX (φ Q) = φ (pderivX Q) * pderivX (φ X) + φ (pderivY Q) * pderivX (φ Y)
  have h0 : ok 0 := by simp [ok]
  have h1 : ok 1 := by simp [ok]
  have hadd : ∀ A B, ok A → ok B → ok (A + B) := by
    intro A B hA hB
    dsimp [ok] at hA hB ⊢
    simp only [map_add, hA, hB]
    ring
  have hmul : ∀ A B, ok A → ok B → ok (A * B) := by
    intro A B hA hB
    dsimp [ok] at hA hB ⊢
    rw [map_mul, pderivX_mul, hA, hB, pderivX_mul, pderivY_mul, map_add, map_add, map_mul,
      map_mul, map_mul, map_mul]
    ring
  have hpow : ∀ A, ok A → ∀ n : ℕ, ok (A ^ n) := by
    intro A hA n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hA
  have hCok : ∀ r : K, ok (C r) := by
    intro r; dsimp [ok]; simp [hC r]
  have hX : ok X := by dsimp [ok]; simp
  have hY : ok Y := by dsimp [ok]; simp
  have hXInv : ok XInv := by
    dsimp [ok]
    have hprod : pderivX (φ (X * XInv)) = 0 := by
      rw [X_mul_XInv, map_one, pderivX_one]
    rw [map_mul, pderivX_mul] at hprod
    have hinv : φ XInv * φ X = 1 := by
      rw [← map_mul, XInv_mul_X, map_one]
    have hsolve : pderivX (φ XInv) = -(φ XInv ^ 2 * pderivX (φ X)) := by
      calc pderivX (φ XInv)
          = (φ XInv * φ X) * pderivX (φ XInv) := by rw [hinv, one_mul]
        _ = φ XInv * (φ X * pderivX (φ XInv) + pderivX (φ X) * φ XInv) -
            φ XInv ^ 2 * pderivX (φ X) := by ring
        _ = -(φ XInv ^ 2 * pderivX (φ X)) := by rw [hprod]; ring
    have hx2 : monom (-2) 0 (1 : K) = XInv ^ 2 := by
      rw [XInv_pow_eq_monom]; norm_num
    rw [hsolve, pderivX_XInv, pderivY_XInv, hx2, map_neg, map_pow, map_zero]
    ring
  refine induction_linear h0 hadd (fun i j c => ?_) P
  rw [monom_eq_coords]
  refine hmul _ _ (hmul _ _ (hCok c) ?_) (hpow Y hY j)
  split_ifs
  · exact hpow X hX _
  · exact hpow XInv hXInv _

theorem pderivY_comp_ringHom (φ : LaurentPolyY K →+* LaurentPolyY K)
    (hC : ∀ r : K, φ (C r) = C r) (P : LaurentPolyY K) :
    pderivY (φ P) = φ (pderivX P) * pderivY (φ X) + φ (pderivY P) * pderivY (φ Y) := by
  let ok : LaurentPolyY K → Prop := fun Q =>
    pderivY (φ Q) = φ (pderivX Q) * pderivY (φ X) + φ (pderivY Q) * pderivY (φ Y)
  have h0 : ok 0 := by simp [ok]
  have h1 : ok 1 := by simp [ok]
  have hadd : ∀ A B, ok A → ok B → ok (A + B) := by
    intro A B hA hB
    dsimp [ok] at hA hB ⊢
    simp only [map_add, hA, hB]
    ring
  have hmul : ∀ A B, ok A → ok B → ok (A * B) := by
    intro A B hA hB
    dsimp [ok] at hA hB ⊢
    rw [map_mul, pderivY_mul, hA, hB, pderivX_mul, pderivY_mul, map_add, map_add, map_mul,
      map_mul, map_mul, map_mul]
    ring
  have hpow : ∀ A, ok A → ∀ n : ℕ, ok (A ^ n) := by
    intro A hA n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hA
  have hCok : ∀ r : K, ok (C r) := by
    intro r; dsimp [ok]; simp [hC r]
  have hX : ok X := by dsimp [ok]; simp
  have hY : ok Y := by dsimp [ok]; simp
  have hXInv : ok XInv := by
    dsimp [ok]
    have hprod : pderivY (φ (X * XInv)) = 0 := by
      rw [X_mul_XInv, map_one, pderivY_one]
    rw [map_mul, pderivY_mul] at hprod
    have hinv : φ XInv * φ X = 1 := by
      rw [← map_mul, XInv_mul_X, map_one]
    have hsolve : pderivY (φ XInv) = -(φ XInv ^ 2 * pderivY (φ X)) := by
      calc pderivY (φ XInv)
          = (φ XInv * φ X) * pderivY (φ XInv) := by rw [hinv, one_mul]
        _ = φ XInv * (φ X * pderivY (φ XInv) + pderivY (φ X) * φ XInv) -
            φ XInv ^ 2 * pderivY (φ X) := by ring
        _ = -(φ XInv ^ 2 * pderivY (φ X)) := by rw [hprod]; ring
    have hx2 : monom (-2) 0 (1 : K) = XInv ^ 2 := by
      rw [XInv_pow_eq_monom]; norm_num
    rw [hsolve, pderivX_XInv, pderivY_XInv, hx2, map_neg, map_pow, map_zero]
    ring
  refine induction_linear h0 hadd (fun i j c => ?_) P
  rw [monom_eq_coords]
  refine hmul _ _ (hmul _ _ (hCok c) ?_) (hpow Y hY j)
  split_ifs
  · exact hpow X hX _
  · exact hpow XInv hXInv _

/-- **Universal Laurent Jacobian chain rule** (`[GGV1]`, Introduction): for any `K`-algebra
endomorphism `φ : LaurentPolyY K →+* LaurentPolyY K`,
`[φ(P), φ(Q)] = φ([P, Q]) · [φ(x), φ(y)]`. -/
theorem laurentBracket_comp_ringHom (φ : LaurentPolyY K →+* LaurentPolyY K)
    (hC : ∀ r : K, φ (C r) = C r) (P Q : LaurentPolyY K) :
    laurentBracket (φ P) (φ Q) = φ (laurentBracket P Q) * laurentBracket (φ X) (φ Y) := by
  unfold laurentBracket
  rw [pderivX_comp_ringHom φ hC P, pderivY_comp_ringHom φ hC Q,
    pderivY_comp_ringHom φ hC P, pderivX_comp_ringHom φ hC Q]
  simp only [map_sub, map_mul]
  ring

/-! ### Canonical bridge between `MvPolynomial (Fin 2) K` and `LaurentPolyY K` -/

/-- Canonical `K`-algebra embedding `K[x, y] ↪ K[x^{±1}, y]`. -/
noncomputable def ofPoly : MvPolynomial (Fin 2) K →+* LaurentPolyY K :=
  MvPolynomial.eval₂Hom (algebraMap K (LaurentPolyY K)) ![X, Y]

@[simp]
theorem ofPoly_C (c : K) : ofPoly (MvPolynomial.C c) = C c := by
  simp [ofPoly, C]

@[simp]
theorem ofPoly_X_zero : ofPoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = X := by
  simp [ofPoly]

@[simp]
theorem ofPoly_X_one : ofPoly (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = Y := by
  simp [ofPoly]

theorem ofPoly_monomial (d : Fin 2 →₀ ℕ) (c : K) :
    ofPoly (MvPolynomial.monomial d c) = monom (d 0 : ℤ) (d 1) c := by
  unfold ofPoly
  rw [eval₂Hom_monomial]
  have hprod : d.prod (fun i k => (![X, Y] : Fin 2 → LaurentPolyY K) i ^ k) =
      X ^ (d 0) * Y ^ (d 1) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support)]
    · simp [Fin.prod_univ_two]
    · intro i _; simp
  rw [hprod, X_pow_eq_monom, Y_pow_eq_monom]
  change C c * (monom (d 0 : ℤ) 0 1 * monom 0 (d 1) 1) = monom (d 0 : ℤ) (d 1) c
  rw [C_eq_monom, monom_mul_monom, monom_mul_monom]
  simp

theorem ofPoly_monomXY (i j : ℕ) (c : K) :
    ofPoly (monomXY i j c) = monom (i : ℤ) j c := by
  unfold monomXY
  rw [ofPoly_monomial, xyExp_zero, xyExp_one]

theorem coeff_ofPoly_nat (P : MvPolynomial (Fin 2) K) (i j : ℕ) :
    (ofPoly P).coeff ((i : ℤ), j) = coeffXY P i j := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [ofPoly_monomial, coeff_monom]
    unfold coeffXY
    rw [MvPolynomial.coeff_monomial]
    by_cases h : (d 0 : ℤ) = (i : ℤ) ∧ d 1 = j
    · rcases h with ⟨h0, h1⟩
      have h0' : d 0 = i := Int.ofNat.inj h0
      have hd : d = xyExp i j := by
        ext k; fin_cases k
        · simpa using h0'
        · simpa using h1
      simp [hd]
    · have hd : d ≠ xyExp i j := by
        intro heq; apply h; rw [heq]; simp
      have hp : ((d 0 : ℤ), d 1) ≠ ((i : ℤ), j) := by
        intro heq; exact h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
      simp [hd, hp]
  | add P₁ P₂ ih₁ ih₂ =>
    simp [coeffXY, ih₁, ih₂]

theorem coeff_ofPoly_neg (P : MvPolynomial (Fin 2) K) {i : ℤ} (hi : i < 0) (j : ℕ) :
    (ofPoly P).coeff (i, j) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [ofPoly_monomial, coeff_monom]
    have hp : ((d 0 : ℤ), d 1) ≠ (i, j) := by
      intro heq
      have h0 : (d 0 : ℤ) = i := (Prod.mk.inj heq).1
      omega
    simp [hp]
  | add P₁ P₂ ih₁ ih₂ =>
    simp [ih₁, ih₂]

theorem ofPoly_injective : Function.Injective (ofPoly (K := K)) := by
  intro P Q hPQ
  ext d
  have h := congrArg (fun R : LaurentPolyY K => R.coeff ((d 0 : ℤ), d 1)) hPQ
  rw [coeff_ofPoly_nat, coeff_ofPoly_nat] at h
  unfold coeffXY at h
  have hd : xyExp (d 0) (d 1) = d := by
    ext k; fin_cases k <;> simp
  simpa [hd] using h

/-- Predicate asserting that `P : LaurentPolyY K` has no negative powers of `x`, i.e., lies in
the image of `K[x, y]`. -/
def IsPolynomialSupport (P : LaurentPolyY K) : Prop :=
  ∀ p ∈ P.coeff.support, 0 ≤ p.1

theorem isPolynomialSupport_ofPoly (P : MvPolynomial (Fin 2) K) :
    IsPolynomialSupport (ofPoly P) := by
  intro ⟨i, j⟩ hmem
  by_contra hneg
  push Not at hneg
  exact (Finsupp.mem_support_iff.mp hmem) (coeff_ofPoly_neg P hneg j)

/-- Linear projection sending `x^i y^j` (`i ≥ 0`) to `x^i y^j ∈ MvPolynomial (Fin 2) K` and
discarding negative `x`-powers. On `IsPolynomialSupport`, it is the two-sided inverse to `ofPoly`. -/
noncomputable def toPoly : LaurentPolyY K →ₗ[K] MvPolynomial (Fin 2) K :=
  (Finsupp.lsum K fun p : ℤ × ℕ =>
    (LinearMap.id : K →ₗ[K] K).smulRight
      (if 0 ≤ p.1 then monomXY p.1.toNat p.2 (1 : K) else 0)).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp]
theorem toPoly_monom (i : ℤ) (j : ℕ) (c : K) :
    toPoly (monom i j c) = if 0 ≤ i then monomXY i.toNat j c else 0 := by
  change (monom i j c).coeff.sum
    (fun p r => r • (if 0 ≤ p.1 then monomXY p.1.toNat p.2 (1 : K) else 0)) = _
  have hsingle : (monom i j c).coeff = Finsupp.single (i, j) c :=
    AddMonoidAlgebra.coeff_single _ _
  rw [hsingle, Finsupp.sum_single_index (by simp)]
  split_ifs with hi
  · unfold monomXY
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  · simp

theorem toPoly_ofPoly (P : MvPolynomial (Fin 2) K) : toPoly (ofPoly P) = P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [ofPoly_monomial, toPoly_monom]
    have h0 : 0 ≤ (d 0 : ℤ) := Int.natCast_nonneg _
    simp only [h0, ↓reduceIte]
    unfold monomXY
    have hd : xyExp (d 0) (d 1) = d := by
      apply Finsupp.ext; intro k; fin_cases k <;> simp
    rw [Int.toNat_natCast, hd]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂]

theorem ofPoly_toPoly_of_isPolynomialSupport {P : LaurentPolyY K} (hP : IsPolynomialSupport P) :
    ofPoly (toPoly P) = P := by
  conv_lhs => rw [eq_sum_support P]
  conv_rhs => rw [eq_sum_support P]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : 0 ≤ p.1 := hP p hp
  simp only [toPoly_monom, hp0, ↓reduceIte, ofPoly_monomXY]
  have hcast : ((p.1.toNat : ℕ) : ℤ) = p.1 := Int.toNat_of_nonneg hp0
  rw [hcast]

theorem coeffXY_toPoly (P : LaurentPolyY K) (i j : ℕ) :
    coeffXY (toPoly P) i j = P.coeff ((i : ℤ), j) := by
  conv_lhs => rw [eq_sum_support P]
  rw [map_sum]
  unfold coeffXY
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : ((i : ℤ), j) ∈ P.coeff.support
  · rw [Finset.sum_eq_single ((i : ℤ), j)]
    · simp [monomXY]
    · intro b hb hne
      rw [toPoly_monom]
      split_ifs with hb0
      · unfold monomXY
        have hxy : xyExp b.1.toNat b.2 ≠ xyExp i j := by
          intro heq
          rcases xyExp_inj heq with ⟨hi, hj⟩
          apply hne
          ext
          · dsimp; omega
          · dsimp; exact hj
        simp [MvPolynomial.coeff_monomial, hxy]
      · simp
    · intro hn; exact absurd hmem hn
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
    · intro b hb
      rw [toPoly_monom]
      split_ifs with hb0
      · unfold monomXY
        have hxy : xyExp b.1.toNat b.2 ≠ xyExp i j := by
          intro heq
          rcases xyExp_inj heq with ⟨hi, hj⟩
          apply hmem
          have hb_eq : b = ((i : ℤ), j) := by
            ext
            · dsimp; omega
            · dsimp; exact hj
          exact hb_eq ▸ hb
        simp [MvPolynomial.coeff_monomial, hxy]
      · simp

theorem ofPoly_pderiv_zero (P : MvPolynomial (Fin 2) K) :
    ofPoly (MvPolynomial.pderiv 0 P) = pderivX (ofPoly P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [ofPoly_monomial, pderivX_monom, MvPolynomial.pderiv_monomial]
    by_cases hd0 : d 0 = 0
    · simp [hd0]
    · rw [ofPoly_monomial]
      have h0 : ((d - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 : ℤ) = (d 0 : ℤ) - 1 := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      have h1' : (d - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = d 1 := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide), Nat.sub_zero]
      rw [h0, h1']
      congr 1; push_cast; ring
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

theorem ofPoly_pderiv_one (P : MvPolynomial (Fin 2) K) :
    ofPoly (MvPolynomial.pderiv 1 P) = pderivY (ofPoly P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [ofPoly_monomial, pderivY_monom, MvPolynomial.pderiv_monomial]
    by_cases hd1 : d 1 = 0
    · simp [hd1]
    · simp only [hd1, ↓reduceIte, ofPoly_monomial]
      have h0 : ((d - Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 : ℤ) = (d 0 : ℤ) := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide), Nat.sub_zero]
      have h1 : (d - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = d 1 - 1 := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      rw [h0, h1]
      congr 1; ring
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

theorem ofPoly_jacobianBracket (P Q : MvPolynomial (Fin 2) K) :
    ofPoly (jacobianBracket P Q) = laurentBracket (ofPoly P) (ofPoly Q) := by
  unfold jacobianBracket laurentBracket
  simp only [map_sub, map_mul, ofPoly_pderiv_zero, ofPoly_pderiv_one]

theorem jacobianBracket_toPoly {P Q : LaurentPolyY K}
    (hP : IsPolynomialSupport P) (hQ : IsPolynomialSupport Q) :
    jacobianBracket (toPoly P) (toPoly Q) = toPoly (laurentBracket P Q) := by
  have h1 := ofPoly_jacobianBracket (toPoly P) (toPoly Q)
  rw [ofPoly_toPoly_of_isPolynomialSupport hP, ofPoly_toPoly_of_isPolynomialSupport hQ] at h1
  rw [← h1, toPoly_ofPoly]

end BasicAndDerivations

/-! ### Weighted `(ρ, σ)`-valuation, leading forms, Euler identity, and dehomogenization -/

section WeightedGrading

variable {K : Type*} [CommRing K]

/-- Integer weight `ρ i + σ j` of an exponent `p = (i, j) ∈ ℤ × ℕ`. -/
def weight (ρ σ : ℤ) (p : ℤ × ℕ) : ℤ :=
  ρ * p.1 + σ * (p.2 : ℤ)

/-- Cross product `(ρ, σ) × (i, j) = ρ j - σ i` ordering points counterclockwise along any
`(ρ, σ)`-face (`[GGV1]`, Notation 1.5 and Remark 1.6). -/
def cross (ρ σ : ℤ) (p : ℤ × ℕ) : ℤ :=
  ρ * (p.2 : ℤ) - σ * p.1

theorem weight_add (ρ σ : ℤ) (p q : ℤ × ℕ) :
    weight ρ σ (p + q) = weight ρ σ p + weight ρ σ q := by
  unfold weight
  change ρ * (p.1 + q.1) + σ * ((p.2 + q.2 : ℕ) : ℤ) = _
  push_cast; ring

theorem cross_add (ρ σ : ℤ) (p q : ℤ × ℕ) :
    cross ρ σ (p + q) = cross ρ σ p + cross ρ σ q := by
  unfold cross
  change ρ * ((p.2 + q.2 : ℕ) : ℤ) - σ * (p.1 + q.1) = _
  push_cast; ring

/-- Injectivity of `(weight ρ σ, cross ρ σ)` on `ℤ × ℕ` whenever `(ρ, σ) ≠ (0, 0)`. -/
theorem eq_of_weight_eq_of_cross_eq {ρ σ : ℤ} (hρσ : ρ ≠ 0 ∨ σ ≠ 0)
    {p q : ℤ × ℕ} (hw : weight ρ σ p = weight ρ σ q) (hc : cross ρ σ p = cross ρ σ q) :
    p = q := by
  unfold weight at hw
  unfold cross at hc
  have hpos : 0 < ρ ^ 2 + σ ^ 2 := by
    rcases hρσ with hρ | hσ
    · have : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ
      have : 0 ≤ σ ^ 2 := sq_nonneg σ
      linarith
    · have : 0 ≤ ρ ^ 2 := sq_nonneg ρ
      have : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
      linarith
  have h1 : (ρ ^ 2 + σ ^ 2) * (p.1 - q.1) = 0 := by
    linear_combination ρ * hw - σ * hc
  have h2 : (ρ ^ 2 + σ ^ 2) * ((p.2 : ℤ) - (q.2 : ℤ)) = 0 := by
    linear_combination σ * hw + ρ * hc
  have hp1 : p.1 = q.1 := by
    have := (mul_eq_zero.mp h1).resolve_left (by omega)
    omega
  have hp2 : p.2 = q.2 := by
    have := (mul_eq_zero.mp h2).resolve_left (by omega)
    omega
  exact Prod.ext hp1 hp2

/-- Maximum `(ρ, σ)`-weight `v_{ρ,σ}(P)` of `P` (`0` when `P = 0`). -/
noncomputable def vWeight (ρ σ : ℤ) (P : LaurentPolyY K) : ℤ :=
  if h : P.coeff.support.Nonempty then P.coeff.support.sup' h (weight ρ σ) else 0

/-- Minimum `(ρ, σ)`-weight `v_{\min}(P) = -v_{-ρ,-σ}(P)` of `P` (`0` when `P = 0`). -/
noncomputable def minWeight (ρ σ : ℤ) (P : LaurentPolyY K) : ℤ :=
  if h : P.coeff.support.Nonempty then P.coeff.support.inf' h (weight ρ σ) else 0

/-- Homogeneous component of `P` of exact `(ρ, σ)`-weight `d`. -/
noncomputable def homogPart (ρ σ d : ℤ) (P : LaurentPolyY K) : LaurentPolyY K :=
  ∑ p ∈ P.coeff.support.filter (fun p => weight ρ σ p = d), monom p.1 p.2 (P.coeff p)

/-- The `(ρ, σ)`-leading form `ℓ_{ρ,σ}(P)` of `P`. -/
noncomputable def leadForm (ρ σ : ℤ) (P : LaurentPolyY K) : LaurentPolyY K :=
  homogPart ρ σ (vWeight ρ σ P) P

/-- Predicate that `P` is `(ρ, σ)`-homogeneous of weight `d`. -/
def IsWeightedHomog (ρ σ d : ℤ) (P : LaurentPolyY K) : Prop :=
  ∀ p ∈ P.coeff.support, weight ρ σ p = d

theorem coeff_homogPart (ρ σ d : ℤ) (P : LaurentPolyY K) (p : ℤ × ℕ) :
    (homogPart ρ σ d P).coeff p = if weight ρ σ p = d then P.coeff p else 0 := by
  unfold homogPart
  rw [coeff_sum]
  split_ifs with hwd
  · by_cases hmem : p ∈ P.coeff.support
    · rw [Finset.sum_eq_single p]
      · simp [coeff_monom]
      · intro b _ hb
        have hbne : (b.1, b.2) ≠ p := by simpa [Prod.eta] using hb
        simp [coeff_monom, hbne]
      · intro hn
        exact absurd (Finset.mem_filter.mpr ⟨hmem, hwd⟩) hn
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hmem).symm
      · intro b hb
        have hbne : (b.1, b.2) ≠ p := by
          intro heq; apply hmem
          rw [← heq]; simpa [Prod.eta] using (Finset.mem_filter.mp hb).1
        simp [coeff_monom, hbne]
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hbne : (b.1, b.2) ≠ p := by
      intro heq; apply hwd
      have hbw := (Finset.mem_filter.mp hb).2
      rw [← heq]; simpa [Prod.eta] using hbw
    simp [coeff_monom, hbne]

theorem coeff_leadForm (ρ σ : ℤ) (P : LaurentPolyY K) (p : ℤ × ℕ) :
    (leadForm ρ σ P).coeff p = if weight ρ σ p = vWeight ρ σ P then P.coeff p else 0 :=
  coeff_homogPart ρ σ (vWeight ρ σ P) P p

theorem homogPart_add (ρ σ d : ℤ) (P Q : LaurentPolyY K) :
    homogPart ρ σ d (P + Q) = homogPart ρ σ d P + homogPart ρ σ d Q := by
  apply ext_coeff
  intro i j
  simp only [coeff_add, coeff_homogPart]
  split_ifs <;> ring

theorem homogPart_sub (ρ σ d : ℤ) (P Q : LaurentPolyY K) :
    homogPart ρ σ d (P - Q) = homogPart ρ σ d P - homogPart ρ σ d Q := by
  apply ext_coeff
  intro i j
  simp only [coeff_sub, coeff_homogPart]
  split_ifs <;> ring

theorem homogPart_isWeightedHomog (ρ σ d : ℤ) (P : LaurentPolyY K) :
    IsWeightedHomog ρ σ d (homogPart ρ σ d P) := by
  intro p hp
  have hc := Finsupp.mem_support_iff.mp hp
  rw [coeff_homogPart] at hc
  by_contra hne
  simp [hne] at hc

theorem leadForm_isWeightedHomog (ρ σ : ℤ) (P : LaurentPolyY K) :
    IsWeightedHomog ρ σ (vWeight ρ σ P) (leadForm ρ σ P) :=
  homogPart_isWeightedHomog ρ σ (vWeight ρ σ P) P

theorem weight_le_vWeight {ρ σ : ℤ} {P : LaurentPolyY K} {p : ℤ × ℕ}
    (hp : p ∈ P.coeff.support) : weight ρ σ p ≤ vWeight ρ σ P := by
  have hne : P.coeff.support.Nonempty := ⟨p, hp⟩
  unfold vWeight
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (weight ρ σ) hp

theorem minWeight_le_weight {ρ σ : ℤ} {P : LaurentPolyY K} {p : ℤ × ℕ}
    (hp : p ∈ P.coeff.support) : minWeight ρ σ P ≤ weight ρ σ p := by
  have hne : P.coeff.support.Nonempty := ⟨p, hp⟩
  unfold minWeight
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (weight ρ σ) hp

theorem exists_mem_support_weight_eq_vWeight (ρ σ : ℤ) {P : LaurentPolyY K} (hP : P ≠ 0) :
    ∃ p ∈ P.coeff.support, weight ρ σ p = vWeight ρ σ P := by
  have hne : P.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hP (AddMonoidAlgebra.ext (Finsupp.support_eq_empty.mp hemp))
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup' hne (weight ρ σ)
  refine ⟨p, hp, ?_⟩
  unfold vWeight
  simp [hne, hmax]

theorem leadForm_ne_zero (ρ σ : ℤ) {P : LaurentPolyY K} (hP : P ≠ 0) :
    leadForm ρ σ P ≠ 0 := by
  obtain ⟨p, hp, hwp⟩ := exists_mem_support_weight_eq_vWeight ρ σ hP
  intro h0
  have hc := congrArg (fun R : LaurentPolyY K => R.coeff p) h0
  simp only [coeff_leadForm, hwp, ↓reduceIte, coeff_zero] at hc
  exact (Finsupp.mem_support_iff.mp hp) hc

theorem vWeight_of_isWeightedHomog {ρ σ d : ℤ} {P : LaurentPolyY K}
    (hP0 : P ≠ 0) (hP : IsWeightedHomog ρ σ d P) :
    vWeight ρ σ P = d := by
  obtain ⟨p, hp, hwp⟩ := exists_mem_support_weight_eq_vWeight ρ σ hP0
  rw [← hwp, hP p hp]

theorem leadForm_eq_self_of_isWeightedHomog {ρ σ d : ℤ} {P : LaurentPolyY K}
    (hP : IsWeightedHomog ρ σ d P) :
    leadForm ρ σ P = P := by
  by_cases hP0 : P = 0
  · subst hP0
    apply ext_coeff; intro i j; simp [coeff_leadForm]
  · have hv : vWeight ρ σ P = d := vWeight_of_isWeightedHomog hP0 hP
    apply ext_coeff
    intro i j
    rw [coeff_leadForm, hv]
    by_cases hmem : (i, j) ∈ P.coeff.support
    · simp [hP (i, j) hmem]
    · have hc0 : P.coeff (i, j) = 0 := Finsupp.notMem_support_iff.mp hmem
      simp [hc0]

theorem vWeight_le_of_bound {ρ σ B : ℤ} {P : LaurentPolyY K} (hP0 : P ≠ 0)
    (hB : ∀ p ∈ P.coeff.support, weight ρ σ p ≤ B) :
    vWeight ρ σ P ≤ B := by
  obtain ⟨p, hp, hwp⟩ := exists_mem_support_weight_eq_vWeight ρ σ hP0
  rw [← hwp]
  exact hB p hp

theorem vWeight_eq_of_homogPart_ne_zero {ρ σ B : ℤ} {P : LaurentPolyY K}
    (hB : ∀ p ∈ P.coeff.support, weight ρ σ p ≤ B)
    (htop : homogPart ρ σ B P ≠ 0) :
    P ≠ 0 ∧ vWeight ρ σ P = B ∧ leadForm ρ σ P = homogPart ρ σ B P := by
  have hne_supp : (homogPart ρ σ B P).coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact htop (AddMonoidAlgebra.ext (Finsupp.support_eq_empty.mp hemp))
  obtain ⟨p, hp⟩ := hne_supp
  have hpc : (homogPart ρ σ B P).coeff p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [coeff_homogPart] at hpc
  have hwp : weight ρ σ p = B := by
    by_contra hne; simp [hne] at hpc
  simp only [hwp, ↓reduceIte] at hpc
  have hpP : p ∈ P.coeff.support := Finsupp.mem_support_iff.mpr hpc
  have hP0 : P ≠ 0 := by
    intro h0; subst h0; exact hpc rfl
  have hv : vWeight ρ σ P = B :=
    le_antisymm (vWeight_le_of_bound hP0 hB) (hwp ▸ weight_le_vWeight hpP)
  refine ⟨hP0, hv, ?_⟩
  unfold leadForm
  rw [hv]

/-- Every exponent in `(P * Q).coeff.support` is a sum of exponents from `P` and `Q`. -/
theorem exists_add_of_mem_support_mul {P Q : LaurentPolyY K} {r : ℤ × ℕ}
    (hr : r ∈ (P * Q).coeff.support) :
    ∃ p ∈ P.coeff.support, ∃ q ∈ Q.coeff.support, p + q = r ∧
      P.coeff p * Q.coeff q ≠ 0 := by
  have hrc : (P * Q).coeff r ≠ 0 := Finsupp.mem_support_iff.mp hr
  have hmul : P * Q = ∑ p ∈ P.coeff.support, ∑ q ∈ Q.coeff.support,
      monom (p.1 + q.1) (p.2 + q.2) (P.coeff p * Q.coeff q) := by
    conv_lhs => rw [eq_sum_support P, eq_sum_support Q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => monom_mul_monom _ _ _ _ _ _
  rw [hmul, coeff_sum] at hrc
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrc
  rw [coeff_sum] at hpne
  obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpne
  rw [coeff_monom] at hqne
  by_cases heq : (p.1 + q.1, p.2 + q.2) = r
  · simp only [heq, ↓reduceIte] at hqne
    exact ⟨p, hp, q, hq, heq, hqne⟩
  · simp [heq] at hqne

/-- Every exponent in `(laurentBracket P Q).coeff.support` comes from a non-constant monomial pair
`(p, q) ∈ P.support × Q.support` at `(p.1 + q.1 - 1, p.2 + q.2 - 1)` with `p.2 + q.2 ≥ 1`. -/
theorem exists_pair_of_mem_support_laurentBracket {P Q : LaurentPolyY K} {r : ℤ × ℕ}
    (hr : r ∈ (laurentBracket P Q).coeff.support) :
    ∃ p ∈ P.coeff.support, ∃ q ∈ Q.coeff.support,
      1 ≤ p.2 + q.2 ∧
      (p.1 + q.1 - 1, p.2 + q.2 - 1) = r ∧
      (((p.1 * (q.2 : ℤ) - (p.2 : ℤ) * q.1 : ℤ) : K) * (P.coeff p * Q.coeff q)) ≠ 0 := by
  have hrc : (laurentBracket P Q).coeff r ≠ 0 := Finsupp.mem_support_iff.mp hr
  have hbr : laurentBracket P Q = ∑ p ∈ P.coeff.support, ∑ q ∈ Q.coeff.support,
      laurentBracket (monom p.1 p.2 (P.coeff p)) (monom q.1 q.2 (Q.coeff q)) := by
    conv_lhs => rw [eq_sum_support P, eq_sum_support Q]
    rw [laurentBracket_sum_left]
    refine Finset.sum_congr rfl fun p _ => laurentBracket_sum_right _ _ _
  rw [hbr, coeff_sum] at hrc
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrc
  rw [coeff_sum] at hpne
  obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpne
  rw [laurentBracket_monom] at hqne
  by_cases hj0 : p.2 = 0 ∧ q.2 = 0
  · simp [hj0] at hqne
  · simp only [hj0, ↓reduceIte, coeff_monom] at hqne
    by_cases heq : (p.1 + q.1 - 1, p.2 + q.2 - 1) = r
    · simp only [heq, ↓reduceIte] at hqne
      exact ⟨p, hp, q, hq, by omega, heq, hqne⟩
    · simp [heq] at hqne

theorem isWeightedHomog_zero (ρ σ d : ℤ) : IsWeightedHomog ρ σ d (0 : LaurentPolyY K) := by
  intro p hp; simp at hp

theorem isWeightedHomog_add {ρ σ d : ℤ} {P Q : LaurentPolyY K}
    (hP : IsWeightedHomog ρ σ d P) (hQ : IsWeightedHomog ρ σ d Q) :
    IsWeightedHomog ρ σ d (P + Q) := by
  intro p hp
  rcases Finset.mem_union.mp (Finsupp.support_add hp) with hpP | hpQ
  · exact hP p hpP
  · exact hQ p hpQ

theorem isWeightedHomog_sub {ρ σ d : ℤ} {P Q : LaurentPolyY K}
    (hP : IsWeightedHomog ρ σ d P) (hQ : IsWeightedHomog ρ σ d Q) :
    IsWeightedHomog ρ σ d (P - Q) := by
  intro p hp
  have hneg : IsWeightedHomog ρ σ d (-Q) := fun q hq => hQ q (by simpa using hq)
  simpa [sub_eq_add_neg] using isWeightedHomog_add hP hneg p (by simpa [sub_eq_add_neg] using hp)

theorem isWeightedHomog_monom (ρ σ : ℤ) (i : ℤ) (j : ℕ) (c : K) :
    IsWeightedHomog ρ σ (weight ρ σ (i, j)) (monom i j c) := by
  intro p hp
  have hc := Finsupp.mem_support_iff.mp hp
  rw [coeff_monom] at hc
  by_cases heq : (i, j) = p
  · rw [← heq]
  · simp [heq] at hc

theorem isWeightedHomog_C_mul {ρ σ d : ℤ} (c : K) {P : LaurentPolyY K}
    (hP : IsWeightedHomog ρ σ d P) :
    IsWeightedHomog ρ σ d (C c * P) := by
  intro p hp
  have hc := Finsupp.mem_support_iff.mp hp
  rw [coeff_C_mul] at hc
  have hpP : p ∈ P.coeff.support :=
    Finsupp.mem_support_iff.mpr (fun h0 => hc (by rw [h0, mul_zero]))
  exact hP p hpP

theorem isWeightedHomog_mul {ρ σ d₁ d₂ : ℤ} {P Q : LaurentPolyY K}
    (hP : IsWeightedHomog ρ σ d₁ P) (hQ : IsWeightedHomog ρ σ d₂ Q) :
    IsWeightedHomog ρ σ (d₁ + d₂) (P * Q) := by
  intro r hr
  obtain ⟨p, hp, q, hq, rfl, -⟩ := exists_add_of_mem_support_mul hr
  rw [weight_add, hP p hp, hQ q hq]

theorem isWeightedHomog_laurentBracket {ρ σ d₁ d₂ : ℤ} {P Q : LaurentPolyY K}
    (hP : IsWeightedHomog ρ σ d₁ P) (hQ : IsWeightedHomog ρ σ d₂ Q) :
    IsWeightedHomog ρ σ (d₁ + d₂ - (ρ + σ)) (laurentBracket P Q) := by
  intro r hr
  obtain ⟨p, hp, q, hq, hj, rfl, -⟩ := exists_pair_of_mem_support_laurentBracket hr
  unfold weight
  have h1 := hP p hp
  have h2 := hQ q hq
  unfold weight at h1 h2
  have hjcast : ((p.2 + q.2 - 1 : ℕ) : ℤ) = (p.2 : ℤ) + (q.2 : ℤ) - 1 := by omega
  dsimp only
  rw [hjcast]
  linarith

theorem weight_mem_support_mul_le {ρ σ : ℤ} {P Q : LaurentPolyY K} {r : ℤ × ℕ}
    (hr : r ∈ (P * Q).coeff.support) :
    weight ρ σ r ≤ vWeight ρ σ P + vWeight ρ σ Q := by
  obtain ⟨p, hp, q, hq, rfl, -⟩ := exists_add_of_mem_support_mul hr
  rw [weight_add]
  exact add_le_add (weight_le_vWeight hp) (weight_le_vWeight hq)

theorem weight_mem_support_laurentBracket_le {ρ σ : ℤ} {P Q : LaurentPolyY K} {r : ℤ × ℕ}
    (hr : r ∈ (laurentBracket P Q).coeff.support) :
    weight ρ σ r ≤ vWeight ρ σ P + vWeight ρ σ Q - (ρ + σ) := by
  obtain ⟨p, hp, q, hq, hj, rfl, -⟩ := exists_pair_of_mem_support_laurentBracket hr
  have h1 := weight_le_vWeight (ρ := ρ) (σ := σ) hp
  have h2 := weight_le_vWeight (ρ := ρ) (σ := σ) hq
  unfold weight at h1 h2 ⊢
  have hjcast : ((p.2 + q.2 - 1 : ℕ) : ℤ) = (p.2 : ℤ) + (q.2 : ℤ) - 1 := by omega
  dsimp only
  rw [hjcast]
  linarith

theorem homogPart_eq_self_of_isWeightedHomog {ρ σ d : ℤ} {P : LaurentPolyY K}
    (hP : IsWeightedHomog ρ σ d P) :
    homogPart ρ σ d P = P := by
  apply ext_coeff
  intro i j
  rw [coeff_homogPart]
  by_cases hmem : (i, j) ∈ P.coeff.support
  · simp [hP (i, j) hmem]
  · have hc0 : P.coeff (i, j) = 0 := Finsupp.notMem_support_iff.mp hmem
    simp [hc0]

theorem homogPart_eq_zero_of_lt {ρ σ d : ℤ} {P : LaurentPolyY K}
    (hP : ∀ p ∈ P.coeff.support, weight ρ σ p < d) :
    homogPart ρ σ d P = 0 := by
  apply ext_coeff
  intro i j
  rw [coeff_homogPart, coeff_zero]
  split_ifs with hw
  · by_contra hne
    have hlt := hP (i, j) (Finsupp.mem_support_iff.mpr hne)
    omega
  · rfl

theorem weight_sub_leadForm_lt {ρ σ : ℤ} {P : LaurentPolyY K} {p : ℤ × ℕ}
    (hp : p ∈ (P - leadForm ρ σ P).coeff.support) :
    weight ρ σ p < vWeight ρ σ P := by
  have hpc : (P - leadForm ρ σ P).coeff p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [coeff_sub, coeff_leadForm] at hpc
  have hpP : p ∈ P.coeff.support := by
    by_contra hnot
    have hc0 : P.coeff p = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [hc0] at hpc
  have hle : weight ρ σ p ≤ vWeight ρ σ P := weight_le_vWeight hpP
  have hne : weight ρ σ p ≠ vWeight ρ σ P := by
    intro heq; simp [heq] at hpc
  omega

/-- Top homogeneous component of `P * Q` at `v(P) + v(Q)` equals `ℓ(P) * ℓ(Q)`. -/
theorem homogPart_mul_top (ρ σ : ℤ) (P Q : LaurentPolyY K) :
    homogPart ρ σ (vWeight ρ σ P + vWeight ρ σ Q) (P * Q) =
      leadForm ρ σ P * leadForm ρ σ Q := by
  let P₁ := leadForm ρ σ P
  let P₂ := P - P₁
  let Q₁ := leadForm ρ σ Q
  let Q₂ := Q - Q₁
  have hdecomp : P * Q = P₁ * Q₁ + (P₁ * Q₂ + P₂ * Q) := by
    dsimp [P₁, P₂, Q₁, Q₂]; ring
  rw [hdecomp, homogPart_add, homogPart_add]
  have hmain : homogPart ρ σ (vWeight ρ σ P + vWeight ρ σ Q) (P₁ * Q₁) = P₁ * Q₁ :=
    homogPart_eq_self_of_isWeightedHomog
      (isWeightedHomog_mul (leadForm_isWeightedHomog ρ σ P) (leadForm_isWeightedHomog ρ σ Q))
  have hrem1 : homogPart ρ σ (vWeight ρ σ P + vWeight ρ σ Q) (P₁ * Q₂) = 0 := by
    refine homogPart_eq_zero_of_lt fun r hr => ?_
    obtain ⟨p, hp, q, hq, rfl, -⟩ := exists_add_of_mem_support_mul hr
    rw [weight_add, leadForm_isWeightedHomog ρ σ P p hp]
    have hqlt : weight ρ σ q < vWeight ρ σ Q := weight_sub_leadForm_lt hq
    omega
  have hrem2 : homogPart ρ σ (vWeight ρ σ P + vWeight ρ σ Q) (P₂ * Q) = 0 := by
    refine homogPart_eq_zero_of_lt fun r hr => ?_
    obtain ⟨p, hp, q, hq, rfl, -⟩ := exists_add_of_mem_support_mul hr
    rw [weight_add]
    have hplt : weight ρ σ p < vWeight ρ σ P := weight_sub_leadForm_lt hp
    have hqle : weight ρ σ q ≤ vWeight ρ σ Q := weight_le_vWeight hq
    omega
  rw [hmain, hrem1, hrem2, add_zero, add_zero]

/-- Top homogeneous component of `[P, Q]` at `v(P) + v(Q) - (ρ + σ)` equals `[ℓ(P), ℓ(Q)]`. -/
theorem homogPart_laurentBracket_top (ρ σ : ℤ) (P Q : LaurentPolyY K) :
    homogPart ρ σ (vWeight ρ σ P + vWeight ρ σ Q - (ρ + σ)) (laurentBracket P Q) =
      laurentBracket (leadForm ρ σ P) (leadForm ρ σ Q) := by
  let P₁ := leadForm ρ σ P
  let P₂ := P - P₁
  let Q₁ := leadForm ρ σ Q
  let Q₂ := Q - Q₁
  have hP : P = P₁ + P₂ := by dsimp [P₁, P₂]; ring
  have hQ : Q = Q₁ + Q₂ := by dsimp [Q₁, Q₂]; ring
  have hdecomp : laurentBracket P Q =
      laurentBracket P₁ Q₁ + (laurentBracket P₁ Q₂ + laurentBracket P₂ Q) := by
    calc laurentBracket P Q
        = laurentBracket (P₁ + P₂) Q := by rw [← hP]
      _ = laurentBracket P₁ Q + laurentBracket P₂ Q := laurentBracket_add_left _ _ _
      _ = laurentBracket P₁ (Q₁ + Q₂) + laurentBracket P₂ Q := by rw [← hQ]
      _ = (laurentBracket P₁ Q₁ + laurentBracket P₁ Q₂) + laurentBracket P₂ Q := by
          rw [laurentBracket_add_right]
      _ = laurentBracket P₁ Q₁ + (laurentBracket P₁ Q₂ + laurentBracket P₂ Q) := add_assoc _ _ _
  rw [hdecomp, homogPart_add, homogPart_add]
  have hmain : homogPart ρ σ (vWeight ρ σ P + vWeight ρ σ Q - (ρ + σ))
      (laurentBracket P₁ Q₁) = laurentBracket P₁ Q₁ :=
    homogPart_eq_self_of_isWeightedHomog
      (isWeightedHomog_laurentBracket (leadForm_isWeightedHomog ρ σ P)
        (leadForm_isWeightedHomog ρ σ Q))
  have hrem1 : homogPart ρ σ (vWeight ρ σ P + vWeight ρ σ Q - (ρ + σ))
      (laurentBracket P₁ Q₂) = 0 := by
    refine homogPart_eq_zero_of_lt fun r hr => ?_
    obtain ⟨p, hp, q, hq, hj, rfl, -⟩ := exists_pair_of_mem_support_laurentBracket hr
    have h1 := leadForm_isWeightedHomog ρ σ P p hp
    have h2 : weight ρ σ q < vWeight ρ σ Q := weight_sub_leadForm_lt hq
    unfold weight at h1 h2 ⊢
    have hjcast : ((p.2 + q.2 - 1 : ℕ) : ℤ) = (p.2 : ℤ) + (q.2 : ℤ) - 1 := by omega
    dsimp only; rw [hjcast]; linarith
  have hrem2 : homogPart ρ σ (vWeight ρ σ P + vWeight ρ σ Q - (ρ + σ))
      (laurentBracket P₂ Q) = 0 := by
    refine homogPart_eq_zero_of_lt fun r hr => ?_
    obtain ⟨p, hp, q, hq, hj, rfl, -⟩ := exists_pair_of_mem_support_laurentBracket hr
    have h1 : weight ρ σ p < vWeight ρ σ P := weight_sub_leadForm_lt hp
    have h2 : weight ρ σ q ≤ vWeight ρ σ Q := weight_le_vWeight hq
    unfold weight at h1 h2 ⊢
    have hjcast : ((p.2 + q.2 - 1 : ℕ) : ℤ) = (p.2 : ℤ) + (q.2 : ℤ) - 1 := by omega
    dsimp only; rw [hjcast]; linarith
  rw [hmain, hrem1, hrem2, add_zero, add_zero]

/-- **`[GGV1]` Proposition 1.9 (`pr v de un conmutador`)**: whenever `[ℓ(P), ℓ(Q)] ≠ 0`,
`[P, Q] ≠ 0`, `v([P, Q]) = v(P) + v(Q) - (ρ + σ)`, and `ℓ([P, Q]) = [ℓ(P), ℓ(Q)]`. -/
theorem leadForm_laurentBracket_of_ne_zero {ρ σ : ℤ} {P Q : LaurentPolyY K}
    (hbr : laurentBracket (leadForm ρ σ P) (leadForm ρ σ Q) ≠ 0) :
    laurentBracket P Q ≠ 0 ∧
      vWeight ρ σ (laurentBracket P Q) = vWeight ρ σ P + vWeight ρ σ Q - (ρ + σ) ∧
      leadForm ρ σ (laurentBracket P Q) = laurentBracket (leadForm ρ σ P) (leadForm ρ σ Q) := by
  have htop : homogPart ρ σ (vWeight ρ σ P + vWeight ρ σ Q - (ρ + σ)) (laurentBracket P Q) ≠ 0 := by
    rwa [homogPart_laurentBracket_top]
  obtain ⟨hne, hv, hlead⟩ :=
    vWeight_eq_of_homogPart_ne_zero (fun r hr => weight_mem_support_laurentBracket_le hr) htop
  rw [homogPart_laurentBracket_top] at hlead
  exact ⟨hne, hv, hlead⟩

/-! ### Euler derivation identity and `x ↦ 1` dehomogenization -/

/-- Weighted Euler derivation identity `ρ x ∂_x P + σ y ∂_y P = d P` for `(ρ, σ)`-homogeneous `P`
of weight `d`. -/
theorem euler_identity {ρ σ d : ℤ} {P : LaurentPolyY K} (hP : IsWeightedHomog ρ σ d P) :
    C (ρ : K) * X * pderivX P + C (σ : K) * Y * pderivY P = C (d : K) * P := by
  conv_lhs => rw [eq_sum_support P]
  conv_rhs => rw [eq_sum_support P]
  rw [map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hwp : ρ * p.1 + σ * (p.2 : ℤ) = d := hP p hp
  rw [pderivX_monom, pderivY_monom]
  by_cases hj : p.2 = 0
  · simp only [hj, ↓reduceIte, mul_zero, add_zero]
    unfold X
    rw [C_eq_monom, C_eq_monom, monom_mul_monom, monom_mul_monom, monom_mul_monom]
    have hi : 0 + 1 + (p.1 - 1) = p.1 := by omega
    rw [hi, zero_add, zero_add, zero_add]
    congr 1
    have hwp0 : ρ * p.1 = d := by simpa [hj] using hwp
    rw [← hwp0]
    push_cast; ring
  · simp only [hj, ↓reduceIte]
    unfold X Y
    rw [C_eq_monom, C_eq_monom, C_eq_monom,
      monom_mul_monom, monom_mul_monom, monom_mul_monom, monom_mul_monom, monom_mul_monom]
    have hi : 0 + 1 + (p.1 - 1) = p.1 := by omega
    have hj' : 0 + 1 + (p.2 - 1) = p.2 := by omega
    rw [hi, hj']
    simp only [zero_add, add_zero]
    rw [← monom_add]
    congr 1
    rw [← hwp]
    push_cast; ring

/-- Weighted Wronskian elimination of `∂_x`: for `(ρ, σ)`-homogeneous `U, V` of weights `d₁, d₂`,
`ρ x [U, V] = d₁ U ∂_y V - d₂ (∂_y U) V`. -/
theorem euler_laurentBracket {ρ σ d₁ d₂ : ℤ} {U V : LaurentPolyY K}
    (hU : IsWeightedHomog ρ σ d₁ U) (hV : IsWeightedHomog ρ σ d₂ V) :
    C (ρ : K) * X * laurentBracket U V =
      C (d₁ : K) * U * pderivY V - C (d₂ : K) * pderivY U * V := by
  have heU := euler_identity hU
  have heV := euler_identity hV
  have hUx : C (ρ : K) * X * pderivX U = C (d₁ : K) * U - C (σ : K) * Y * pderivY U := by
    linear_combination heU
  have hVx : C (ρ : K) * X * pderivX V = C (d₂ : K) * V - C (σ : K) * Y * pderivY V := by
    linear_combination heV
  unfold laurentBracket
  calc C (ρ : K) * X * (pderivX U * pderivY V - pderivY U * pderivX V)
      = (C (ρ : K) * X * pderivX U) * pderivY V - pderivY U * (C (ρ : K) * X * pderivX V) := by
        ring
    _ = (C (d₁ : K) * U - C (σ : K) * Y * pderivY U) * pderivY V -
          pderivY U * (C (d₂ : K) * V - C (σ : K) * Y * pderivY V) := by
        rw [hUx, hVx]
    _ = C (d₁ : K) * U * pderivY V - C (d₂ : K) * pderivY U * V := by ring

/-- Dehomogenization ring homomorphism `dehomX : K[x^{±1}, y] →+* K[Y]` sending `x ↦ 1` and
`y ↦ Polynomial.X`. -/
noncomputable def dehomX : LaurentPolyY K →+* Polynomial K :=
  AddMonoidAlgebra.liftNCRingHom Polynomial.C
    { toFun := fun m => Polynomial.X ^ (Multiplicative.toAdd m).2
      map_one' := by simp
      map_mul' := fun a b => by
        change Polynomial.X ^ ((Multiplicative.toAdd a + Multiplicative.toAdd b).2) = _
        simp [pow_add] }
    (fun _ _ => Commute.all _ _)

@[simp]
theorem dehomX_monom (i : ℤ) (j : ℕ) (c : K) :
    dehomX (monom i j c) = Polynomial.monomial j c := by
  unfold dehomX monom
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  simp [Polynomial.C_mul_X_pow_eq_monomial]

@[simp]
theorem dehomX_C (c : K) : dehomX (C c) = Polynomial.C c := by
  rw [C_eq_monom, dehomX_monom]
  rfl

@[simp]
theorem dehomX_X : dehomX (X : LaurentPolyY K) = 1 := by
  unfold X
  rw [dehomX_monom]
  rfl

@[simp]
theorem dehomX_Y : dehomX (Y : LaurentPolyY K) = Polynomial.X := by
  unfold Y
  rw [dehomX_monom, Polynomial.monomial_one_one_eq_X]

theorem dehomX_pderivY (P : LaurentPolyY K) :
    dehomX (pderivY P) = Polynomial.derivative (dehomX P) := by
  induction P using induction_linear with
  | h0 => simp
  | hadd P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | hmonom i j c =>
    rw [pderivY_monom, dehomX_monom, Polynomial.derivative_monomial]
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte, dehomX_monom]
      congr 1; ring

theorem coeff_dehomX_of_isWeightedHomog {ρ σ d : ℤ} (hρ : ρ ≠ 0) {P : LaurentPolyY K}
    (hP : IsWeightedHomog ρ σ d P) {p : ℤ × ℕ} (hp : p ∈ P.coeff.support) :
    (dehomX P).coeff p.2 = P.coeff p := by
  conv_lhs => rw [eq_sum_support P]
  rw [map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q hq hqp
    rw [dehomX_monom, Polynomial.coeff_monomial]
    have hjne : q.2 ≠ p.2 := by
      intro hj
      apply hqp
      have hwq := hP q hq
      have hwp := hP p hp
      unfold weight at hwq hwp
      rw [hj] at hwq
      have hqi : q.1 = p.1 := mul_left_cancel₀ hρ (by linarith)
      exact Prod.ext hqi hj
    simp [hjne]
  · intro hn; exact absurd hp hn

theorem coeff_dehomX_eq_zero_of_no_point {ρ σ d : ℤ} {P : LaurentPolyY K}
    (hP : IsWeightedHomog ρ σ d P) (j : ℕ)
    (hno : ∀ i : ℤ, weight ρ σ (i, j) = d → P.coeff (i, j) = 0) :
    (dehomX P).coeff j = 0 := by
  conv_lhs => rw [eq_sum_support P]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [dehomX_monom, Polynomial.coeff_monomial]
  split_ifs with hj
  · subst hj
    exact hno q.1 (hP q hq)
  · rfl

theorem dehomX_injective_of_isWeightedHomog {ρ σ d : ℤ} (hρ : ρ ≠ 0)
    {U V : LaurentPolyY K} (hU : IsWeightedHomog ρ σ d U) (hV : IsWeightedHomog ρ σ d V)
    (heq : dehomX U = dehomX V) : U = V := by
  have hsub : IsWeightedHomog ρ σ d (U - V) := isWeightedHomog_sub hU hV
  have hd0 : dehomX (U - V) = 0 := by rw [map_sub, heq, sub_self]
  by_contra hne
  have hsupp : (U - V).coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (sub_eq_zero.mp (AddMonoidAlgebra.ext (Finsupp.support_eq_empty.mp hemp)))
  obtain ⟨p, hp⟩ := hsupp
  have hc := coeff_dehomX_of_isWeightedHomog hρ hsub hp
  rw [hd0, Polynomial.coeff_zero] at hc
  exact (Finsupp.mem_support_iff.mp hp) hc.symm

/-- **Dehomogenized Wronskian identity**: applying `dehomX` (`x ↦ 1`) to `[U, V]` for
`(ρ, σ)`-homogeneous `U, V` of weights `d₁, d₂` yields
`ρ · dehomX([U, V]) = d₁ · dehomX(U) · (dehomX V)' - d₂ · (dehomX U)' · dehomX(V)`. -/
theorem dehomX_laurentBracket_of_isWeightedHomog {ρ σ d₁ d₂ : ℤ} {U V : LaurentPolyY K}
    (hU : IsWeightedHomog ρ σ d₁ U) (hV : IsWeightedHomog ρ σ d₂ V) :
    Polynomial.C (ρ : K) * dehomX (laurentBracket U V) =
      Polynomial.C (d₁ : K) * dehomX U * Polynomial.derivative (dehomX V) -
        Polynomial.C (d₂ : K) * Polynomial.derivative (dehomX U) * dehomX V := by
  have h := congrArg dehomX (euler_laurentBracket hU hV)
  simp only [map_mul, map_sub, dehomX_C, dehomX_X, mul_one, dehomX_pderivY] at h
  exact h

end WeightedGrading

/-! ### Cross-product face endpoints (`st_{ρ,σ}`, `en_{ρ,σ}`) and `[GGV1]` Propositions 2.4–2.5 -/

section FaceEndpoints

variable {K : Type*} [Field K]

/-- Proportional (collinear with origin) relation `u ∼ v` on `ℤ × ℤ`, defined by vanishing cross
product `u.1 * v.2 = u.2 * v.1`. -/
def CollinearOrigin (u v : ℤ × ℤ) : Prop :=
  u.1 * v.2 = u.2 * v.1

/-- `IsFaceEndpoints ρ σ P st en` asserts that `st` and `en` are the starting and ending lattice
points of the `(ρ, σ)`-leading face `ℓ_{ρ,σ}(P)`, ordered by `[GGV1]`'s cross product
`(ρ, σ) × (a, b) = ρ b - σ a` (Notation 1.5 and Remark 1.6 of `arXiv:1401.1784`). -/
def IsFaceEndpoints (ρ σ : ℤ) (P : LaurentPolyY K) (st en : ℤ × ℤ) : Prop :=
  ∃ p_st ∈ (leadForm ρ σ P).coeff.support,
    (p_st.1, (p_st.2 : ℤ)) = st ∧
    ∃ p_en ∈ (leadForm ρ σ P).coeff.support,
      (p_en.1, (p_en.2 : ℤ)) = en ∧
      ∀ p ∈ (leadForm ρ σ P).coeff.support,
        cross ρ σ p_st ≤ cross ρ σ p ∧ cross ρ σ p ≤ cross ρ σ p_en

theorem exists_isFaceEndpoints (ρ σ : ℤ) {P : LaurentPolyY K} (hP : P ≠ 0) :
    ∃ st en : ℤ × ℤ, IsFaceEndpoints ρ σ P st en := by
  have hL : leadForm ρ σ P ≠ 0 := leadForm_ne_zero ρ σ hP
  have hne : (leadForm ρ σ P).coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hL (AddMonoidAlgebra.ext (Finsupp.support_eq_empty.mp hemp))
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image (leadForm ρ σ P).coeff.support (cross ρ σ) hne
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image (leadForm ρ σ P).coeff.support (cross ρ σ) hne
  exact ⟨(a.1, (a.2 : ℤ)), (b.1, (b.2 : ℤ)), a, ha, rfl, b, hb, rfl,
    fun p hp => ⟨hamin p hp, hbmax p hp⟩⟩

/-- Uniqueness of `st_{ρ,σ}(P)` and `en_{ρ,σ}(P)` for **all** `(ρ, σ) ≠ (0, 0)` (including
`(0, 1)` and `(1, 0)`). -/
theorem isFaceEndpoints_unique {ρ σ : ℤ} (hρσ : ρ ≠ 0 ∨ σ ≠ 0)
    {P : LaurentPolyY K} {st₁ en₁ st₂ en₂ : ℤ × ℤ}
    (h₁ : IsFaceEndpoints ρ σ P st₁ en₁) (h₂ : IsFaceEndpoints ρ σ P st₂ en₂) :
    st₁ = st₂ ∧ en₁ = en₂ := by
  rcases h₁ with ⟨a₁, ha₁, rfl, b₁, hb₁, rfl, hbound₁⟩
  rcases h₂ with ⟨a₂, ha₂, rfl, b₂, hb₂, rfl, hbound₂⟩
  have hhom := leadForm_isWeightedHomog ρ σ P
  have hca : cross ρ σ a₁ = cross ρ σ a₂ :=
    le_antisymm (hbound₁ a₂ ha₂).1 (hbound₂ a₁ ha₁).1
  have hcb : cross ρ σ b₁ = cross ρ σ b₂ :=
    le_antisymm (hbound₂ b₁ hb₁).2 (hbound₁ b₂ hb₂).2
  have ha_eq : a₁ = a₂ :=
    eq_of_weight_eq_of_cross_eq hρσ ((hhom a₁ ha₁).trans (hhom a₂ ha₂).symm) hca
  have hb_eq : b₁ = b₂ :=
    eq_of_weight_eq_of_cross_eq hρσ ((hhom b₁ hb₁).trans (hhom b₂ hb₂).symm) hcb
  rw [ha_eq, hb_eq]
  exact ⟨rfl, rfl⟩

/-- When `ρ > 0`, `[GGV1]`'s cross-product ordering on any `(ρ, σ)`-face coincides identically
with `y`-exponent (`p.2`) ordering. -/
theorem isFaceEndpoints_iff_yExtremal_of_rho_pos {ρ σ : ℤ} (hρ : 0 < ρ)
    (P : LaurentPolyY K) (st en : ℤ × ℤ) :
    IsFaceEndpoints ρ σ P st en ↔
      ∃ p_st ∈ (leadForm ρ σ P).coeff.support,
        (p_st.1, (p_st.2 : ℤ)) = st ∧
        ∃ p_en ∈ (leadForm ρ σ P).coeff.support,
          (p_en.1, (p_en.2 : ℤ)) = en ∧
          ∀ p ∈ (leadForm ρ σ P).coeff.support,
            p_st.2 ≤ p.2 ∧ p.2 ≤ p_en.2 := by
  have hhom := leadForm_isWeightedHomog ρ σ P
  have hcmp : ∀ {p q : ℤ × ℕ}, p ∈ (leadForm ρ σ P).coeff.support →
      q ∈ (leadForm ρ σ P).coeff.support → (cross ρ σ p ≤ cross ρ σ q ↔ p.2 ≤ q.2) := by
    intro p q hp hq
    have hwp := hhom p hp
    have hwq := hhom q hq
    unfold weight at hwp hwq
    unfold cross
    have hid : ρ * ((ρ * (q.2 : ℤ) - σ * q.1) - (ρ * (p.2 : ℤ) - σ * p.1)) =
        (ρ ^ 2 + σ ^ 2) * ((q.2 : ℤ) - (p.2 : ℤ)) := by
      linear_combination -σ * (hwq.trans hwp.symm)
    have hpos : 0 < ρ ^ 2 + σ ^ 2 := by
      have : 0 < ρ ^ 2 := sq_pos_of_pos hρ
      have : 0 ≤ σ ^ 2 := sq_nonneg σ
      linarith
    constructor
    · intro hle
      have hnonneg : 0 ≤ (ρ ^ 2 + σ ^ 2) * ((q.2 : ℤ) - (p.2 : ℤ)) := by
        rw [← hid]; exact mul_nonneg (le_of_lt hρ) (by linarith)
      have hq2 : (p.2 : ℤ) ≤ (q.2 : ℤ) := by nlinarith
      exact_mod_cast hq2
    · intro hle
      have hq2 : (p.2 : ℤ) ≤ (q.2 : ℤ) := by exact_mod_cast hle
      have hnonneg : 0 ≤ ρ * ((ρ * (q.2 : ℤ) - σ * q.1) - (ρ * (p.2 : ℤ) - σ * p.1)) := by
        rw [hid]; exact mul_nonneg (le_of_lt hpos) (by linarith)
      nlinarith
  constructor
  · rintro ⟨a, ha, rfl, b, hb, rfl, hbnd⟩
    exact ⟨a, ha, rfl, b, hb, rfl, fun p hp =>
      ⟨(hcmp ha hp).mp (hbnd p hp).1, (hcmp hp hb).mp (hbnd p hp).2⟩⟩
  · rintro ⟨a, ha, rfl, b, hb, rfl, hbnd⟩
    exact ⟨a, ha, rfl, b, hb, rfl, fun p hp =>
      ⟨(hcmp ha hp).mpr (hbnd p hp).1, (hcmp hp hb).mpr (hbnd p hp).2⟩⟩

/-- Multiplicativity of `vWeight` and `leadForm` (`[GGV1]`, Remark 1.8): over any field `K`,
for `P ≠ 0` and `Q ≠ 0`, `v_{ρ,σ}(P Q) = v_{ρ,σ}(P) + v_{ρ,σ}(Q)` and
`ℓ_{ρ,σ}(P Q) = ℓ_{ρ,σ}(P) · ℓ_{ρ,σ}(Q)`. -/
theorem vWeight_and_leadForm_mul (ρ σ : ℤ) {P Q : LaurentPolyY K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    vWeight ρ σ (P * Q) = vWeight ρ σ P + vWeight ρ σ Q ∧
      leadForm ρ σ (P * Q) = leadForm ρ σ P * leadForm ρ σ Q := by
  have hprod_ne : leadForm ρ σ P * leadForm ρ σ Q ≠ 0 :=
    mul_ne_zero (leadForm_ne_zero ρ σ hP) (leadForm_ne_zero ρ σ hQ)
  have htop : homogPart ρ σ (vWeight ρ σ P + vWeight ρ σ Q) (P * Q) ≠ 0 := by
    rwa [homogPart_mul_top]
  obtain ⟨_, hv, hlead⟩ :=
    vWeight_eq_of_homogPart_ne_zero (fun r hr => weight_mem_support_mul_le hr) htop
  rw [homogPart_mul_top] at hlead
  exact ⟨hv, hlead⟩

section CharZeroEndpoints

variable [CharZero K]

/-- **`[GGV1]` Proposition 2.4 (`extremosalineados`)**: if `(ρ, σ) ≠ (0, 0)` and
`[ℓ_{ρ,σ}(P), ℓ_{ρ,σ}(Q)] = 0` in characteristic zero, then `st_{ρ,σ}(P) ∼ st_{ρ,σ}(Q)` and
`en_{ρ,σ}(P) ∼ en_{ρ,σ}(Q)`. -/
theorem faceEndpoints_collinear_of_bracket_eq_zero {ρ σ : ℤ} (hρσ : ρ ≠ 0 ∨ σ ≠ 0)
    {P Q : LaurentPolyY K} {stP enP stQ enQ : ℤ × ℤ}
    (hP : IsFaceEndpoints ρ σ P stP enP) (hQ : IsFaceEndpoints ρ σ Q stQ enQ)
    (hbr0 : laurentBracket (leadForm ρ σ P) (leadForm ρ σ Q) = 0) :
    CollinearOrigin stP stQ ∧ CollinearOrigin enP enQ := by
  rcases hP with ⟨aP, haP, rfl, bP, hbP, rfl, hbndP⟩
  rcases hQ with ⟨aQ, haQ, rfl, bQ, hbQ, rfl, hbndQ⟩
  have hhomP := leadForm_isWeightedHomog ρ σ P
  have hhomQ := leadForm_isWeightedHomog ρ σ Q
  let LP := leadForm ρ σ P
  let LQ := leadForm ρ σ Q
  have hbr_sum : laurentBracket LP LQ = ∑ p ∈ LP.coeff.support, ∑ q ∈ LQ.coeff.support,
      laurentBracket (monom p.1 p.2 (LP.coeff p)) (monom q.1 q.2 (LQ.coeff q)) := by
    conv_lhs => rw [eq_sum_support LP, eq_sum_support LQ]
    rw [laurentBracket_sum_left]
    refine Finset.sum_congr rfl fun p _ => laurentBracket_sum_right _ _ _
  have eval_extremal : ∀ (p₀ q₀ : ℤ × ℕ),
      p₀ ∈ LP.coeff.support → q₀ ∈ LQ.coeff.support →
      (∀ p ∈ LP.coeff.support, ∀ q ∈ LQ.coeff.support,
        cross ρ σ p + cross ρ σ q = cross ρ σ p₀ + cross ρ σ q₀ → p = p₀ ∧ q = q₀) →
      p₀.1 * (q₀.2 : ℤ) = (p₀.2 : ℤ) * q₀.1 := by
    intro p₀ q₀ hp₀ hq₀ huniq
    by_contra hne
    have hjnot0 : ¬ (p₀.2 = 0 ∧ q₀.2 = 0) := by
      rintro ⟨hp2, hq2⟩; apply hne; simp [hp2, hq2]
    have hcoeff0 : (laurentBracket LP LQ).coeff (p₀.1 + q₀.1 - 1, p₀.2 + q₀.2 - 1) = 0 := by
      rw [hbr0]; rfl
    rw [hbr_sum, coeff_sum, Finset.sum_eq_single p₀] at hcoeff0
    · rw [coeff_sum, Finset.sum_eq_single q₀] at hcoeff0
      · simp only [laurentBracket_monom, hjnot0, ↓reduceIte, coeff_monom_same] at hcoeff0
        have hdet_ne : ((p₀.1 * (q₀.2 : ℤ) - (p₀.2 : ℤ) * q₀.1 : ℤ) : K) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr hne
        have hcP : LP.coeff p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀
        have hcQ : LQ.coeff q₀ ≠ 0 := Finsupp.mem_support_iff.mp hq₀
        exact mul_ne_zero hdet_ne (mul_ne_zero hcP hcQ) hcoeff0
      · intro q hq hqq₀
        rw [laurentBracket_monom]
        split_ifs with hj0
        · simp
        · have hne_pt : (p₀.1 + q.1 - 1, p₀.2 + q.2 - 1) ≠
              (p₀.1 + q₀.1 - 1, p₀.2 + q₀.2 - 1) := by
            intro heq
            have h1 : p₀.1 + q.1 - 1 = p₀.1 + q₀.1 - 1 := (Prod.mk.inj heq).1
            have h2 : p₀.2 + q.2 - 1 = p₀.2 + q₀.2 - 1 := (Prod.mk.inj heq).2
            have hj12 : 1 ≤ p₀.2 + q.2 := by omega
            have hj12' : 1 ≤ p₀.2 + q₀.2 := by omega
            exact hqq₀ (Prod.ext (by omega) (by omega))
          simp [coeff_monom, hne_pt]
      · intro hn; exact absurd hq₀ hn
    · intro p hp hpp₀
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [laurentBracket_monom]
      split_ifs with hj0
      · simp
      · have hne_pt : (p.1 + q.1 - 1, p.2 + q.2 - 1) ≠
            (p₀.1 + q₀.1 - 1, p₀.2 + q₀.2 - 1) := by
          intro heq
          have h1 : p.1 + q.1 - 1 = p₀.1 + q₀.1 - 1 := (Prod.mk.inj heq).1
          have h2 : p.2 + q.2 - 1 = p₀.2 + q₀.2 - 1 := (Prod.mk.inj heq).2
          have hj12 : 1 ≤ p.2 + q.2 := by omega
          have hj12' : 1 ≤ p₀.2 + q₀.2 := by omega
          have hsum_eq : p + q = p₀ + q₀ :=
            Prod.ext (show p.1 + q.1 = p₀.1 + q₀.1 by omega)
              (show p.2 + q.2 = p₀.2 + q₀.2 by omega)
          have hcr : cross ρ σ p + cross ρ σ q = cross ρ σ p₀ + cross ρ σ q₀ := by
            rw [← cross_add, ← cross_add, hsum_eq]
          exact hpp₀ (huniq p hp q hq hcr).1
        simp [coeff_monom, hne_pt]
    · intro hn; exact absurd hp₀ hn
  refine ⟨eval_extremal aP aQ haP haQ fun p hp q hq hsum => ?_,
    eval_extremal bP bQ hbP hbQ fun p hp q hq hsum => ?_⟩
  · have h1 := (hbndP p hp).1; have h2 := (hbndQ q hq).1
    exact ⟨eq_of_weight_eq_of_cross_eq hρσ ((hhomP p hp).trans (hhomP aP haP).symm) (by linarith),
      eq_of_weight_eq_of_cross_eq hρσ ((hhomQ q hq).trans (hhomQ aQ haQ).symm) (by linarith)⟩
  · have h1 := (hbndP p hp).2; have h2 := (hbndQ q hq).2
    exact ⟨eq_of_weight_eq_of_cross_eq hρσ ((hhomP p hp).trans (hhomP bP hbP).symm) (by linarith),
      eq_of_weight_eq_of_cross_eq hρσ ((hhomQ q hq).trans (hhomQ bQ hbQ).symm) (by linarith)⟩

/-- **`[GGV1]` Proposition 2.5 (`extremosnoalineados`)**: if `(ρ, σ) ≠ (0, 0)` and
`[ℓ_{ρ,σ}(P), ℓ_{ρ,σ}(Q)] = ℓ_{ρ,σ}(R)` with `R ≠ 0`, then:
1. `¬ (st(P) ∼ st(Q)) ↔ (st(P).1 + st(Q).1 - 1, st(P).2 + st(Q).2 - 1) = st(R)`;
2. `¬ (en(P) ∼ en(Q)) ↔ (en(P).1 + en(Q).1 - 1, en(P).2 + en(Q).2 - 1) = en(R)`. -/
theorem faceEndpoints_laurentBracket_iff {ρ σ : ℤ} (hρσ : ρ ≠ 0 ∨ σ ≠ 0)
    {P Q R : LaurentPolyY K} {stP enP stQ enQ stR enR : ℤ × ℤ}
    (hP : IsFaceEndpoints ρ σ P stP enP)
    (hQ : IsFaceEndpoints ρ σ Q stQ enQ)
    (hR : IsFaceEndpoints ρ σ R stR enR)
    (hbr : laurentBracket (leadForm ρ σ P) (leadForm ρ σ Q) = leadForm ρ σ R) :
    (¬ CollinearOrigin stP stQ ↔ (stP.1 + stQ.1 - 1, stP.2 + stQ.2 - 1) = stR) ∧
      (¬ CollinearOrigin enP enQ ↔ (enP.1 + enQ.1 - 1, enP.2 + enQ.2 - 1) = enR) := by
  rcases hP with ⟨aP, haP, rfl, bP, hbP, rfl, hbndP⟩
  rcases hQ with ⟨aQ, haQ, rfl, bQ, hbQ, rfl, hbndQ⟩
  rcases hR with ⟨aR, haR, rfl, bR, hbR, rfl, hbndR⟩
  have hhomP := leadForm_isWeightedHomog ρ σ P
  have hhomQ := leadForm_isWeightedHomog ρ σ Q
  have hhomR := leadForm_isWeightedHomog ρ σ R
  let LP := leadForm ρ σ P
  let LQ := leadForm ρ σ Q
  let LR := leadForm ρ σ R
  have hbr_sum : laurentBracket LP LQ = ∑ p ∈ LP.coeff.support, ∑ q ∈ LQ.coeff.support,
      laurentBracket (monom p.1 p.2 (LP.coeff p)) (monom q.1 q.2 (LQ.coeff q)) := by
    conv_lhs => rw [eq_sum_support LP, eq_sum_support LQ]
    rw [laurentBracket_sum_left]
    refine Finset.sum_congr rfl fun p _ => laurentBracket_sum_right _ _ _
  have hcr_shift : ∀ (p q r : ℤ × ℕ), 1 ≤ p.2 + q.2 →
      (p.1 + q.1 - 1, p.2 + q.2 - 1) = r →
      cross ρ σ r = cross ρ σ p + cross ρ σ q - (ρ - σ) := by
    intro p q r hj heq
    subst heq
    unfold cross
    have hjcast : ((p.2 + q.2 - 1 : ℕ) : ℤ) = (p.2 : ℤ) + (q.2 : ℤ) - 1 := by omega
    dsimp only; rw [hjcast]; ring
  constructor
  · constructor
    · intro hnot
      unfold CollinearOrigin at hnot
      dsimp only at hnot ⊢
      have hjnot0 : ¬ (aP.2 = 0 ∧ aQ.2 = 0) := by
        rintro ⟨hp2, hq2⟩; apply hnot; simp [hp2, hq2]
      have hjpos : 1 ≤ aP.2 + aQ.2 := by omega
      let r₀ : ℤ × ℕ := (aP.1 + aQ.1 - 1, aP.2 + aQ.2 - 1)
      have hr₀_mem : r₀ ∈ LR.coeff.support := by
        apply Finsupp.mem_support_iff.mpr
        change (leadForm ρ σ R).coeff r₀ ≠ 0
        rw [← hbr, hbr_sum, coeff_sum, Finset.sum_eq_single aP]
        · rw [coeff_sum, Finset.sum_eq_single aQ]
          · simp only [laurentBracket_monom, hjnot0, ↓reduceIte, r₀, coeff_monom_same]
            have hdet : ((aP.1 * (aQ.2 : ℤ) - (aP.2 : ℤ) * aQ.1 : ℤ) : K) ≠ 0 := by
              exact_mod_cast sub_ne_zero.mpr hnot
            exact mul_ne_zero hdet
              (mul_ne_zero (Finsupp.mem_support_iff.mp haP) (Finsupp.mem_support_iff.mp haQ))
          · intro q hq hqaQ
            rw [laurentBracket_monom]
            split_ifs with hj0
            · simp
            · have hne_pt : (aP.1 + q.1 - 1, aP.2 + q.2 - 1) ≠ r₀ := by
                intro heq
                have h1 : aP.1 + q.1 - 1 = aP.1 + aQ.1 - 1 := (Prod.mk.inj heq).1
                have h2 : aP.2 + q.2 - 1 = aP.2 + aQ.2 - 1 := (Prod.mk.inj heq).2
                have hj12 : 1 ≤ aP.2 + q.2 := by omega
                exact hqaQ (Prod.ext (by omega) (by omega))
              simp [coeff_monom, hne_pt]
          · intro hn; exact absurd haQ hn
        · intro p hp hpaP
          rw [coeff_sum]
          refine Finset.sum_eq_zero fun q hq => ?_
          rw [laurentBracket_monom]
          split_ifs with hj0
          · simp
          · have hne_pt : (p.1 + q.1 - 1, p.2 + q.2 - 1) ≠ r₀ := by
              intro heq
              have h1 : p.1 + q.1 - 1 = aP.1 + aQ.1 - 1 := (Prod.mk.inj heq).1
              have h2 : p.2 + q.2 - 1 = aP.2 + aQ.2 - 1 := (Prod.mk.inj heq).2
              have hj12 : 1 ≤ p.2 + q.2 := by omega
              have hsum_eq : p + q = aP + aQ :=
                Prod.ext (show p.1 + q.1 = aP.1 + aQ.1 by omega)
                  (show p.2 + q.2 = aP.2 + aQ.2 by omega)
              have hcr : cross ρ σ p + cross ρ σ q = cross ρ σ aP + cross ρ σ aQ := by
                rw [← cross_add, ← cross_add, hsum_eq]
              have h1' := (hbndP p hp).1; have h2' := (hbndQ q hq).1
              exact hpaP (eq_of_weight_eq_of_cross_eq hρσ
                ((hhomP p hp).trans (hhomP aP haP).symm) (by linarith))
            simp [coeff_monom, hne_pt]
        · intro hn; exact absurd haP hn
      have haR_mem : aR ∈ (laurentBracket LP LQ).coeff.support := by rwa [hbr]
      obtain ⟨p, hp, q, hq, hjpq, hpqr, -⟩ := exists_pair_of_mem_support_laurentBracket haR_mem
      have hcr_le : cross ρ σ r₀ ≤ cross ρ σ aR := by
        rw [hcr_shift aP aQ r₀ hjpos rfl, hcr_shift p q aR hjpq hpqr]
        have h1 := (hbndP p hp).1; have h2 := (hbndQ q hq).1
        linarith
      have hcr_eq : cross ρ σ r₀ = cross ρ σ aR := le_antisymm hcr_le (hbndR r₀ hr₀_mem).1
      have hr_eq : r₀ = aR :=
        eq_of_weight_eq_of_cross_eq hρσ ((hhomR r₀ hr₀_mem).trans (hhomR aR haR).symm) hcr_eq
      have hfst : aP.1 + aQ.1 - 1 = aR.1 := congrArg Prod.fst hr_eq
      have hsnd : aP.2 + aQ.2 - 1 = aR.2 := congrArg Prod.snd hr_eq
      ext
      · exact hfst
      · dsimp; omega
    · intro heq hcol
      unfold CollinearOrigin at hcol
      dsimp only at heq hcol
      have haR_mem : aR ∈ (laurentBracket LP LQ).coeff.support := by rwa [hbr]
      obtain ⟨p, hp, q, hq, hjpq, hpqr, hterm_ne⟩ :=
        exists_pair_of_mem_support_laurentBracket haR_mem
      have hp1 : p.1 + q.1 - 1 = aP.1 + aQ.1 - 1 := by
        have := (Prod.mk.inj heq).1; have := (Prod.mk.inj hpqr).1; omega
      have hp2 : (p.2 : ℤ) + (q.2 : ℤ) - 1 = (aP.2 : ℤ) + (aQ.2 : ℤ) - 1 := by
        have hA := (Prod.mk.inj heq).2
        have hB := (Prod.mk.inj hpqr).2
        have hjcast : ((p.2 + q.2 - 1 : ℕ) : ℤ) = (p.2 : ℤ) + (q.2 : ℤ) - 1 := by omega
        omega
      have hsum_eq : p + q = aP + aQ :=
        Prod.ext (show p.1 + q.1 = aP.1 + aQ.1 by omega)
          (show p.2 + q.2 = aP.2 + aQ.2 by omega)
      have hcr : cross ρ σ p + cross ρ σ q = cross ρ σ aP + cross ρ σ aQ := by
        rw [← cross_add, ← cross_add, hsum_eq]
      have h1 := (hbndP p hp).1; have h2 := (hbndQ q hq).1
      have hpeq : p = aP :=
        eq_of_weight_eq_of_cross_eq hρσ ((hhomP p hp).trans (hhomP aP haP).symm) (by linarith)
      have hqeq : q = aQ :=
        eq_of_weight_eq_of_cross_eq hρσ ((hhomQ q hq).trans (hhomQ aQ haQ).symm) (by linarith)
      subst hpeq hqeq
      apply hterm_ne
      have hz : (p.1 * (q.2 : ℤ) - (p.2 : ℤ) * q.1 : ℤ) = 0 := sub_eq_zero.mpr hcol
      simp [hz]
  · constructor
    · intro hnot
      unfold CollinearOrigin at hnot
      dsimp only at hnot ⊢
      have hjnot0 : ¬ (bP.2 = 0 ∧ bQ.2 = 0) := by
        rintro ⟨hp2, hq2⟩; apply hnot; simp [hp2, hq2]
      have hjpos : 1 ≤ bP.2 + bQ.2 := by omega
      let r₀ : ℤ × ℕ := (bP.1 + bQ.1 - 1, bP.2 + bQ.2 - 1)
      have hr₀_mem : r₀ ∈ LR.coeff.support := by
        apply Finsupp.mem_support_iff.mpr
        change (leadForm ρ σ R).coeff r₀ ≠ 0
        rw [← hbr, hbr_sum, coeff_sum, Finset.sum_eq_single bP]
        · rw [coeff_sum, Finset.sum_eq_single bQ]
          · simp only [laurentBracket_monom, hjnot0, ↓reduceIte, r₀, coeff_monom_same]
            have hdet : ((bP.1 * (bQ.2 : ℤ) - (bP.2 : ℤ) * bQ.1 : ℤ) : K) ≠ 0 := by
              exact_mod_cast sub_ne_zero.mpr hnot
            exact mul_ne_zero hdet
              (mul_ne_zero (Finsupp.mem_support_iff.mp hbP) (Finsupp.mem_support_iff.mp hbQ))
          · intro q hq hqbQ
            rw [laurentBracket_monom]
            split_ifs with hj0
            · simp
            · have hne_pt : (bP.1 + q.1 - 1, bP.2 + q.2 - 1) ≠ r₀ := by
                intro heq
                have h1 : bP.1 + q.1 - 1 = bP.1 + bQ.1 - 1 := (Prod.mk.inj heq).1
                have h2 : bP.2 + q.2 - 1 = bP.2 + bQ.2 - 1 := (Prod.mk.inj heq).2
                have hj12 : 1 ≤ bP.2 + q.2 := by omega
                exact hqbQ (Prod.ext (by omega) (by omega))
              simp [coeff_monom, hne_pt]
          · intro hn; exact absurd hbQ hn
        · intro p hp hpbP
          rw [coeff_sum]
          refine Finset.sum_eq_zero fun q hq => ?_
          rw [laurentBracket_monom]
          split_ifs with hj0
          · simp
          · have hne_pt : (p.1 + q.1 - 1, p.2 + q.2 - 1) ≠ r₀ := by
              intro heq
              have h1 : p.1 + q.1 - 1 = bP.1 + bQ.1 - 1 := (Prod.mk.inj heq).1
              have h2 : p.2 + q.2 - 1 = bP.2 + bQ.2 - 1 := (Prod.mk.inj heq).2
              have hj12 : 1 ≤ p.2 + q.2 := by omega
              have hsum_eq : p + q = bP + bQ :=
                Prod.ext (show p.1 + q.1 = bP.1 + bQ.1 by omega)
                  (show p.2 + q.2 = bP.2 + bQ.2 by omega)
              have hcr : cross ρ σ p + cross ρ σ q = cross ρ σ bP + cross ρ σ bQ := by
                rw [← cross_add, ← cross_add, hsum_eq]
              have h1' := (hbndP p hp).2; have h2' := (hbndQ q hq).2
              exact hpbP (eq_of_weight_eq_of_cross_eq hρσ
                ((hhomP p hp).trans (hhomP bP hbP).symm) (by linarith))
            simp [coeff_monom, hne_pt]
        · intro hn; exact absurd hbP hn
      have hbR_mem : bR ∈ (laurentBracket LP LQ).coeff.support := by rwa [hbr]
      obtain ⟨p, hp, q, hq, hjpq, hpqr, -⟩ := exists_pair_of_mem_support_laurentBracket hbR_mem
      have hcr_ge : cross ρ σ bR ≤ cross ρ σ r₀ := by
        rw [hcr_shift bP bQ r₀ hjpos rfl, hcr_shift p q bR hjpq hpqr]
        have h1 := (hbndP p hp).2; have h2 := (hbndQ q hq).2
        linarith
      have hcr_eq : cross ρ σ r₀ = cross ρ σ bR := le_antisymm (hbndR r₀ hr₀_mem).2 hcr_ge
      have hr_eq : r₀ = bR :=
        eq_of_weight_eq_of_cross_eq hρσ ((hhomR r₀ hr₀_mem).trans (hhomR bR hbR).symm) hcr_eq
      have hfst : bP.1 + bQ.1 - 1 = bR.1 := congrArg Prod.fst hr_eq
      have hsnd : bP.2 + bQ.2 - 1 = bR.2 := congrArg Prod.snd hr_eq
      ext
      · exact hfst
      · dsimp; omega
    · intro heq hcol
      unfold CollinearOrigin at hcol
      dsimp only at heq hcol
      have hbR_mem : bR ∈ (laurentBracket LP LQ).coeff.support := by rwa [hbr]
      obtain ⟨p, hp, q, hq, hjpq, hpqr, hterm_ne⟩ :=
        exists_pair_of_mem_support_laurentBracket hbR_mem
      have hp1 : p.1 + q.1 - 1 = bP.1 + bQ.1 - 1 := by
        have := (Prod.mk.inj heq).1; have := (Prod.mk.inj hpqr).1; omega
      have hp2 : (p.2 : ℤ) + (q.2 : ℤ) - 1 = (bP.2 : ℤ) + (bQ.2 : ℤ) - 1 := by
        have hA := (Prod.mk.inj heq).2
        have hB := (Prod.mk.inj hpqr).2
        have hjcast : ((p.2 + q.2 - 1 : ℕ) : ℤ) = (p.2 : ℤ) + (q.2 : ℤ) - 1 := by omega
        omega
      have hsum_eq : p + q = bP + bQ :=
        Prod.ext (show p.1 + q.1 = bP.1 + bQ.1 by omega)
          (show p.2 + q.2 = bP.2 + bQ.2 by omega)
      have hcr : cross ρ σ p + cross ρ σ q = cross ρ σ bP + cross ρ σ bQ := by
        rw [← cross_add, ← cross_add, hsum_eq]
      have h1 := (hbndP p hp).2; have h2 := (hbndQ q hq).2
      have hpeq : p = bP :=
        eq_of_weight_eq_of_cross_eq hρσ ((hhomP p hp).trans (hhomP bP hbP).symm) (by linarith)
      have hqeq : q = bQ :=
        eq_of_weight_eq_of_cross_eq hρσ ((hhomQ q hq).trans (hhomQ bQ hbQ).symm) (by linarith)
      subst hpeq hqeq
      apply hterm_ne
      have hz : (p.1 * (q.2 : ℤ) - (p.2 : ℤ) * q.1 : ℤ) = 0 := sub_eq_zero.mpr hcol
      simp [hz]

/-- **`[GGV1]` Remark 2.5 (`F no es monomio`)**: if `(ρ, σ) ≠ (0, 0)` with `ρ + σ ≠ 0`, `F` and `R`
are nonzero `(ρ, σ)`-homogeneous elements of `LaurentPolyY K` satisfying `[F, R] = R`, and `R` is
not a monomial (`st(R) ≠ en(R)`), then `F` is not a monomial (`st(F) ≠ en(F)`). -/
theorem not_monomial_of_laurentBracket_eq_right {ρ σ dF dR : ℤ} (hρσ : ρ ≠ 0 ∨ σ ≠ 0)
    (hsum : ρ + σ ≠ 0) {F R : LaurentPolyY K}
    (hF : IsWeightedHomog ρ σ dF F) (hR : IsWeightedHomog ρ σ dR R)
    (hFR : laurentBracket F R = R)
    {stF enF stR enR : ℤ × ℤ}
    (hendF : IsFaceEndpoints ρ σ F stF enF)
    (hendR : IsFaceEndpoints ρ σ R stR enR)
    (hR_nonmon : stR ≠ enR) :
    stF ≠ enF := by
  intro hFmon
  have hLF : leadForm ρ σ F = F := leadForm_eq_self_of_isWeightedHomog hF
  have hLR : leadForm ρ σ R = R := leadForm_eq_self_of_isWeightedHomog hR
  rcases hendF with ⟨aF, haF, hstF, bF, hbF, henF, hbndF⟩
  rcases hendR with ⟨aR, haR, hstR, bR, hbR, henR, hbndR⟩
  rw [hLF] at haF hbF hbndF
  rw [hLR] at haR hbR hbndR
  have habF : aF = bF := by
    have heq : (aF.1, (aF.2 : ℤ)) = (bF.1, (bF.2 : ℤ)) := hstF.trans (hFmon.trans henF.symm)
    exact Prod.ext (Prod.mk.inj heq).1 (Int.ofNat.inj (Prod.mk.inj heq).2)
  have huniqF : ∀ p ∈ F.coeff.support, p = aF := by
    intro p hp
    have h1 := (hbndF p hp).1
    have h2 := (hbndF p hp).2
    rw [← habF] at h2
    exact eq_of_weight_eq_of_cross_eq hρσ ((hF p hp).trans (hF aF haF).symm) (by linarith)
  have haR_br : aR ∈ (laurentBracket F R).coeff.support := by rwa [hFR]
  obtain ⟨p₁, hp₁, q₁, hq₁, hj₁, heq₁, -⟩ := exists_pair_of_mem_support_laurentBracket haR_br
  rw [huniqF p₁ hp₁] at hj₁ heq₁
  have hbR_br : bR ∈ (laurentBracket F R).coeff.support := by rwa [hFR]
  obtain ⟨p₂, hp₂, q₂, hq₂, hj₂, heq₂, -⟩ := exists_pair_of_mem_support_laurentBracket hbR_br
  rw [huniqF p₂ hp₂] at hj₂ heq₂
  have hwF_eq : weight ρ σ aF = weight ρ σ (1, 1) := by
    have hwaR := hR aR haR; have hwq₁ := hR q₁ hq₁
    rw [← heq₁] at hwaR
    unfold weight at hwaR hwq₁ ⊢
    have hjcast : ((aF.2 + q₁.2 - 1 : ℕ) : ℤ) = (aF.2 : ℤ) + (q₁.2 : ℤ) - 1 := by omega
    dsimp only at hwaR ⊢; rw [hjcast] at hwaR; push_cast; linarith
  have hcrF_eq : cross ρ σ aF = cross ρ σ (1, 1) := by
    have hle₁ := (hbndR q₁ hq₁).1
    have hle₂ := (hbndR q₂ hq₂).2
    have hc₁ : cross ρ σ aR = cross ρ σ aF + cross ρ σ q₁ - (ρ - σ) := by
      rw [← heq₁]; unfold cross
      have hjcast : ((aF.2 + q₁.2 - 1 : ℕ) : ℤ) = (aF.2 : ℤ) + (q₁.2 : ℤ) - 1 := by omega
      dsimp only; rw [hjcast]; ring
    have hc₂ : cross ρ σ bR = cross ρ σ aF + cross ρ σ q₂ - (ρ - σ) := by
      rw [← heq₂]; unfold cross
      have hjcast : ((aF.2 + q₂.2 - 1 : ℕ) : ℤ) = (aF.2 : ℤ) + (q₂.2 : ℤ) - 1 := by omega
      dsimp only; rw [hjcast]; ring
    unfold cross at hc₁ hc₂ hle₁ hle₂ ⊢
    dsimp only; push_cast; linarith
  have haF11 : aF = (1, 1) := eq_of_weight_eq_of_cross_eq hρσ hwF_eq hcrF_eq
  have hF_single : F = monom 1 1 (F.coeff (1, 1)) := by
    conv_lhs => rw [eq_sum_support F]
    rw [Finset.sum_eq_single aF]
    · rw [haF11]
    · intro p hp hpa; exact absurd (huniqF p hp) hpa
    · intro hn; exact absurd haF hn
  have heigen : ∀ r ∈ R.coeff.support,
      (((r.2 : ℤ) - r.1 : ℤ) : K) * F.coeff (1, 1) = 1 := by
    intro r hr
    have hrc : R.coeff r ≠ 0 := Finsupp.mem_support_iff.mp hr
    have heval : (laurentBracket F R).coeff r = R.coeff r := by rw [hFR]
    rw [hF_single] at heval
    conv_lhs at heval => rw [eq_sum_support R]
    rw [laurentBracket_sum_right, coeff_sum, Finset.sum_eq_single r] at heval
    · have hj11 : ¬ ((1 : ℕ) = 0 ∧ r.2 = 0) := by simp
      simp only [laurentBracket_monom, hj11, ↓reduceIte] at heval
      have hr_id : ((1 : ℤ) + r.1 - 1, 1 + r.2 - 1) = r :=
        Prod.ext (by omega) (by omega)
      simp only [coeff_monom, hr_id, ↓reduceIte] at heval
      have hmul_eq : ((((r.2 : ℤ) - r.1 : ℤ) : K) * F.coeff (1, 1)) * R.coeff r =
          1 * R.coeff r := by
        push_cast at heval ⊢
        linear_combination heval
      exact mul_right_cancel₀ hrc hmul_eq
    · intro q hq hqr
      have hj11 : ¬ ((1 : ℕ) = 0 ∧ q.2 = 0) := by simp
      simp only [laurentBracket_monom, hj11, ↓reduceIte]
      have hne_pt : ((1 : ℤ) + q.1 - 1, 1 + q.2 - 1) ≠ r := by
        intro heq; apply hqr
        exact Prod.ext (by have := (Prod.mk.inj heq).1; omega)
          (by have := (Prod.mk.inj heq).2; omega)
      rw [coeff_monom]
      simp only [hne_pt, ↓reduceIte]
    · intro hn; exact absurd hr hn
  have hdiff_eq : (aR.2 : ℤ) - aR.1 = (bR.2 : ℤ) - bR.1 := by
    have hA := heigen aR haR
    have hB := heigen bR hbR
    have hFne : F.coeff (1, 1) ≠ 0 := by rw [← haF11]; exact Finsupp.mem_support_iff.mp haF
    have hK : (((aR.2 : ℤ) - aR.1 : ℤ) : K) = (((bR.2 : ℤ) - bR.1 : ℤ) : K) :=
      mul_right_cancel₀ hFne (hA.trans hB.symm)
    exact_mod_cast hK
  have hw_eq : ρ * aR.1 + σ * (aR.2 : ℤ) = ρ * bR.1 + σ * (bR.2 : ℤ) :=
    (hR aR haR).trans (hR bR hbR).symm
  have hlin : (ρ + σ) * (aR.1 - bR.1) = 0 := by
    linear_combination hw_eq - σ * hdiff_eq
  have haR1 : aR.1 = bR.1 := by
    have := (mul_eq_zero.mp hlin).resolve_left hsum
    omega
  have haR2 : aR.2 = bR.2 := by omega
  apply hR_nonmon
  rw [← hstR, ← henR, Prod.ext haR1 haR2]

end CharZeroEndpoints

end FaceEndpoints

end LaurentPolyY
end TruthMines.JacobianConjecture
