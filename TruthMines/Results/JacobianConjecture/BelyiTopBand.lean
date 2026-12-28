module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TruthMines.Results.JacobianConjecture.QuinticFieldArithmetic
public import TruthMines.Results.JacobianConjecture.BelyiMacaulayCertificates


/-!
# Davenport-Extremal Belyi Classification of the Top Darboux Band (`w = 4`)

Over any field `K` of characteristic zero, if univariate polynomials `C, G ∈ K[z]` with
`deg C = 7`, `deg G ≤ 10`, and a nonzero scalar `κ ∈ K` satisfy the top-band Wronskian identity

`C(z) G(z) + 2 z C(z) G'(z) - 3 z C'(z) G(z) = κ`,

then:
1. `deg G = 10` (`G.coeff 10 ≠ 0`), and `H̃(z) = c_7^3 z G(z)^2 - g_{10}^2 C(z)^3` has exact
   degree `4` (`21 = 11 + 7 + 4 - 1`, a Davenport-extremal polynomial Belyi relation),
2. the cubic coefficient `B_3` of the monic normalization `Ĥ(z)` is nonzero,
3. Macaulay elimination and field isomorphism construct a root `w ∈ K` of the irreducible quintic
   `w^5 - w^4 + 3 w^3 + 3 w^2 + 26 = 0` and a nonzero coordinate scale `γ ∈ K` such that
   `(C(γ z), G(γ z))` coincides up to leading scalar factors with the universal monic integral pair
   `(certCs, certGs) ∈ (ℤ[w])[z]^2`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConjecture

section ScaleAndDegreeHelpers

variable {R : Type*} [CommRing R]

/-- Coordinate rescaling homomorphism `P(z) ↦ P(s z)` on `Polynomial R`. -/
noncomputable def scaleZ (s : R) : Polynomial R →+* Polynomial R :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C s * Polynomial.X)

@[simp]
theorem scaleZ_C (s c : R) : scaleZ s (Polynomial.C c) = Polynomial.C c := by
  simp [scaleZ]

@[simp]
theorem scaleZ_X (s : R) : scaleZ s Polynomial.X = Polynomial.C s * Polynomial.X := by
  simp [scaleZ]

theorem coeff_scaleZ (s : R) (P : Polynomial R) (k : ℕ) :
    (scaleZ s P).coeff k = s ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]
      ring
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, scaleZ_C, scaleZ_X, mul_pow,
        ← mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_mul]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hkn
      · subst hkn; ring
      · ring

theorem natDegree_scaleZ_le (s : R) {P : Polynomial R} {d : ℕ} (hP : P.natDegree ≤ d) :
    (scaleZ s P).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_scaleZ, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hm), mul_zero]

theorem scaleZ_comp (s₁ s₂ : R) (P : Polynomial R) :
    scaleZ s₁ (scaleZ s₂ P) = scaleZ (s₁ * s₂) P := by
  refine Polynomial.ext fun k => ?_
  simp only [coeff_scaleZ, mul_pow]
  ring

theorem scaleZ_one (P : Polynomial R) : scaleZ (1 : R) P = P := by
  refine Polynomial.ext fun k => ?_
  simp [coeff_scaleZ]

theorem derivative_scaleZ (s : R) (P : Polynomial R) :
    Polynomial.derivative (scaleZ s P) = Polynomial.C s * scaleZ s (Polynomial.derivative P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, hp, hq]
      ring
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      cases n with
      | zero => simp
      | succ k =>
          have hd : Polynomial.derivative (Polynomial.C a * Polynomial.X ^ (k + 1)) =
              Polynomial.C a * Polynomial.C ((k + 1 : ℕ) : R) * Polynomial.X ^ k := by
            rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
              Polynomial.derivative_X_pow]
            simp [mul_assoc]
          have hds :
              Polynomial.derivative (Polynomial.C a * (Polynomial.C s * Polynomial.X) ^ (k + 1)) =
                Polynomial.C s * Polynomial.C a * Polynomial.C ((k + 1 : ℕ) : R) *
                  (Polynomial.C s * Polynomial.X) ^ k := by
            rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
              Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
              Polynomial.derivative_X_pow]
            simp only [Nat.add_sub_cancel]
            rw [Polynomial.C_mul, pow_succ, mul_pow, ← Polynomial.C_pow, Polynomial.C_mul]
            ring
          simp only [map_mul, map_pow, scaleZ_C, scaleZ_X]
          rw [hd]
          simp only [map_mul, map_pow, scaleZ_C, scaleZ_X]
          rw [hds]
          ring

theorem X_mul_derivative_scaleZ (s : R) (P : Polynomial R) :
    Polynomial.X * Polynomial.derivative (scaleZ s P) =
      scaleZ s (Polynomial.X * Polynomial.derivative P) := by
  rw [derivative_scaleZ, map_mul, scaleZ_X]
  ring

theorem coeff_mul_top {A B : Polynomial R} {m n : ℕ}
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ n) :
    (A * B).coeff (m + n) = A.coeff m * B.coeff n := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (m, n)]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    by_cases him : m < p.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA him), zero_mul]
    · have hjn : n < p.2 := by
        have hpair : p.1 ≠ m ∨ p.2 ≠ n := by
          by_contra hnot
          push Not at hnot
          apply hne
          ext
          · exact hnot.1
          · exact hnot.2
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hjn), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_antidiagonal]

theorem natDegree_derivative_le_of_le {A : Polynomial R} {m : ℕ}
    (hA : A.natDegree ≤ m) :
    (Polynomial.derivative A).natDegree ≤ m - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [Polynomial.coeff_derivative]
  have hlt : A.natDegree < k + 1 := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]

theorem coeff_X_mul_succ (A : Polynomial R) (k : ℕ) :
    (Polynomial.X * A).coeff (k + 1) = A.coeff k := by
  simp

end ScaleAndDegreeHelpers


section ListPolyDegreeAndEvalHelpers

theorem ZPolyZ_coeff_eq_nil_of_length_le :
    ∀ (p : ZPolyZ) (m : Nat), p.length ≤ m → ZPolyZ.coeff m p = []
  | [], m, _ => by cases m <;> rfl
  | _ :: _, 0, h => by simp at h
  | _ :: cs, m + 1, h => ZPolyZ_coeff_eq_nil_of_length_le cs m (by simpa using h)

theorem ZPolyZ_natDegree_toPoly_le {R : Type*} [CommRing R] (b2 b1 b0 : R)
    {p : ZPolyZ} {d : Nat} (hp : p.length ≤ d + 1) :
    (ZPolyZ.toPoly b2 b1 b0 p).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [ZPolyZ.coeff_toPoly, ZPolyZ_coeff_eq_nil_of_length_le p m (by omega), ZPoly3.eval_nil]

theorem QwPoly_coeff_eq_zero_of_length_le :
    ∀ (p : QwPoly) (m : Nat), p.length ≤ m → QwPoly.coeff m p = Qw.zero
  | [], m, _ => by cases m <;> rfl
  | _ :: _, 0, h => by simp at h
  | _ :: cs, m + 1, h => QwPoly_coeff_eq_zero_of_length_le cs m (by simpa using h)

theorem QwPoly_natDegree_toPoly_le {R : Type*} [CommRing R] (w : R)
    {p : QwPoly} {d : Nat} (hp : p.length ≤ d + 1) :
    (QwPoly.toPoly w p).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [QwPoly.coeff_toPoly, QwPoly_coeff_eq_zero_of_length_le p m (by omega), Qw.eval_zero]

theorem ZPoly_eval_zpolyPow {R : Type*} [CommRing R] (x : R) (p : ZPoly) :
    ∀ k : Nat, ZPoly.eval x (zpolyPow p k) = (ZPoly.eval x p) ^ k
  | 0 => by simp [zpolyPow]
  | k + 1 => by rw [zpolyPow, ZPoly.eval_mul, ZPoly_eval_zpolyPow x p k, pow_succ]

theorem ZPoly_eval_deg4 {R : Type*} [CommRing R] (x : R) {p : ZPoly} (hp : p.length ≤ 5) :
    ZPoly.eval x p =
      ((p.getD 0 0 : Int) : R) + ((p.getD 1 0 : Int) : R) * x +
        ((p.getD 2 0 : Int) : R) * x ^ 2 + ((p.getD 3 0 : Int) : R) * x ^ 3 +
        ((p.getD 4 0 : Int) : R) * x ^ 4 := by
  rcases p with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, rest⟩⟩⟩⟩⟩
  · simp [List.getD]
  · simp [List.getD]
  · simp [List.getD]; ring
  · simp [List.getD]; ring
  · simp [List.getD]; ring
  · cases rest with
    | nil => simp [List.getD]; ring
    | cons _ _ => simp at hp; omega

theorem Qw_eval_evalZPolyDeg4InQw {R : Type*} [CommRing R] {w b2 : R} {den : Int} {x : Qw}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0)
    (hx : Qw.eval w x = (den : R) * b2) {p : ZPoly} (hp : p.length ≤ 5) :
    Qw.eval w (evalZPolyDeg4InQw den x p) = (den : R) ^ 4 * ZPoly.eval b2 p := by
  unfold evalZPolyDeg4InQw
  simp only [Qw.eval_add, Qw.eval_smul, Qw.eval_ofInt, Qw.eval_pow hw, hx, Int.cast_mul,
    Int.cast_pow, Int.cast_one]
  rw [ZPoly_eval_deg4 b2 hp]
  ring

theorem ZPoly3_eval_dotZ_eq_zero {R : Type*} [CommRing R] (b2 b1 b0 : R) :
    ∀ (vs : List ZPoly) (ps : List ZPoly3),
      (∀ p ∈ ps, ZPoly3.eval b2 b1 b0 p = 0) →
        ZPoly3.eval b2 b1 b0 (ZPoly3.dotZ vs ps) = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | v :: vs, p :: ps, hps => by
      simp only [ZPoly3.dotZ, ZPoly3.eval_add, ZPoly3.eval_smulZ]
      rw [hps p (List.mem_cons_self ..), mul_zero, zero_add]
      exact ZPoly3_eval_dotZ_eq_zero b2 b1 b0 vs ps (fun q hq => hps q (List.mem_cons_of_mem _ hq))

end ListPolyDegreeAndEvalHelpers

section MonicDegreeSevenUniqueness

/-- Linear differential Belyi operator `L_H(M) = M H' - 3 M' H`. -/
noncomputable def belyiLinOp {R : Type*} [CommRing R] (H M : Polynomial R) : Polynomial R :=
  M * Polynomial.derivative H - 3 * Polynomial.derivative M * H

/-- Davenport-extremal Belyi discrepancy `Δ_H(M) = z L_H(M)^2 - 289 M^3`. -/
noncomputable def belyiDiscrepancy {R : Type*} [CommRing R] (H M : Polynomial R) : Polynomial R :=
  Polynomial.X * (belyiLinOp H M) ^ 2 - 289 * M ^ 3

theorem natDegree_mul_le_of_le {R : Type*} [CommRing R] {A B : Polynomial R} {m n : ℕ}
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ n) :
    (A * B).natDegree ≤ m + n :=
  (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hA hB)

theorem natDegree_sub_le_of_le {R : Type*} [CommRing R] {A B : Polynomial R} {m : ℕ}
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m) :
    (A - B).natDegree ≤ m :=
  (Polynomial.natDegree_sub_le A B).trans (max_le hA hB)

theorem natDegree_add_le_of_le {R : Type*} [CommRing R] {A B : Polynomial R} {m : ℕ}
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m) :
    (A + B).natDegree ≤ m :=
  (Polynomial.natDegree_add_le A B).trans (max_le hA hB)

theorem natDegree_C_mul_le_of_le {R : Type*} [CommRing R] (c : R) {A : Polynomial R} {m : ℕ}
    (hA : A.natDegree ≤ m) :
    (Polynomial.C c * A).natDegree ≤ m :=
  (Polynomial.natDegree_C_mul_le c A).trans hA

theorem natDegree_ofNat_mul_le_of_le {R : Type*} [CommRing R] (n : ℕ) {A : Polynomial R} {m : ℕ}
    (hA : A.natDegree ≤ m) :
    ((n : Polynomial R) * A).natDegree ≤ m := by
  rw [← Polynomial.C_eq_natCast]
  exact natDegree_C_mul_le_of_le (n : R) hA

private theorem belyiLinOp_deg_and_top {K : Type*} [Field K] [CharZero K]
    {H D : Polynomial K} {d : ℕ}
    (hH_deg : H.natDegree ≤ 4) (hH_top : H.coeff 4 = 1) (hD_deg : D.natDegree ≤ d) :
    (belyiLinOp H D).natDegree ≤ d + 3 ∧
      (belyiLinOp H D).coeff (d + 3) = (4 - 3 * (d : K)) * D.coeff d := by
  have hHp_deg : (Polynomial.derivative H).natDegree ≤ 3 :=
    natDegree_derivative_le_of_le hH_deg
  have hHp_top : (Polynomial.derivative H).coeff 3 = 4 := by
    rw [Polynomial.coeff_derivative, hH_top]
    norm_num
  cases d with
  | zero =>
      have hD_eq : D = Polynomial.C (D.coeff 0) :=
        Polynomial.eq_C_of_natDegree_le_zero hD_deg
      have hL_eq : belyiLinOp H D = Polynomial.C (D.coeff 0) * Polynomial.derivative H := by
        unfold belyiLinOp
        conv_lhs => rw [hD_eq]
        rw [Polynomial.derivative_C, mul_zero, zero_mul, sub_zero]
      refine ⟨?_, ?_⟩
      · rw [hL_eq]
        exact natDegree_C_mul_le_of_le _ hHp_deg
      · rw [hL_eq, Polynomial.coeff_C_mul, hHp_top]
        simp [mul_comm]
  | succ k =>
      have hDp_deg : (Polynomial.derivative D).natDegree ≤ k :=
        natDegree_derivative_le_of_le hD_deg
      have h1_deg : (D * Polynomial.derivative H).natDegree ≤ (k + 1) + 3 :=
        natDegree_mul_le_of_le hD_deg hHp_deg
      have h2_deg : (3 * Polynomial.derivative D * H).natDegree ≤ (k + 1) + 3 := by
        rw [mul_assoc]
        have hmul : (Polynomial.derivative D * H).natDegree ≤ k + 4 :=
          natDegree_mul_le_of_le hDp_deg hH_deg
        have h3 : ((3 : Polynomial K) * (Polynomial.derivative D * H)).natDegree ≤ (k + 1) + 3 :=
          natDegree_ofNat_mul_le_of_le 3 (by omega)
        simpa using h3
      refine ⟨natDegree_sub_le_of_le h1_deg h2_deg, ?_⟩
      unfold belyiLinOp
      rw [Polynomial.coeff_sub, coeff_mul_top hD_deg hHp_deg, hHp_top]
      have h3_eq : (3 * Polynomial.derivative D * H).coeff ((k + 1) + 3) =
          3 * (Polynomial.derivative D * H).coeff (k + 4) := by
        have hcast : (3 : Polynomial K) * Polynomial.derivative D * H =
            Polynomial.C (3 : K) * (Polynomial.derivative D * H) := by
          simp only [map_ofNat]; ring
        rw [hcast, Polynomial.coeff_C_mul]
      rw [h3_eq, coeff_mul_top hDp_deg hH_deg, Polynomial.coeff_derivative, hH_top]
      push_cast
      ring

/-- Uniqueness of the monic degree-7 Belyi polynomial `M` associated to any monic quartic `H`:
if `z L_H(M_i)^2 - 289 M_i^3` has vanishing coefficients at degrees `14, 15, ..., 20` for
`i = 1, 2`, then `M_1 = M_2`. -/
theorem belyi_monic_deg7_unique {K : Type*} [Field K] [CharZero K]
    {H M₁ M₂ : Polynomial K}
    (hH_deg : H.natDegree ≤ 4) (hH_top : H.coeff 4 = 1)
    (hM₁_deg : M₁.natDegree ≤ 7) (hM₁_top : M₁.coeff 7 = 1)
    (hM₂_deg : M₂.natDegree ≤ 7) (hM₂_top : M₂.coeff 7 = 1)
    (hΔ₁ : ∀ m : ℕ, 14 ≤ m → m ≤ 20 → (belyiDiscrepancy H M₁).coeff m = 0)
    (hΔ₂ : ∀ m : ℕ, 14 ≤ m → m ≤ 20 → (belyiDiscrepancy H M₂).coeff m = 0) :
    M₁ = M₂ := by
  have ⟨hL₁_deg, hL₁_top⟩ := belyiLinOp_deg_and_top hH_deg hH_top hM₁_deg
  have ⟨hL₂_deg, hL₂_top⟩ := belyiLinOp_deg_and_top hH_deg hH_top hM₂_deg
  rw [hM₁_top] at hL₁_top
  rw [hM₂_top] at hL₂_top
  let D : Polynomial K := M₁ - M₂
  have hL_sub : belyiLinOp H M₁ - belyiLinOp H M₂ = belyiLinOp H D := by
    dsimp [belyiLinOp, D]
    rw [Polynomial.derivative_sub]
    ring
  have hStep : ∀ k : ℕ, k ≤ 7 → ∀ r : ℕ, 7 - k < r → D.coeff r = 0 := by
    intro k hk
    induction k with
    | zero =>
        intro r hr
        by_cases hr7 : r = 7
        · omega
        · have hgt : 7 < r := by omega
          dsimp [D]
          rw [Polynomial.coeff_sub,
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hM₁_deg hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hM₂_deg hgt), sub_self]
    | succ j ih =>
        by_cases hj0 : j = 0
        · subst hj0
          intro r hr
          by_cases hr7 : r = 7
          · subst hr7
            dsimp [D]
            rw [Polynomial.coeff_sub, hM₁_top, hM₂_top, sub_self]
          · have hgt : 7 < r := by omega
            dsimp [D]
            rw [Polynomial.coeff_sub,
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hM₁_deg hgt),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hM₂_deg hgt), sub_self]
        · have hj_le : j ≤ 7 := by omega
          have hprev := ih hj_le
          let d : ℕ := 7 - j
          have hd_le6 : d ≤ 6 := by omega
          have hD_deg : D.natDegree ≤ d := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro m hm
            exact hprev m hm
          have ⟨hLD_deg, hLD_top⟩ := belyiLinOp_deg_and_top hH_deg hH_top hD_deg
          have hSumL_deg : (belyiLinOp H M₁ + belyiLinOp H M₂).natDegree ≤ 10 :=
            natDegree_add_le_of_le hL₁_deg hL₂_deg
          have hSumL_top : (belyiLinOp H M₁ + belyiLinOp H M₂).coeff 10 = -34 := by
            rw [Polynomial.coeff_add, hL₁_top, hL₂_top]
            norm_num
          let Q3 : Polynomial K := M₁ * M₁ + M₁ * M₂ + M₂ * M₂
          have hQ3_deg : Q3.natDegree ≤ 14 := by
            have h11 : (M₁ * M₁).natDegree ≤ 14 := natDegree_mul_le_of_le hM₁_deg hM₁_deg
            have h12 : (M₁ * M₂).natDegree ≤ 14 := natDegree_mul_le_of_le hM₁_deg hM₂_deg
            have h22 : (M₂ * M₂).natDegree ≤ 14 := natDegree_mul_le_of_le hM₂_deg hM₂_deg
            exact natDegree_add_le_of_le (natDegree_add_le_of_le h11 h12) h22
          have hQ3_top : Q3.coeff 14 = 3 := by
            dsimp [Q3]
            rw [Polynomial.coeff_add, Polynomial.coeff_add,
              show (14 : ℕ) = 7 + 7 from rfl,
              coeff_mul_top hM₁_deg hM₁_deg,
              coeff_mul_top hM₁_deg hM₂_deg,
              coeff_mul_top hM₂_deg hM₂_deg,
              hM₁_top, hM₂_top]
            norm_num
          have hΔ_diff :
              belyiDiscrepancy H M₁ - belyiDiscrepancy H M₂ =
                Polynomial.X * ((belyiLinOp H M₁ + belyiLinOp H M₂) * belyiLinOp H D) -
                  Polynomial.C (289 : K) * (Q3 * D) := by
            rw [← hL_sub]
            dsimp [belyiDiscrepancy, Q3, D]
            simp only [map_ofNat]
            ring
          have hCoeff0 : (belyiDiscrepancy H M₁ - belyiDiscrepancy H M₂).coeff (14 + d) = 0 := by
            rw [Polynomial.coeff_sub, hΔ₁ (14 + d) (by omega) (by omega),
              hΔ₂ (14 + d) (by omega) (by omega), sub_self]
          rw [hΔ_diff, Polynomial.coeff_sub,
            show 14 + d = (10 + (d + 3)) + 1 by omega,
            coeff_X_mul_succ,
            coeff_mul_top hSumL_deg hLD_deg,
            hSumL_top, hLD_top,
            show (10 + (d + 3)) + 1 = 14 + d by omega,
            Polynomial.coeff_C_mul,
            coeff_mul_top hQ3_deg hD_deg,
            hQ3_top] at hCoeff0
          have hFactor :
              ((-34 : K) * ((4 - 3 * (d : K)) * D.coeff d) - 289 * (3 * D.coeff d)) =
                ((102 * (d : K) - 1003)) * D.coeff d := by ring
          rw [hFactor] at hCoeff0
          have hPivot_ne : (102 * (d : K) - 1003) ≠ 0 := by
            have hInt : (102 * (d : ℤ) - 1003) ≠ 0 := by omega
            exact_mod_cast hInt
          have hDd : D.coeff d = 0 := (mul_eq_zero.mp hCoeff0).resolve_left hPivot_ne
          intro r hr
          by_cases hrd : r = d
          · subst hrd; exact hDd
          · exact hprev r (by omega)
  have hAll := hStep 7 (le_refl 7)
  have hCoeff0_chk :
      belyiDiscrepancy H M₁ - belyiDiscrepancy H M₂ =
        Polynomial.X * ((belyiLinOp H M₁ + belyiLinOp H M₂) * belyiLinOp H D) -
          Polynomial.C (289 : K) * ((M₁ * M₁ + M₁ * M₂ + M₂ * M₂) * D) := by
    rw [← hL_sub]
    dsimp [belyiDiscrepancy, D]
    simp only [map_ofNat]
    ring
  have hD_deg0 : D.natDegree ≤ 0 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact hAll m (by simpa using hm)
  have ⟨hLD0_deg, hLD0_top⟩ := belyiLinOp_deg_and_top hH_deg hH_top hD_deg0
  have hSumL_deg : (belyiLinOp H M₁ + belyiLinOp H M₂).natDegree ≤ 10 :=
    natDegree_add_le_of_le hL₁_deg hL₂_deg
  have hSumL_top : (belyiLinOp H M₁ + belyiLinOp H M₂).coeff 10 = -34 := by
    rw [Polynomial.coeff_add, hL₁_top, hL₂_top]; norm_num
  let Q3 : Polynomial K := M₁ * M₁ + M₁ * M₂ + M₂ * M₂
  have hQ3_deg : Q3.natDegree ≤ 14 :=
    natDegree_add_le_of_le
      (natDegree_add_le_of_le (natDegree_mul_le_of_le hM₁_deg hM₁_deg)
        (natDegree_mul_le_of_le hM₁_deg hM₂_deg))
      (natDegree_mul_le_of_le hM₂_deg hM₂_deg)
  have hQ3_top : Q3.coeff 14 = 3 := by
    dsimp [Q3]
    rw [Polynomial.coeff_add, Polynomial.coeff_add,
      show (14 : ℕ) = 7 + 7 from rfl,
      coeff_mul_top hM₁_deg hM₁_deg,
      coeff_mul_top hM₁_deg hM₂_deg,
      coeff_mul_top hM₂_deg hM₂_deg,
      hM₁_top, hM₂_top]
    norm_num
  have h0_14 : (belyiDiscrepancy H M₁ - belyiDiscrepancy H M₂).coeff 14 = 0 := by
    rw [Polynomial.coeff_sub, hΔ₁ 14 (by omega) (by omega), hΔ₂ 14 (by omega) (by omega), sub_self]
  rw [hCoeff0_chk, Polynomial.coeff_sub,
    show (14 : ℕ) = (10 + (0 + 3)) + 1 from rfl,
    coeff_X_mul_succ,
    coeff_mul_top hSumL_deg hLD0_deg,
    hSumL_top, hLD0_top,
    show (10 + (0 + 3)) + 1 = 14 + 0 from rfl,
    Polynomial.coeff_C_mul,
    coeff_mul_top hQ3_deg hD_deg0,
    hQ3_top] at h0_14
  have hD0 : D.coeff 0 = 0 := by
    have hEq : (-1003 : K) * D.coeff 0 = 0 := by
      simpa [Nat.cast_zero] using (by linear_combination h0_14 : (-1003 : K) * D.coeff 0 = 0)
    exact (mul_eq_zero.mp hEq).resolve_left (by norm_num)
  refine Polynomial.ext fun m => ?_
  have hDm : D.coeff m = 0 := by
    cases m with
    | zero => exact hD0
    | succ r => exact hAll (r + 1) (by omega)
  dsimp [D] at hDm
  rw [Polynomial.coeff_sub] at hDm
  exact sub_eq_zero.mp hDm

end MonicDegreeSevenUniqueness

section TopBandClassification

theorem eq_of_natDegree_le_four {R : Type*} [CommRing R] {P Q : Polynomial R}
    (hP : P.natDegree ≤ 4) (hQ : Q.natDegree ≤ 4)
    (h0 : P.coeff 0 = Q.coeff 0) (h1 : P.coeff 1 = Q.coeff 1)
    (h2 : P.coeff 2 = Q.coeff 2) (h3 : P.coeff 3 = Q.coeff 3)
    (h4 : P.coeff 4 = Q.coeff 4) : P = Q := by
  refine Polynomial.ext fun m => ?_
  by_cases hm : m ≤ 4
  · interval_cases m
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

theorem belyiLinOp_C_mul {R : Type*} [CommRing R] (H M : Polynomial R) (c : R) :
    belyiLinOp H (Polynomial.C c * M) = Polynomial.C c * belyiLinOp H M := by
  unfold belyiLinOp
  rw [Polynomial.derivative_C_mul]
  ring

theorem belyiDiscrepancy_C_mul {R : Type*} [CommRing R] (H M : Polynomial R) (c : R) :
    (Polynomial.C c * Polynomial.X * (belyiLinOp H (Polynomial.C c * M)) ^ 2 -
      289 * (Polynomial.C c * M) ^ 3) =
      Polynomial.C (c ^ 3) * belyiDiscrepancy H M := by
  rw [belyiLinOp_C_mul]
  unfold belyiDiscrepancy
  simp only [map_pow]
  ring

theorem belyiLinOp_scaleZ {K : Type*} [Field K] {H M : Polynomial K} {γ : K} (hγ : γ ≠ 0) :
    belyiLinOp (Polynomial.C (γ ^ 4)⁻¹ * scaleZ γ H)
        (Polynomial.C (γ ^ 7)⁻¹ * scaleZ γ M) =
      Polynomial.C (γ ^ 10)⁻¹ * scaleZ γ (belyiLinOp H M) := by
  unfold belyiLinOp
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
    derivative_scaleZ, derivative_scaleZ]
  have hpow : (γ ^ 7)⁻¹ * ((γ ^ 4)⁻¹ * γ) = (γ ^ 10)⁻¹ := by
    field_simp [hγ]
  have h1 :
      (Polynomial.C (γ ^ 7)⁻¹ * scaleZ γ M) *
        (Polynomial.C (γ ^ 4)⁻¹ * (Polynomial.C γ * scaleZ γ (Polynomial.derivative H))) =
        Polynomial.C ((γ ^ 7)⁻¹ * ((γ ^ 4)⁻¹ * γ)) *
          (scaleZ γ M * scaleZ γ (Polynomial.derivative H)) := by
    simp only [map_mul]
    ring
  have h2 :
      3 * (Polynomial.C (γ ^ 7)⁻¹ * (Polynomial.C γ * scaleZ γ (Polynomial.derivative M))) *
        (Polynomial.C (γ ^ 4)⁻¹ * scaleZ γ H) =
        Polynomial.C ((γ ^ 7)⁻¹ * ((γ ^ 4)⁻¹ * γ)) *
          (3 * scaleZ γ (Polynomial.derivative M) * scaleZ γ H) := by
    simp only [map_mul]
    ring
  rw [h1, h2, hpow, ← mul_sub]
  congr 1
  simp only [map_sub, map_mul, map_ofNat]

theorem belyiDiscrepancy_scaleZ {K : Type*} [Field K] {H M : Polynomial K} {γ : K} (hγ : γ ≠ 0) :
    belyiDiscrepancy (Polynomial.C (γ ^ 4)⁻¹ * scaleZ γ H)
        (Polynomial.C (γ ^ 7)⁻¹ * scaleZ γ M) =
      Polynomial.C (γ ^ 21)⁻¹ * scaleZ γ (belyiDiscrepancy H M) := by
  unfold belyiDiscrepancy
  rw [belyiLinOp_scaleZ hγ]
  have hX : Polynomial.X = Polynomial.C γ⁻¹ * scaleZ γ Polynomial.X := by
    rw [scaleZ_X, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hγ, map_one, one_mul]
  have h1 :
      Polynomial.X * (Polynomial.C (γ ^ 10)⁻¹ * scaleZ γ (belyiLinOp H M)) ^ 2 =
        Polynomial.C (γ ^ 21)⁻¹ * scaleZ γ (Polynomial.X * (belyiLinOp H M) ^ 2) := by
    conv_lhs => rw [hX]
    rw [map_mul, map_pow]
    have hp : γ⁻¹ * ((γ ^ 10)⁻¹) ^ 2 = (γ ^ 21)⁻¹ := by
      field_simp [hγ]
    rw [← hp, map_mul, map_pow]
    ring
  have h2 :
      289 * (Polynomial.C (γ ^ 7)⁻¹ * scaleZ γ M) ^ 3 =
        Polynomial.C (γ ^ 21)⁻¹ * scaleZ γ (289 * M ^ 3) := by
    have hp : ((γ ^ 7)⁻¹) ^ 3 = (γ ^ 21)⁻¹ := by
      field_simp [hγ]
    rw [map_mul, map_pow, ← hp, map_pow, map_ofNat]
    ring
  rw [h1, h2, ← mul_sub, map_sub]

private theorem certMacaulayShifts_idx_lt :
    (certMacaulayShifts.all (fun s => decide (13 - s.1 < 7))) = true := by decide

private theorem belyi_top_band_g10_ne_zero {K : Type*} [Field K] [CharZero K]
    {C G : Polynomial K} {κ : K}
    (hκ : κ ≠ 0)
    (hC_deg : C.natDegree ≤ 7) (hc7 : C.coeff 7 ≠ 0)
    (hG_deg : G.natDegree ≤ 10)
    (hE4 : C * G + 2 * Polynomial.X * C * Polynomial.derivative G -
      3 * Polynomial.X * Polynomial.derivative C * G = Polynomial.C κ) :
    G.coeff 10 ≠ 0 := by
  intro hg10
  have hG_ne : G ≠ 0 := by
    intro hG0
    rw [hG0] at hE4
    simp only [mul_zero, Polynomial.derivative_zero, add_zero, sub_zero] at hE4
    have h0 := congrArg (fun p => p.coeff 0) hE4
    simp only [Polynomial.coeff_zero, Polynomial.coeff_C_zero] at h0
    exact hκ h0.symm
  have hG_le9 : G.natDegree ≤ 9 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    by_cases hm10 : m = 10
    · subst hm10; exact hg10
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  let d : ℕ := G.natDegree
  have hd_le9 : d ≤ 9 := hG_le9
  have hGd_ne : G.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG_ne
  have hCp_deg : (Polynomial.derivative C).natDegree ≤ 6 :=
    natDegree_derivative_le_of_le hC_deg
  cases hd_case : d with
  | zero =>
      have hG_eq : G = Polynomial.C (G.coeff 0) :=
        Polynomial.eq_C_of_natDegree_le_zero (by simpa [d] using hd_case.le)
      have h7 := congrArg (fun p => p.coeff 7) hE4
      have hRhs : (Polynomial.C κ).coeff 7 = 0 := Polynomial.coeff_C_of_ne_zero (by decide)
      rw [hRhs] at h7
      have hL1 : (C * G).coeff 7 = C.coeff 7 * G.coeff 0 := by
        conv_lhs => rw [hG_eq]
        rw [mul_comm, Polynomial.coeff_C_mul, mul_comm]
      have hL2 : (2 * Polynomial.X * C * Polynomial.derivative G).coeff 7 = 0 := by
        rw [hG_eq, Polynomial.derivative_C, mul_zero, Polynomial.coeff_zero]
      have hL3 : (3 * Polynomial.X * Polynomial.derivative C * G).coeff 7 =
          21 * C.coeff 7 * G.coeff 0 := by
        have hrew : 3 * Polynomial.X * Polynomial.derivative C * G =
            Polynomial.C (3 * G.coeff 0) * (Polynomial.X * Polynomial.derivative C) := by
          conv_lhs => rw [hG_eq]
          simp only [map_mul, map_ofNat]
          ring
        rw [hrew, Polynomial.coeff_C_mul, show (7 : ℕ) = 6 + 1 from rfl,
          coeff_X_mul_succ, Polynomial.coeff_derivative]
        push_cast
        ring
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, hL1, hL2, hL3] at h7
      have h20 : (-20 : K) * C.coeff 7 * G.coeff 0 = 0 := by linear_combination h7
      have hG0_ne : G.coeff 0 ≠ 0 := by simpa [hd_case] using hGd_ne
      have h1 : (-20 : K) * C.coeff 7 ≠ 0 := mul_ne_zero (by norm_num) hc7
      exact hG0_ne ((mul_eq_zero.mp h20).resolve_left h1)
  | succ k =>
      have hk_le8 : k ≤ 8 := by omega
      have hG_lek : G.natDegree ≤ k + 1 := by simpa [d] using hd_case.le
      have hGp_deg : (Polynomial.derivative G).natDegree ≤ k :=
        natDegree_derivative_le_of_le hG_lek
      have hTop := congrArg (fun p => p.coeff (7 + (k + 1))) hE4
      have hRhs : (Polynomial.C κ).coeff (7 + (k + 1)) = 0 :=
        Polynomial.coeff_C_of_ne_zero (by omega)
      rw [hRhs] at hTop
      have hL1 : (C * G).coeff (7 + (k + 1)) = C.coeff 7 * G.coeff (k + 1) :=
        coeff_mul_top hC_deg hG_lek
      have hL2 : (2 * Polynomial.X * C * Polynomial.derivative G).coeff (7 + (k + 1)) =
          2 * ((k : K) + 1) * C.coeff 7 * G.coeff (k + 1) := by
        have hrew : 2 * Polynomial.X * C * Polynomial.derivative G =
            Polynomial.C (2 : K) * (Polynomial.X * (C * Polynomial.derivative G)) := by
          simp only [map_ofNat]; ring
        rw [hrew, Polynomial.coeff_C_mul, show 7 + (k + 1) = (7 + k) + 1 by omega,
          coeff_X_mul_succ, coeff_mul_top hC_deg hGp_deg, Polynomial.coeff_derivative]
        ring
      have hL3 : (3 * Polynomial.X * Polynomial.derivative C * G).coeff (7 + (k + 1)) =
          21 * C.coeff 7 * G.coeff (k + 1) := by
        have hrew : 3 * Polynomial.X * Polynomial.derivative C * G =
            Polynomial.C (3 : K) * (Polynomial.X * (Polynomial.derivative C * G)) := by
          simp only [map_ofNat]; ring
        rw [hrew, Polynomial.coeff_C_mul, show 7 + (k + 1) = (6 + (k + 1)) + 1 by omega,
          coeff_X_mul_succ, coeff_mul_top hCp_deg hG_lek, Polynomial.coeff_derivative]
        norm_num; ring
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, hL1, hL2, hL3] at hTop
      have hComb : (2 * (k : K) - 18) * C.coeff 7 * G.coeff (k + 1) = 0 := by
        linear_combination hTop
      have hCoeff_ne : (2 * (k : K) - 18) ≠ 0 := by
        have hInt : (2 * (k : ℤ) - 18) ≠ 0 := by omega
        exact_mod_cast hInt
      have hGk_ne : G.coeff (k + 1) ≠ 0 := by simpa [hd_case] using hGd_ne
      exact hGk_ne ((mul_eq_zero.mp hComb).resolve_left (mul_ne_zero hCoeff_ne hc7))

/-- Complete characteristic-zero classification of the top Darboux band (`w = 4`):
any solution `(C, G)` with `deg C = 7`, `deg G ≤ 10`, and `κ ≠ 0` has `G.coeff 10 ≠ 0`
and is equivalent under a nonzero coordinate scaling `z ↦ γ z` over `ℤ[w]`
(`w^5 - w^4 + 3 w^3 + 3 w^2 + 26 = 0`) to `(certCs, certGs)`. -/
theorem belyi_top_band_classification {K : Type*} [Field K] [CharZero K]
    {C G : Polynomial K} {κ : K}
    (hκ : κ ≠ 0)
    (hC_deg : C.natDegree ≤ 7) (hc7 : C.coeff 7 ≠ 0)
    (hG_deg : G.natDegree ≤ 10)
    (hE4 : C * G + 2 * Polynomial.X * C * Polynomial.derivative G -
      3 * Polynomial.X * Polynomial.derivative C * G = Polynomial.C κ) :
    G.coeff 10 ≠ 0 ∧
      ∃ w γ : K,
        w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0 ∧
        γ ≠ 0 ∧
        Polynomial.C (C.coeff 7 * γ ^ 7)⁻¹ * scaleZ γ C = QwPoly.toPoly w certCs ∧
        Polynomial.C (G.coeff 10 * γ ^ 10)⁻¹ * scaleZ γ G = QwPoly.toPoly w certGs := by
  have hg10 : G.coeff 10 ≠ 0 := belyi_top_band_g10_ne_zero hκ hC_deg hc7 hG_deg hE4
  refine ⟨hg10, ?_⟩
  let c7 : K := C.coeff 7
  let g10 : K := G.coeff 10
  have hc0 : C.coeff 0 ≠ 0 := by
    have h0 := congrArg (fun p => p.coeff 0) hE4
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_zero] at h0
    have hX1 : (2 * Polynomial.X * C * Polynomial.derivative G).coeff 0 = 0 := by
      have hrew : 2 * Polynomial.X * C * Polynomial.derivative G =
          Polynomial.X * (2 * C * Polynomial.derivative G) := by ring
      rw [hrew, Polynomial.coeff_X_mul_zero]
    have hX2 : (3 * Polynomial.X * Polynomial.derivative C * G).coeff 0 = 0 := by
      have hrew : 3 * Polynomial.X * Polynomial.derivative C * G =
          Polynomial.X * (3 * Polynomial.derivative C * G) := by ring
      rw [hrew, Polynomial.coeff_X_mul_zero]
    rw [hX1, hX2, add_zero, sub_zero, Polynomial.mul_coeff_zero] at h0
    intro hc0_z
    rw [hc0_z, zero_mul] at h0
    exact hκ h0.symm
  -- Raw Davenport-extremal Belyi polynomial H_raw = c7^3 z G^2 - g10^2 C^3
  let H_raw : Polynomial K :=
    Polynomial.C (c7 ^ 3) * Polynomial.X * (G * G) - Polynomial.C (g10 ^ 2) * (C * (C * C))
  have hH_raw_ode :
      C * Polynomial.derivative H_raw - 3 * Polynomial.derivative C * H_raw =
        Polynomial.C (c7 ^ 3 * κ) * G := by
    have hId :
        C * Polynomial.derivative H_raw - 3 * Polynomial.derivative C * H_raw =
          Polynomial.C (c7 ^ 3) * G *
            (C * G + 2 * Polynomial.X * C * Polynomial.derivative G -
              3 * Polynomial.X * Polynomial.derivative C * G) := by
      dsimp [H_raw]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_X]
      ring
    rw [hId, hE4]
    simp only [map_mul]
    ring
  have hH_raw_ne : H_raw ≠ 0 := by
    intro h0
    rw [h0] at hH_raw_ode
    simp only [Polynomial.derivative_zero, mul_zero, sub_zero] at hH_raw_ode
    have h10 := congrArg (fun p => p.coeff 10) hH_raw_ode
    rw [Polynomial.coeff_zero, Polynomial.coeff_C_mul] at h10
    have hne : (c7 ^ 3 * κ) * G.coeff 10 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hc7) hκ) hg10
    exact hne h10.symm
  have hH_raw_le20 : H_raw.natDegree ≤ 20 := by
    have hGG : (G * G).natDegree ≤ 20 := natDegree_mul_le_of_le hG_deg hG_deg
    have hXGG : (Polynomial.X * (G * G)).natDegree ≤ 21 := by
      have hX : (Polynomial.X : Polynomial K).natDegree ≤ 1 := Polynomial.natDegree_X_le
      simpa [Nat.add_comm] using natDegree_mul_le_of_le hX hGG
    have hT1 : (Polynomial.C (c7 ^ 3) * Polynomial.X * (G * G)).natDegree ≤ 21 := by
      rw [mul_assoc]
      exact natDegree_C_mul_le_of_le _ hXGG
    have hCC : (C * C).natDegree ≤ 14 := natDegree_mul_le_of_le hC_deg hC_deg
    have hCCC : (C * (C * C)).natDegree ≤ 21 := natDegree_mul_le_of_le hC_deg hCC
    have hT2 : (Polynomial.C (g10 ^ 2) * (C * (C * C))).natDegree ≤ 21 :=
      natDegree_C_mul_le_of_le _ hCCC
    have hle21 : H_raw.natDegree ≤ 21 := natDegree_sub_le_of_le hT1 hT2
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    by_cases hm21 : m = 21
    · subst hm21
      dsimp [H_raw]
      rw [mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        show (21 : ℕ) = 20 + 1 from rfl, coeff_X_mul_succ,
        show (20 : ℕ) = 10 + 10 from rfl, coeff_mul_top hG_deg hG_deg,
        show 10 + 10 + 1 = 7 + 14 from rfl, coeff_mul_top hC_deg hCC,
        show (14 : ℕ) = 7 + 7 from rfl, coeff_mul_top hC_deg hC_deg]
      dsimp [c7, g10]
      ring
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hCp_deg : (Polynomial.derivative C).natDegree ≤ 6 :=
    natDegree_derivative_le_of_le hC_deg
  have hH_raw_deg4 : H_raw.natDegree = 4 := by
    let d : ℕ := H_raw.natDegree
    have hd_le20 : d ≤ 20 := hH_raw_le20
    have hHd_ne : H_raw.coeff d ≠ 0 := by
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hH_raw_ne
      simpa only [Polynomial.leadingCoeff] using hlc
    cases hd_case : d with
    | zero =>
        exfalso
        have hH_eq : H_raw = Polynomial.C (H_raw.coeff 0) :=
          Polynomial.eq_C_of_natDegree_le_zero (by simpa [d] using hd_case.le)
        have h10 := congrArg (fun p => p.coeff 10) hH_raw_ode
        rw [hH_eq, Polynomial.derivative_C, mul_zero, zero_sub] at h10
        have hL_deg : (3 * Polynomial.derivative C * Polynomial.C (H_raw.coeff 0)).natDegree ≤ 6 := by
          have hrew : 3 * Polynomial.derivative C * Polynomial.C (H_raw.coeff 0) =
              Polynomial.C (3 * H_raw.coeff 0) * Polynomial.derivative C := by
            simp only [map_mul, map_ofNat]; ring
          rw [hrew]
          exact natDegree_C_mul_le_of_le _ hCp_deg
        rw [Polynomial.coeff_neg,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL_deg (by decide)),
          neg_zero, Polynomial.coeff_C_mul] at h10
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hc7) hκ) hg10 h10.symm
    | succ k =>
        have hk_le19 : k ≤ 19 := by omega
        have hH_lek : H_raw.natDegree ≤ k + 1 := by simpa [d] using hd_case.le
        have hHp_deg : (Polynomial.derivative H_raw).natDegree ≤ k :=
          natDegree_derivative_le_of_le hH_lek
        have hL_deg : (C * Polynomial.derivative H_raw - 3 * Polynomial.derivative C * H_raw).natDegree ≤
            7 + k := by
          have h1 : (C * Polynomial.derivative H_raw).natDegree ≤ 7 + k :=
            natDegree_mul_le_of_le hC_deg hHp_deg
          have h2 : (3 * Polynomial.derivative C * H_raw).natDegree ≤ 7 + k := by
            have hrew : 3 * Polynomial.derivative C * H_raw =
                Polynomial.C (3 : K) * (Polynomial.derivative C * H_raw) := by
              simp only [map_ofNat]; ring
            rw [hrew]
            exact natDegree_C_mul_le_of_le _
              ((natDegree_mul_le_of_le hCp_deg hH_lek).trans (by omega))
          exact natDegree_sub_le_of_le h1 h2
        have hL_top :
            (C * Polynomial.derivative H_raw - 3 * Polynomial.derivative C * H_raw).coeff (7 + k) =
              ((k : K) - 20) * c7 * H_raw.coeff (k + 1) := by
          rw [Polynomial.coeff_sub, coeff_mul_top hC_deg hHp_deg, Polynomial.coeff_derivative]
          have h3 : (3 * Polynomial.derivative C * H_raw).coeff (7 + k) =
              3 * (Polynomial.derivative C * H_raw).coeff (6 + (k + 1)) := by
            have hrew : 3 * Polynomial.derivative C * H_raw =
                Polynomial.C (3 : K) * (Polynomial.derivative C * H_raw) := by
              simp only [map_ofNat]; ring
            rw [hrew, Polynomial.coeff_C_mul]
            congr 2
            omega
          rw [h3, coeff_mul_top hCp_deg hH_lek, Polynomial.coeff_derivative]
          dsimp [c7]
          norm_num
          ring
        have hL_top_ne :
            (C * Polynomial.derivative H_raw - 3 * Polynomial.derivative C * H_raw).coeff (7 + k) ≠
              0 := by
          rw [hL_top]
          have hk_ne : ((k : K) - 20) ≠ 0 := by
            have hInt : ((k : ℤ) - 20) ≠ 0 := by omega
            exact_mod_cast hInt
          have hHk_ne : H_raw.coeff (k + 1) ≠ 0 := by simpa [hd_case] using hHd_ne
          exact mul_ne_zero (mul_ne_zero hk_ne hc7) hHk_ne
        by_cases hk3 : k = 3
        · omega
        · exfalso
          by_cases hk_lt : k < 3
          · have h10 := congrArg (fun p => p.coeff 10) hH_raw_ode
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL_deg (by omega)),
              Polynomial.coeff_C_mul] at h10
            exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hc7) hκ) hg10 h10.symm
          · have hk_gt : 3 < k := by omega
            have hTop := congrArg (fun p => p.coeff (7 + k)) hH_raw_ode
            have hR_deg : (Polynomial.C (c7 ^ 3 * κ) * G).natDegree ≤ 10 :=
              natDegree_C_mul_le_of_le _ hG_deg
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR_deg (by omega))] at hTop
            exact hL_top_ne hTop
  have hH_raw_le4 : H_raw.natDegree ≤ 4 := hH_raw_deg4.le
  let h4 : K := H_raw.coeff 4
  have hh4_ne : h4 ≠ 0 := by
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hH_raw_ne
    rw [Polynomial.leadingCoeff, hH_raw_deg4] at hlc
    exact hlc
  have hh4_eq : -17 * c7 * h4 = c7 ^ 3 * κ * g10 := by
    have h10 := congrArg (fun p => p.coeff 10) hH_raw_ode
    have hHp_deg : (Polynomial.derivative H_raw).natDegree ≤ 3 :=
      natDegree_derivative_le_of_le hH_raw_le4
    have h3 : (3 * Polynomial.derivative C * H_raw).coeff 10 =
        3 * (Polynomial.derivative C * H_raw).coeff (6 + 4) := by
      have hrew : 3 * Polynomial.derivative C * H_raw =
          Polynomial.C (3 : K) * (Polynomial.derivative C * H_raw) := by
        simp only [map_ofNat]; ring
      rw [hrew, Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_sub, show (10 : ℕ) = 7 + 3 from rfl,
      coeff_mul_top hC_deg hHp_deg, Polynomial.coeff_derivative,
      show 7 + 3 = 10 from rfl, h3, coeff_mul_top hCp_deg hH_raw_le4,
      Polynomial.coeff_derivative, Polynomial.coeff_C_mul] at h10
    dsimp [c7, g10, h4] at h10 ⊢
    linear_combination h10
  let H_hat : Polynomial K := Polynomial.C h4⁻¹ * H_raw
  let C_hat : Polynomial K := Polynomial.C c7⁻¹ * C
  have hH_hat_deg : H_hat.natDegree ≤ 4 := natDegree_C_mul_le_of_le _ hH_raw_le4
  have hH_hat_top : H_hat.coeff 4 = 1 := by
    dsimp [H_hat]
    rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hh4_ne]
  have hC_hat_deg : C_hat.natDegree ≤ 7 := natDegree_C_mul_le_of_le _ hC_deg
  have hC_hat_top : C_hat.coeff 7 = 1 := by
    dsimp [C_hat]
    rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc7]
  have hC_hat_c0 : C_hat.coeff 0 ≠ 0 := by
    dsimp [C_hat]
    rw [Polynomial.coeff_C_mul]
    exact mul_ne_zero (inv_ne_zero hc7) hc0
  have hB0_ne : H_hat.coeff 0 ≠ 0 := by
    dsimp [H_hat, H_raw]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero, zero_sub,
      Polynomial.coeff_C_mul, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero]
    exact mul_ne_zero (inv_ne_zero hh4_ne)
      (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hg10)
        (mul_ne_zero hc0 (mul_ne_zero hc0 hc0))))
  have hLin_C_hat :
      belyiLinOp H_hat C_hat = Polynomial.C (-17 * g10⁻¹) * G := by
    unfold belyiLinOp
    dsimp [H_hat, C_hat]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
    have hFactor :
        (Polynomial.C c7⁻¹ * C) * (Polynomial.C h4⁻¹ * Polynomial.derivative H_raw) -
          3 * (Polynomial.C c7⁻¹ * Polynomial.derivative C) * (Polynomial.C h4⁻¹ * H_raw) =
          Polynomial.C (c7⁻¹ * h4⁻¹) *
            (C * Polynomial.derivative H_raw - 3 * Polynomial.derivative C * H_raw) := by
      simp only [map_mul]
      ring
    rw [hFactor, hH_raw_ode, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hc7' : c7 ≠ 0 := hc7
    have hg10' : g10 ≠ 0 := hg10
    have hh4_eq' : c7 ^ 2 * κ * g10 = -17 * h4 :=
      mul_left_cancel₀ hc7' (by linear_combination -hh4_eq)
    field_simp [hc7', hh4_ne, hg10']
    linear_combination hh4_eq'
  have hDisc_C_hat :
      belyiDiscrepancy H_hat C_hat =
        Polynomial.C (289 * (c7 ^ 3)⁻¹ * (g10 ^ 2)⁻¹ * h4) * H_hat := by
    unfold belyiDiscrepancy
    rw [hLin_C_hat]
    dsimp [H_hat, C_hat, H_raw]
    have hc7' : c7 ≠ 0 := hc7
    have hg10' : g10 ≠ 0 := hg10
    have hT1 :
        Polynomial.X * (Polynomial.C (-17 * g10⁻¹) * G) ^ 2 =
          Polynomial.C (289 * (c7 ^ 3)⁻¹ * (g10 ^ 2)⁻¹ * h4) *
            (Polynomial.C h4⁻¹ * (Polynomial.C (c7 ^ 3) * Polynomial.X * (G * G))) := by
      have hs : (-17 * g10⁻¹) ^ 2 = (289 * (c7 ^ 3)⁻¹ * (g10 ^ 2)⁻¹ * h4) * (h4⁻¹ * c7 ^ 3) := by
        field_simp [hc7', hh4_ne, hg10']
        norm_num
      calc
        Polynomial.X * (Polynomial.C (-17 * g10⁻¹) * G) ^ 2
          = Polynomial.C ((-17 * g10⁻¹) ^ 2) * (Polynomial.X * (G * G)) := by
              rw [mul_pow, ← Polynomial.C_pow]
              ring
        _ = _ := by
              rw [hs]
              simp only [map_mul]
              ring
    have hT2 :
        289 * (Polynomial.C c7⁻¹ * C) ^ 3 =
          Polynomial.C (289 * (c7 ^ 3)⁻¹ * (g10 ^ 2)⁻¹ * h4) *
            (Polynomial.C h4⁻¹ * (Polynomial.C (g10 ^ 2) * (C * (C * C)))) := by
      have hs : 289 * (c7⁻¹) ^ 3 = (289 * (c7 ^ 3)⁻¹ * (g10 ^ 2)⁻¹ * h4) * (h4⁻¹ * g10 ^ 2) := by
        field_simp [hc7', hh4_ne, hg10']
      calc
        289 * (Polynomial.C c7⁻¹ * C) ^ 3
          = Polynomial.C (289 * (c7⁻¹) ^ 3) * (C * (C * C)) := by
              rw [mul_pow, ← Polynomial.C_pow, map_mul, map_ofNat]
              ring
        _ = _ := by
              rw [hs]
              simp only [map_mul]
              ring
    rw [hT1, hT2]
    ring
  have hDisc_C_hat_deg : (belyiDiscrepancy H_hat C_hat).natDegree ≤ 4 := by
    rw [hDisc_C_hat]
    exact natDegree_C_mul_le_of_le _ hH_hat_deg
  -- Step 1: Exclude B₃ = H_hat.coeff 3 = 0 via Part 1 certificates
  let B3 : K := H_hat.coeff 3
  let B2 : K := H_hat.coeff 2
  let B1 : K := H_hat.coeff 1
  let B0 : K := H_hat.coeff 0
  have hB3_ne : B3 ≠ 0 := by
    intro hB3_zero
    have hH0_eq : ZPolyZ.toPoly B2 B1 B0 certH0 = H_hat := by
      refine eq_of_natDegree_le_four (ZPolyZ_natDegree_toPoly_le B2 B1 B0 (by decide)) hH_hat_deg
        ?_ ?_ ?_ ?_ ?_
      · simp [certH0, B0]
      · simp [certH0, B1]
      · simp [certH0, B2]
      · simp [certH0, B3, hB3_zero]
      · simp [certH0, hH_hat_top]
    have hD0C_pos : certD0C > 0 := of_decide_eq_true certD0C_pos
    have hD0C_ne : (certD0C : K) ≠ 0 := by
      have hInt : certD0C ≠ 0 := by omega
      exact_mod_cast hInt
    let C0 : Polynomial K := ZPolyZ.toPoly B2 B1 B0 certC0Int
    let M0 : Polynomial K := Polynomial.C (certD0C : K)⁻¹ * C0
    have hM0_deg : M0.natDegree ≤ 7 :=
      natDegree_C_mul_le_of_le _ (ZPolyZ_natDegree_toPoly_le B2 B1 B0 (by rw [certC0Int_len]))
    have hM0_top : M0.coeff 7 = 1 := by
      dsimp [M0, C0]
      rw [Polynomial.coeff_C_mul, ZPolyZ.coeff_toPoly, certC0Int_top]
      simp [inv_mul_cancel₀ hD0C_ne]
    have hC0_eq : C0 = Polynomial.C (certD0C : K) * M0 := by
      dsimp [M0]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hD0C_ne, map_one, one_mul]
    have hDelta0_poly :
        ZPolyZ.toPoly B2 B1 B0 certDelta0Int =
          Polynomial.C ((certD0C : K) ^ 3) * belyiDiscrepancy H_hat M0 := by
      have hG0_poly :
          ZPolyZ.toPoly B2 B1 B0 certG0Int = belyiLinOp H_hat C0 := by
        unfold certG0Int belyiLinOp
        rw [ZPolyZ.toPoly_sub, ZPolyZ.toPoly_mul, ZPolyZ.toPoly_smulInt, ZPolyZ.toPoly_mul,
          ZPolyZ.toPoly_deriv, ZPolyZ.toPoly_deriv, hH0_eq]
        push_cast
        ring
      unfold certDelta0Int
      rw [ZPolyZ.toPoly_sub, ZPolyZ.toPoly_smulInt, ZPolyZ.toPoly_shiftX, ZPolyZ.toPoly_mul,
        ZPolyZ.toPoly_smulInt, ZPolyZ.toPoly_mul, ZPolyZ.toPoly_mul, hG0_poly]
      change (certD0C : Polynomial K) *
          (Polynomial.X * (belyiLinOp H_hat C0 * belyiLinOp H_hat C0)) -
          ((289 : Int) : Polynomial K) * (C0 * (C0 * C0)) = _
      rw [hC0_eq]
      have hlhs :
          (certD0C : Polynomial K) *
            (Polynomial.X *
              (belyiLinOp H_hat (Polynomial.C (certD0C : K) * M0) *
                belyiLinOp H_hat (Polynomial.C (certD0C : K) * M0))) -
            ((289 : Int) : Polynomial K) *
              (Polynomial.C (certD0C : K) * M0 *
                (Polynomial.C (certD0C : K) * M0 * (Polynomial.C (certD0C : K) * M0))) =
            Polynomial.C (certD0C : K) * Polynomial.X *
              (belyiLinOp H_hat (Polynomial.C (certD0C : K) * M0)) ^ 2 -
              289 * (Polynomial.C (certD0C : K) * M0) ^ 3 := by
        rw [Polynomial.C_eq_intCast]
        push_cast
        ring
      rw [hlhs, belyiDiscrepancy_C_mul]
    have hM0_disc_top : ∀ m : ℕ, 14 ≤ m → m ≤ 20 → (belyiDiscrepancy H_hat M0).coeff m = 0 := by
      intro m hm14 hm20
      have hk_lt : m - 14 < 7 := by omega
      have hIsZero : ZPoly3.isZero (ZPolyZ.coeff (14 + (m - 14)) certDelta0Int) = true :=
        List.all_eq_true.mp certDelta0_top_zero (m - 14) (List.mem_range.mpr hk_lt)
      rw [show 14 + (m - 14) = m by omega] at hIsZero
      have hCoeff := congrArg (fun p => p.coeff m) hDelta0_poly
      rw [ZPolyZ.coeff_toPoly, ZPoly3.eval_eq_zero_of_isZero B2 B1 B0 hIsZero,
        Polynomial.coeff_C_mul] at hCoeff
      exact (mul_eq_zero.mp hCoeff.symm).resolve_left (pow_ne_zero 3 hD0C_ne)
    have hC_hat_disc_top :
        ∀ m : ℕ, 14 ≤ m → m ≤ 20 → (belyiDiscrepancy H_hat C_hat).coeff m = 0 := by
      intro m hm14 _
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hDisc_C_hat_deg (by omega))
    have hM0_eq : M0 = C_hat :=
      belyi_monic_deg7_unique hH_hat_deg hH_hat_top hM0_deg hM0_top hC_hat_deg hC_hat_top
        hM0_disc_top hC_hat_disc_top
    have hB1_ne : B1 ≠ 0 := by
      have h0_eq : C0.coeff 0 = (certD0C : K) * C_hat.coeff 0 := by
        rw [hC0_eq, hM0_eq, Polynomial.coeff_C_mul]
      have hDiv := ZPoly3.eval_eq_zero_of_isZero B2 B1 B0 certC0Int_coeff0_div_b1
      rw [ZPoly3.eval_sub, sub_eq_zero, ZPoly3.eval_shiftB1, pow_one] at hDiv
      rw [ZPolyZ.coeff_toPoly, hDiv] at h0_eq
      intro hB1_z
      rw [hB1_z, zero_mul] at h0_eq
      exact mul_ne_zero hD0C_ne hC_hat_c0 h0_eq.symm
    have hRow0 : ∀ idx : ℕ, idx < 4 → ZPoly3.eval B2 B1 B0 (certD0Rows.getD idx []) = 0 := by
      intro idx hidx
      have hRowEq :
          ZPoly3.isZero
            (ZPoly3.sub (ZPolyZ.coeff (13 - idx) certDelta0Int)
              (ZPoly3.smulInt (certD0Conts.getD idx 0) (certD0Rows.getD idx []))) = true :=
        List.all_eq_true.mp certDelta0_rows_eq idx (List.mem_range.mpr hidx)
      have hEval := ZPoly3.eval_eq_zero_of_isZero B2 B1 B0 hRowEq
      rw [ZPoly3.eval_sub, sub_eq_zero, ZPoly3.eval_smulInt] at hEval
      have hDeltaCoeff : ZPoly3.eval B2 B1 B0 (ZPolyZ.coeff (13 - idx) certDelta0Int) = 0 := by
        rw [← ZPolyZ.coeff_toPoly, hDelta0_poly, hM0_eq, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt hDisc_C_hat_deg (by omega)), mul_zero]
      rw [hDeltaCoeff] at hEval
      have hCont_pos : certD0Conts.getD idx 0 > 0 := by
        interval_cases idx <;> decide
      have hCont_ne : ((certD0Conts.getD idx 0 : Int) : K) ≠ 0 := by
        have hInt : certD0Conts.getD idx 0 ≠ 0 := by omega
        exact_mod_cast hInt
      exact (mul_eq_zero.mp hEval.symm).resolve_left hCont_ne
    have hCombA := ZPoly3.eval_eq_zero_of_isZero B2 B1 B0 certB3Zero_elimB2
    rw [ZPoly3.eval_sub, sub_eq_zero, ZPoly3.eval_add, ZPoly3.eval_add, ZPoly3.eval_add,
      ZPoly3.eval_mul, ZPoly3.eval_mul, ZPoly3.eval_mul, ZPoly3.eval_mul,
      hRow0 0 (by decide), hRow0 1 (by decide), hRow0 2 (by decide), hRow0 3 (by decide)] at hCombA
    simp only [mul_zero, add_zero] at hCombA
    have hRhsA_eval : ZPoly3.eval B2 B1 B0 certB3ZeroElimB2Rhs =
        B0 ^ 2 * B1 * B2 * (certDenInv3 : K) := by
      simp only [certB3ZeroElimB2Rhs, ZPoly3.eval_cons, ZPoly3.eval_nil, ZPoly2.eval_cons,
        ZPoly2.eval_nil, ZPoly.eval_cons, ZPoly.eval_nil, Int.cast_zero, zero_add, mul_zero,
        add_zero]
      ring
    rw [hRhsA_eval] at hCombA
    have hDen3_ne : (certDenInv3 : K) ≠ 0 := by
      have hInt : certDenInv3 ≠ 0 := of_decide_eq_true certDenInv3_ne_zero
      exact_mod_cast hInt
    have hB2_zero : B2 = 0 := by
      have h1 : B0 ^ 2 * B1 * B2 = 0 := (mul_eq_zero.mp hCombA.symm).resolve_right hDen3_ne
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (pow_ne_zero 2 hB0_ne) hB1_ne)
    have hCombB := ZPoly3.eval_eq_zero_of_isZero B2 B1 B0 certB3Zero_residual
    rw [ZPoly3.eval_sub, sub_eq_zero, ZPoly3.eval_sub, ZPoly3.eval_mul, ZPoly3.eval_smulZ,
      hRow0 0 (by decide), hRow0 1 (by decide), mul_zero, mul_zero, sub_zero] at hCombB
    have hRhsB_eval : ZPoly3.eval B2 B1 B0 certB3ZeroResidualRhs = B0 ^ 2 * B1 * (certF13C0 : K) := by
      rw [hB2_zero]
      simp only [certB3ZeroResidualRhs, ZPoly3.eval_cons, ZPoly3.eval_nil, ZPoly2.eval_cons,
        ZPoly2.eval_nil, ZPoly.eval_cons, ZPoly.eval_nil, Int.cast_zero, zero_add, zero_mul,
        mul_zero, add_zero]
      ring
    rw [hRhsB_eval] at hCombB
    have hF13_ne : (certF13C0 : K) ≠ 0 := by
      have hInt : certF13C0 ≠ 0 := of_decide_eq_true certF13C0_ne_zero
      exact_mod_cast hInt
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hB0_ne) hB1_ne) hF13_ne hCombB.symm
  -- Step 2: Rescale by B₃ ≠ 0 and extract Macaulay elimination equations
  let b2 : K := (B3 ^ 2)⁻¹ * B2
  let b1 : K := (B3 ^ 3)⁻¹ * B1
  let b0 : K := (B3 ^ 4)⁻¹ * B0
  let H1 : Polynomial K := Polynomial.C (B3 ^ 4)⁻¹ * scaleZ B3 H_hat
  let M1_true : Polynomial K := Polynomial.C (B3 ^ 7)⁻¹ * scaleZ B3 C_hat
  have hH1_deg : H1.natDegree ≤ 4 :=
    natDegree_C_mul_le_of_le _ (natDegree_scaleZ_le B3 hH_hat_deg)
  have hH1_top : H1.coeff 4 = 1 := by
    dsimp [H1]
    rw [Polynomial.coeff_C_mul, coeff_scaleZ, hH_hat_top, mul_one,
      inv_mul_cancel₀ (pow_ne_zero 4 hB3_ne)]
  have hH1_eq : ZPolyZ.toPoly b2 b1 b0 certH1 = H1 := by
    refine eq_of_natDegree_le_four (ZPolyZ_natDegree_toPoly_le b2 b1 b0 (by decide)) hH1_deg
      ?_ ?_ ?_ ?_ ?_
    · rw [ZPolyZ.coeff_toPoly]
      dsimp [H1]
      rw [Polynomial.coeff_C_mul, coeff_scaleZ]
      simp [certH1, ZPolyZ.coeff, b0, B0]
    · rw [ZPolyZ.coeff_toPoly]
      dsimp [H1]
      rw [Polynomial.coeff_C_mul, coeff_scaleZ]
      simp only [certH1, ZPolyZ.coeff, ZPoly3.eval_cons, ZPoly3.eval_nil,
        ZPoly2.eval_cons, ZPoly2.eval_nil, ZPoly.eval_cons, ZPoly.eval_nil, Int.cast_one,
        mul_zero, add_zero, zero_add, mul_one, pow_one]
      dsimp [b1, B1]
      have hB3' : B3 ≠ 0 := hB3_ne
      field_simp [hB3']
    · rw [ZPolyZ.coeff_toPoly]
      dsimp [H1]
      rw [Polynomial.coeff_C_mul, coeff_scaleZ]
      simp only [certH1, ZPolyZ.coeff, ZPoly3.eval_cons, ZPoly3.eval_nil,
        ZPoly2.eval_cons, ZPoly2.eval_nil, ZPoly.eval_cons, ZPoly.eval_nil, Int.cast_one,
        Int.cast_zero, mul_zero, add_zero, zero_add, mul_one]
      dsimp [b2, B2]
      have hB3' : B3 ≠ 0 := hB3_ne
      field_simp [hB3']
    · rw [ZPolyZ.coeff_toPoly]
      dsimp [H1]
      rw [Polynomial.coeff_C_mul, coeff_scaleZ]
      simp only [certH1, ZPolyZ.coeff, ZPoly3.eval_cons, ZPoly3.eval_nil,
        ZPoly2.eval_cons, ZPoly2.eval_nil, ZPoly.eval_cons, ZPoly.eval_nil, Int.cast_one,
        mul_zero, add_zero]
      have hB3' : H_hat.coeff 3 ≠ 0 := hB3_ne
      change 1 = ((H_hat.coeff 3) ^ 4)⁻¹ * ((H_hat.coeff 3) ^ 3 * H_hat.coeff 3)
      field_simp [hB3']
    · rw [ZPolyZ.coeff_toPoly, hH1_top]
      simp [certH1, ZPolyZ.coeff]
  have hM1_true_deg : M1_true.natDegree ≤ 7 :=
    natDegree_C_mul_le_of_le _ (natDegree_scaleZ_le B3 hC_hat_deg)
  have hM1_true_top : M1_true.coeff 7 = 1 := by
    dsimp [M1_true]
    rw [Polynomial.coeff_C_mul, coeff_scaleZ, hC_hat_top, mul_one,
      inv_mul_cancel₀ (pow_ne_zero 7 hB3_ne)]
  have hDisc_M1_true_deg : (belyiDiscrepancy H1 M1_true).natDegree ≤ 4 := by
    dsimp [H1, M1_true]
    rw [belyiDiscrepancy_scaleZ hB3_ne]
    exact natDegree_C_mul_le_of_le _ (natDegree_scaleZ_le B3 hDisc_C_hat_deg)
  have hDC_pos : certDC > 0 := of_decide_eq_true certDC_pos
  have hDC_ne : (certDC : K) ≠ 0 := by
    have hInt : certDC ≠ 0 := by omega
    exact_mod_cast hInt
  let C1_cert : Polynomial K := ZPolyZ.toPoly b2 b1 b0 certCInt
  let M1_cert : Polynomial K := Polynomial.C (certDC : K)⁻¹ * C1_cert
  have hM1_cert_deg : M1_cert.natDegree ≤ 7 :=
    natDegree_C_mul_le_of_le _ (ZPolyZ_natDegree_toPoly_le b2 b1 b0 (by rw [certCInt_len]))
  have hM1_cert_top : M1_cert.coeff 7 = 1 := by
    dsimp [M1_cert, C1_cert]
    rw [Polynomial.coeff_C_mul, ZPolyZ.coeff_toPoly, certCInt_top]
    simp [inv_mul_cancel₀ hDC_ne]
  have hC1_cert_eq : C1_cert = Polynomial.C (certDC : K) * M1_cert := by
    dsimp [M1_cert]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hDC_ne, map_one, one_mul]
  have hDelta1_poly :
      ZPolyZ.toPoly b2 b1 b0 certDeltaInt =
        Polynomial.C ((certDC : K) ^ 3) * belyiDiscrepancy H1 M1_cert := by
    have hG1_poly :
        ZPolyZ.toPoly b2 b1 b0 certGInt = belyiLinOp H1 C1_cert := by
      unfold certGInt belyiLinOp
      rw [ZPolyZ.toPoly_sub, ZPolyZ.toPoly_mul, ZPolyZ.toPoly_smulInt, ZPolyZ.toPoly_mul,
        ZPolyZ.toPoly_deriv, ZPolyZ.toPoly_deriv, hH1_eq]
      push_cast
      ring
    unfold certDeltaInt
    rw [ZPolyZ.toPoly_sub, ZPolyZ.toPoly_smulInt, ZPolyZ.toPoly_shiftX, ZPolyZ.toPoly_mul,
      ZPolyZ.toPoly_smulInt, ZPolyZ.toPoly_mul, ZPolyZ.toPoly_mul, hG1_poly]
    change (certDC : Polynomial K) *
        (Polynomial.X * (belyiLinOp H1 C1_cert * belyiLinOp H1 C1_cert)) -
        ((289 : Int) : Polynomial K) * (C1_cert * (C1_cert * C1_cert)) = _
    rw [hC1_cert_eq]
    have hlhs :
        (certDC : Polynomial K) *
          (Polynomial.X *
            (belyiLinOp H1 (Polynomial.C (certDC : K) * M1_cert) *
              belyiLinOp H1 (Polynomial.C (certDC : K) * M1_cert))) -
          ((289 : Int) : Polynomial K) *
            (Polynomial.C (certDC : K) * M1_cert *
              (Polynomial.C (certDC : K) * M1_cert * (Polynomial.C (certDC : K) * M1_cert))) =
          Polynomial.C (certDC : K) * Polynomial.X *
            (belyiLinOp H1 (Polynomial.C (certDC : K) * M1_cert)) ^ 2 -
            289 * (Polynomial.C (certDC : K) * M1_cert) ^ 3 := by
      rw [Polynomial.C_eq_intCast]
      push_cast
      ring
    rw [hlhs, belyiDiscrepancy_C_mul]
  have hM1_cert_disc_top :
      ∀ m : ℕ, 14 ≤ m → m ≤ 20 → (belyiDiscrepancy H1 M1_cert).coeff m = 0 := by
    intro m hm14 hm20
    have hk_lt : m - 14 < 7 := by omega
    have hIsZero : ZPoly3.isZero (ZPolyZ.coeff (14 + (m - 14)) certDeltaInt) = true :=
      List.all_eq_true.mp certDelta_top_zero (m - 14) (List.mem_range.mpr hk_lt)
    rw [show 14 + (m - 14) = m by omega] at hIsZero
    have hCoeff := congrArg (fun p => p.coeff m) hDelta1_poly
    rw [ZPolyZ.coeff_toPoly, ZPoly3.eval_eq_zero_of_isZero b2 b1 b0 hIsZero,
      Polynomial.coeff_C_mul] at hCoeff
    exact (mul_eq_zero.mp hCoeff.symm).resolve_left (pow_ne_zero 3 hDC_ne)
  have hM1_true_disc_top :
      ∀ m : ℕ, 14 ≤ m → m ≤ 20 → (belyiDiscrepancy H1 M1_true).coeff m = 0 := by
    intro m hm14 _
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt hDisc_M1_true_deg (by omega))
  have hM1_eq : M1_cert = M1_true :=
    belyi_monic_deg7_unique hH1_deg hH1_top hM1_cert_deg hM1_cert_top hM1_true_deg hM1_true_top
      hM1_cert_disc_top hM1_true_disc_top
  have hPrim0 : ∀ idx : ℕ, idx < 7 → ZPoly3.eval b2 b1 b0 (certDeltaPrim.getD idx []) = 0 := by
    intro idx hidx
    have hRowEq :
        ZPoly3.isZero
          (ZPoly3.sub (ZPolyZ.coeff (13 - idx) certDeltaInt)
            (ZPoly3.smulInt (certDeltaCont.getD idx 0) (certDeltaPrim.getD idx []))) = true :=
      List.all_eq_true.mp certDelta_rows_eq idx (List.mem_range.mpr hidx)
    have hEval := ZPoly3.eval_eq_zero_of_isZero b2 b1 b0 hRowEq
    rw [ZPoly3.eval_sub, sub_eq_zero, ZPoly3.eval_smulInt] at hEval
    have hDeltaCoeff : ZPoly3.eval b2 b1 b0 (ZPolyZ.coeff (13 - idx) certDeltaInt) = 0 := by
      rw [← ZPolyZ.coeff_toPoly, hDelta1_poly, hM1_eq, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt hDisc_M1_true_deg (by omega)), mul_zero]
    rw [hDeltaCoeff] at hEval
    have hCont_pos : certDeltaCont.getD idx 0 > 0 := by
      interval_cases idx <;> decide
    have hCont_ne : ((certDeltaCont.getD idx 0 : Int) : K) ≠ 0 := by
      have hInt : certDeltaCont.getD idx 0 ≠ 0 := by omega
      exact_mod_cast hInt
    exact (mul_eq_zero.mp hEval.symm).resolve_left hCont_ne
  have hMacRows0 : ∀ row ∈ certMacaulayRows, ZPoly3.eval b2 b1 b0 row = 0 := by
    intro row hrow
    unfold certMacaulayRows at hrow
    rcases List.mem_map.mp hrow with ⟨s, hs, rfl⟩
    have hlt : 13 - s.1 < 7 :=
      of_decide_eq_true (List.all_eq_true.mp certMacaulayShifts_idx_lt s hs)
    rw [ZPoly3.eval_monomShift, hPrim0 (13 - s.1) hlt, mul_zero]
  have hR1 : ZPoly.eval b2 certElimB2ResultantRow9 = 0 := by
    have h := ZPoly3.eval_eq_zero_of_isZero b2 b1 b0 certMacaulay_elimB2_row9
    rw [ZPoly3.eval_sub, sub_eq_zero, ZPoly3_eval_dotZ_eq_zero b2 b1 b0 _ _ hMacRows0] at h
    simpa using h.symm
  have hR2 : ZPoly.eval b2 certElimB2ResultantRow8 = 0 := by
    have h := ZPoly3.eval_eq_zero_of_isZero b2 b1 b0 certMacaulay_elimB2_row8
    rw [ZPoly3.eval_sub, sub_eq_zero, ZPoly3_eval_dotZ_eq_zero b2 b1 b0 _ _ hMacRows0] at h
    simpa using h.symm
  have hP5_zero : ZPoly.eval b2 certP5 = 0 := by
    have h := ZPoly.eval_eq_zero_of_isZero b2 certBezout_P5
    rw [ZPoly.eval_sub, sub_eq_zero, ZPoly.eval_add, ZPoly.eval_mul, ZPoly.eval_mul,
      hR1, hR2, mul_zero, mul_zero, add_zero, ZPoly.eval_smul] at h
    have hNP_pos : certNP > 0 := of_decide_eq_true certNP_pos
    have hNP_ne : (certNP : K) ≠ 0 := by
      have hInt : certNP ≠ 0 := by omega
      exact_mod_cast hInt
    exact (mul_eq_zero.mp h.symm).resolve_left hNP_ne
  have hb1_phi : (certN1 : K) * b1 = ZPoly.eval b2 certPhi1 := by
    have hLin := ZPoly3.eval_eq_zero_of_isZero b2 b1 b0 certMacaulay_b1
    rw [ZPoly3.eval_sub, sub_eq_zero, ZPoly3_eval_dotZ_eq_zero b2 b1 b0 _ _ hMacRows0] at hLin
    have hLin' : ZPoly.eval b2 certD1P + b1 * ZPoly.eval b2 certA1P = 0 := by
      simpa using hLin.symm
    have hBa := ZPoly.eval_eq_zero_of_isZero b2 certBezout_b1_a
    rw [ZPoly.eval_sub, sub_eq_zero, ZPoly.eval_add, ZPoly.eval_mul, ZPoly.eval_mul,
      hP5_zero, mul_zero, add_zero] at hBa
    have hBa' : ZPoly.eval b2 certU1 * ZPoly.eval b2 certA1P = (certN1 : K) := by
      simpa using hBa
    have hBd := ZPoly.eval_eq_zero_of_isZero b2 certBezout_b1_d
    rw [ZPoly.eval_add, ZPoly.eval_add, ZPoly.eval_mul, ZPoly.eval_mul, hP5_zero,
      mul_zero, add_zero] at hBd
    linear_combination ZPoly.eval b2 certU1 * hLin' - hBd - b1 * hBa'
  have hb0_phi : (certN0 : K) * b0 = ZPoly.eval b2 certPhi0 := by
    have hLin := ZPoly3.eval_eq_zero_of_isZero b2 b1 b0 certMacaulay_b0
    rw [ZPoly3.eval_sub, sub_eq_zero, ZPoly3_eval_dotZ_eq_zero b2 b1 b0 _ _ hMacRows0] at hLin
    have hLin' : ZPoly.eval b2 certD0P + b0 * ZPoly.eval b2 certA0P = 0 := by
      simpa using hLin.symm
    have hBa := ZPoly.eval_eq_zero_of_isZero b2 certBezout_b0_a
    rw [ZPoly.eval_sub, sub_eq_zero, ZPoly.eval_add, ZPoly.eval_mul, ZPoly.eval_mul,
      hP5_zero, mul_zero, add_zero] at hBa
    have hBa' : ZPoly.eval b2 certU0 * ZPoly.eval b2 certA0P = (certN0 : K) := by
      simpa using hBa
    have hBd := ZPoly.eval_eq_zero_of_isZero b2 certBezout_b0_d
    rw [ZPoly.eval_add, ZPoly.eval_add, ZPoly.eval_mul, ZPoly.eval_mul, hP5_zero,
      mul_zero, add_zero] at hBd
    linear_combination ZPoly.eval b2 certU0 * hLin' - hBd - b0 * hBa'
  -- Step 3: Construct w ∈ K and verify quintic equation and inverse b₂ = certB2InW(w) / certDenB2W
  have hDenW_pos : certDenWB2 > 0 := of_decide_eq_true certDenWB2_pos
  have hDenW_ne : (certDenWB2 : K) ≠ 0 := by
    have hInt : certDenWB2 ≠ 0 := by omega
    exact_mod_cast hInt
  let W0 : K := ZPoly.eval b2 certWInB2
  let w : K := (certDenWB2 : K)⁻¹ * W0
  have hW0_eq : W0 = (certDenWB2 : K) * w := by
    dsimp [w]
    rw [← mul_assoc, mul_inv_cancel₀ hDenW_ne, one_mul]
  have hw_quintic : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0 := by
    have hPw := ZPoly.eval_eq_zero_of_isZero b2 certPw_from_P5
    simp only [ZPoly.eval_sub, ZPoly.eval_add, ZPoly.eval_mul, ZPoly.eval_smul,
      ZPoly_eval_zpolyPow, hP5_zero, mul_zero, sub_zero, ZPoly.eval_cons, ZPoly.eval_nil,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hPw
    have hPw' :
        W0 ^ 5 - (certDenWB2 : K) * W0 ^ 4 + 3 * (certDenWB2 : K) ^ 2 * W0 ^ 3 +
          3 * (certDenWB2 : K) ^ 3 * W0 ^ 2 + 26 * (certDenWB2 : K) ^ 5 = 0 := by
      dsimp [W0]
      linear_combination hPw
    rw [hW0_eq] at hPw'
    have hFactor :
        ((certDenWB2 : K) * w) ^ 5 - (certDenWB2 : K) * ((certDenWB2 : K) * w) ^ 4 +
          3 * (certDenWB2 : K) ^ 2 * ((certDenWB2 : K) * w) ^ 3 +
          3 * (certDenWB2 : K) ^ 3 * ((certDenWB2 : K) * w) ^ 2 +
          26 * (certDenWB2 : K) ^ 5 =
          (certDenWB2 : K) ^ 5 * (w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26) := by ring
    rw [hFactor] at hPw'
    exact (mul_eq_zero.mp hPw').resolve_left (pow_ne_zero 5 hDenW_ne)
  have hb2_in_w : Qw.eval w certB2InW = (certDenB2W : K) * b2 := by
    have hBw := ZPoly.eval_eq_zero_of_isZero b2 certB2_from_w
    simp only [ZPoly.eval_sub, ZPoly.eval_add, ZPoly.eval_mul, ZPoly.eval_smul,
      ZPoly_eval_zpolyPow, hP5_zero, mul_zero, sub_zero, ZPoly.eval_cons, ZPoly.eval_nil,
      Int.cast_mul, Int.cast_pow, Int.cast_zero, zero_add] at hBw
    have hBw' :
        (certB2InW.c0 : K) * (certDenWB2 : K) ^ 4 +
          (certB2InW.c1 : K) * (certDenWB2 : K) ^ 3 * W0 +
          ((certB2InW.c2 : K) * (certDenWB2 : K) ^ 2 * W0 ^ 2 +
            ((certB2InW.c3 : K) * (certDenWB2 : K) * W0 ^ 3 +
              (certB2InW.c4 : K) * W0 ^ 4)) -
          b2 * ((certDenB2W : K) * (certDenWB2 : K) ^ 4) = 0 := by
      dsimp [W0]
      linear_combination hBw
    rw [hW0_eq] at hBw'
    have hFactor :
        (certB2InW.c0 : K) * (certDenWB2 : K) ^ 4 +
          (certB2InW.c1 : K) * (certDenWB2 : K) ^ 3 * ((certDenWB2 : K) * w) +
          ((certB2InW.c2 : K) * (certDenWB2 : K) ^ 2 * ((certDenWB2 : K) * w) ^ 2 +
            ((certB2InW.c3 : K) * (certDenWB2 : K) * ((certDenWB2 : K) * w) ^ 3 +
              (certB2InW.c4 : K) * ((certDenWB2 : K) * w) ^ 4)) -
          b2 * ((certDenB2W : K) * (certDenWB2 : K) ^ 4) =
          (certDenWB2 : K) ^ 4 * (Qw.eval w certB2InW - (certDenB2W : K) * b2) := by
      unfold Qw.eval
      ring
    rw [hFactor] at hBw'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hBw').resolve_left (pow_ne_zero 4 hDenW_ne))
  -- Step 4: Rescale by γ = B₃ / sc and match (C_γ, G_γ) to (certCs, certGs)
  let sc : K := Qw.eval w certScNum4
  have hSc_ne : sc ≠ 0 := by
    have hInv := congrArg (Qw.eval w) certSc_inv
    rw [Qw.eval_mul hw_quintic, Qw.eval_ofInt] at hInv
    have hPos : certDenScInv > 0 := of_decide_eq_true certDenScInv_pos
    have hDen_ne : (certDenScInv : K) ≠ 0 := by
      have hInt : certDenScInv ≠ 0 := by omega
      exact_mod_cast hInt
    intro hSc0
    rw [show Qw.eval w certScNum4 = sc from rfl, hSc0, zero_mul] at hInv
    exact hDen_ne hInv.symm
  let γ : K := sc⁻¹ * B3
  have hγ_ne : γ ≠ 0 := mul_ne_zero (inv_ne_zero hSc_ne) hB3_ne
  let H_γ : Polynomial K := Polynomial.C (γ ^ 4)⁻¹ * scaleZ γ H_hat
  let C_γ : Polynomial K := Polynomial.C (γ ^ 7)⁻¹ * scaleZ γ C_hat
  have hH_γ_deg : H_γ.natDegree ≤ 4 :=
    natDegree_C_mul_le_of_le _ (natDegree_scaleZ_le γ hH_hat_deg)
  have hH_γ_top : H_γ.coeff 4 = 1 := by
    dsimp [H_γ]
    rw [Polynomial.coeff_C_mul, coeff_scaleZ, hH_hat_top, mul_one,
      inv_mul_cancel₀ (pow_ne_zero 4 hγ_ne)]
  have hDenB2W_ne : (certDenB2W : K) ≠ 0 := by
    have hPos : certDenB2W > 0 := of_decide_eq_true certDenB2W_pos
    have hInt : certDenB2W ≠ 0 := by omega
    exact_mod_cast hInt
  have hN1_ne : (certN1 : K) ≠ 0 := by
    have hPos : certN1 > 0 := of_decide_eq_true certN1_pos
    have hInt : certN1 ≠ 0 := by omega
    exact_mod_cast hInt
  have hN0_ne : (certN0 : K) ≠ 0 := by
    have hPos : certN0 > 0 := of_decide_eq_true certN0_pos
    have hInt : certN0 ≠ 0 := by omega
    exact_mod_cast hInt
  have hHs4_eq : QwPoly.toPoly w certHs4 = H_γ := by
    refine eq_of_natDegree_le_four
      (QwPoly_natDegree_toPoly_le w (by rw [certHs4_len])) hH_γ_deg ?_ ?_ ?_ ?_ ?_
    · rw [QwPoly.coeff_toPoly]
      have hc0_cert := congrArg (Qw.eval w) certHs4_c0
      rw [Qw.eval_mul hw_quintic, Qw.eval_pow hw_quintic,
        Qw_eval_evalZPolyDeg4InQw hw_quintic hb2_in_w (of_decide_eq_true certPhi0_len),
        Qw.eval_smul, Int.cast_mul, Int.cast_pow, ← hb0_phi] at hc0_cert
      dsimp [H_γ, γ, b0, B0] at hc0_cert ⊢
      rw [Polynomial.coeff_C_mul, coeff_scaleZ]
      change sc ^ 4 * ((certDenB2W : K) ^ 4 * ((certN0 : K) * ((B3 ^ 4)⁻¹ * H_hat.coeff 0))) =
        (certN0 : K) * (certDenB2W : K) ^ 4 * Qw.eval w (QwPoly.coeff 0 certHs4) at hc0_cert
      have hMul :
          (certN0 : K) * (certDenB2W : K) ^ 4 * Qw.eval w (QwPoly.coeff 0 certHs4) =
            (certN0 : K) * (certDenB2W : K) ^ 4 *
              (((sc⁻¹ * B3) ^ 4)⁻¹ * ((sc⁻¹ * B3) ^ 0 * H_hat.coeff 0)) := by
        rw [← hc0_cert]
        field_simp [hSc_ne, hB3_ne]
      exact mul_left_cancel₀ (mul_ne_zero hN0_ne (pow_ne_zero 4 hDenB2W_ne)) hMul
    · rw [QwPoly.coeff_toPoly]
      have hc1_cert := congrArg (Qw.eval w) certHs4_c1
      rw [Qw.eval_mul hw_quintic, Qw.eval_pow hw_quintic,
        Qw_eval_evalZPolyDeg4InQw hw_quintic hb2_in_w (of_decide_eq_true certPhi1_len),
        Qw.eval_smul, Int.cast_mul, Int.cast_pow, ← hb1_phi] at hc1_cert
      dsimp [H_γ, γ, b1, B1] at hc1_cert ⊢
      rw [Polynomial.coeff_C_mul, coeff_scaleZ]
      change sc ^ 3 * ((certDenB2W : K) ^ 4 * ((certN1 : K) * ((B3 ^ 3)⁻¹ * H_hat.coeff 1))) =
        (certN1 : K) * (certDenB2W : K) ^ 4 * Qw.eval w (QwPoly.coeff 1 certHs4) at hc1_cert
      have hMul :
          (certN1 : K) * (certDenB2W : K) ^ 4 * Qw.eval w (QwPoly.coeff 1 certHs4) =
            (certN1 : K) * (certDenB2W : K) ^ 4 *
              (((sc⁻¹ * B3) ^ 4)⁻¹ * ((sc⁻¹ * B3) ^ 1 * H_hat.coeff 1)) := by
        rw [← hc1_cert]
        field_simp [hSc_ne, hB3_ne]
      exact mul_left_cancel₀ (mul_ne_zero hN1_ne (pow_ne_zero 4 hDenB2W_ne)) hMul
    · rw [QwPoly.coeff_toPoly]
      have hc2_cert := congrArg (Qw.eval w) certHs4_c2
      rw [Qw.eval_mul hw_quintic, Qw.eval_pow hw_quintic, hb2_in_w, Qw.eval_smul] at hc2_cert
      dsimp [H_γ, γ, b2, B2] at hc2_cert ⊢
      rw [Polynomial.coeff_C_mul, coeff_scaleZ]
      change sc ^ 2 * ((certDenB2W : K) * ((B3 ^ 2)⁻¹ * H_hat.coeff 2)) =
        (certDenB2W : K) * Qw.eval w (QwPoly.coeff 2 certHs4) at hc2_cert
      have hMul :
          (certDenB2W : K) * Qw.eval w (QwPoly.coeff 2 certHs4) =
            (certDenB2W : K) * (((sc⁻¹ * B3) ^ 4)⁻¹ * ((sc⁻¹ * B3) ^ 2 * H_hat.coeff 2)) := by
        rw [← hc2_cert]
        field_simp [hSc_ne, hB3_ne]
      exact mul_left_cancel₀ hDenB2W_ne hMul
    · rw [QwPoly.coeff_toPoly, certHs4_c3]
      dsimp [H_γ, γ, B3]
      rw [Polynomial.coeff_C_mul, coeff_scaleZ]
      change sc = ((sc⁻¹ * H_hat.coeff 3) ^ 4)⁻¹ * ((sc⁻¹ * H_hat.coeff 3) ^ 3 * H_hat.coeff 3)
      have hB3_ne' : H_hat.coeff 3 ≠ 0 := hB3_ne
      field_simp [hSc_ne, hB3_ne']
    · rw [QwPoly.coeff_toPoly, certHs4_c4, Qw.eval_ofInt, Int.cast_one, hH_γ_top]
  have hC_γ_deg : C_γ.natDegree ≤ 7 :=
    natDegree_C_mul_le_of_le _ (natDegree_scaleZ_le γ hC_hat_deg)
  have hC_γ_top : C_γ.coeff 7 = 1 := by
    dsimp [C_γ]
    rw [Polynomial.coeff_C_mul, coeff_scaleZ, hC_hat_top, mul_one,
      inv_mul_cancel₀ (pow_ne_zero 7 hγ_ne)]
  let Cs_poly : Polynomial K := QwPoly.toPoly w certCs
  let Gs_poly : Polynomial K := QwPoly.toPoly w certGs
  have hCs_deg : Cs_poly.natDegree ≤ 7 :=
    QwPoly_natDegree_toPoly_le w (by rw [certCs_len])
  have hCs_top : Cs_poly.coeff 7 = 1 := by
    dsimp [Cs_poly]
    rw [QwPoly.coeff_toPoly, certCs_monic, Qw.eval_ofInt, Int.cast_one]
  have hGs_rel :
      belyiLinOp H_γ Cs_poly = Polynomial.C (-17 : K) * Gs_poly := by
    have h0 := QwPoly.toPoly_eq_zero_of_isZero w certGs_from_Cs_Hs4
    rw [QwPoly.toPoly_sub, sub_eq_zero, QwPoly.toPoly_smulInt, QwPoly.toPoly_sub,
      QwPoly.toPoly_mul hw_quintic, QwPoly.toPoly_smulInt, QwPoly.toPoly_mul hw_quintic,
      QwPoly.toPoly_deriv, QwPoly.toPoly_deriv, hHs4_eq] at h0
    unfold belyiLinOp
    dsimp [Cs_poly, Gs_poly] at h0 ⊢
    calc
      QwPoly.toPoly w certCs * Polynomial.derivative H_γ -
          3 * Polynomial.derivative (QwPoly.toPoly w certCs) * H_γ
        = ((-17 : Int) : Polynomial K) * QwPoly.toPoly w certGs := by
            push_cast at h0 ⊢
            linear_combination -h0
      _ = Polynomial.C (-17 : K) * QwPoly.toPoly w certGs := by
            simp only [map_neg, map_ofNat]
            push_cast
            ring
  have hCs_disc_top :
      ∀ m : ℕ, 14 ≤ m → m ≤ 20 → (belyiDiscrepancy H_γ Cs_poly).coeff m = 0 := by
    intro m hm14 hm20
    unfold belyiDiscrepancy
    rw [hGs_rel]
    have hrew :
        Polynomial.X * (Polynomial.C (-17 : K) * Gs_poly) ^ 2 - 289 * Cs_poly ^ 3 =
          Polynomial.C (289 : K) *
            (QwPoly.toPoly w
              (QwPoly.sub (QwPoly.shiftX (QwPoly.mul certGs certGs))
                (QwPoly.mul certCs (QwPoly.mul certCs certCs)))) := by
      rw [QwPoly.toPoly_sub, QwPoly.toPoly_shiftX, QwPoly.toPoly_mul hw_quintic,
        QwPoly.toPoly_mul hw_quintic, QwPoly.toPoly_mul hw_quintic]
      dsimp [Cs_poly, Gs_poly]
      simp only [map_neg, map_ofNat]
      ring
    rw [hrew, Polynomial.coeff_C_mul, QwPoly.coeff_toPoly]
    have hk_lt : m - 5 < 16 := by omega
    have hZero :
        (QwPoly.coeff (5 + (m - 5))
          (QwPoly.sub (QwPoly.shiftX (QwPoly.mul certGs certGs))
            (QwPoly.mul certCs (QwPoly.mul certCs certCs))) == Qw.zero) = true :=
      List.all_eq_true.mp certBelyi_Cs_Gs_top_zero (m - 5) (List.mem_range.mpr hk_lt)
    rw [show 5 + (m - 5) = m by omega, beq_iff_eq] at hZero
    rw [hZero, Qw.eval_zero, mul_zero]
  have hC_γ_disc_top :
      ∀ m : ℕ, 14 ≤ m → m ≤ 20 → (belyiDiscrepancy H_γ C_γ).coeff m = 0 := by
    intro m hm14 _
    have hDeg : (belyiDiscrepancy H_γ C_γ).natDegree ≤ 4 := by
      dsimp [H_γ, C_γ]
      rw [belyiDiscrepancy_scaleZ hγ_ne]
      exact natDegree_C_mul_le_of_le _ (natDegree_scaleZ_le γ hDisc_C_hat_deg)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hDeg (by omega))
  have hC_γ_eq_Cs : C_γ = Cs_poly :=
    belyi_monic_deg7_unique hH_γ_deg hH_γ_top hC_γ_deg hC_γ_top hCs_deg hCs_top
      hC_γ_disc_top hCs_disc_top
  refine ⟨w, γ, hw_quintic, hγ_ne, ?_, ?_⟩
  · have hC_scale :
        Polynomial.C (C.coeff 7 * γ ^ 7)⁻¹ * scaleZ γ C = C_γ := by
      dsimp [C_γ, C_hat, c7]
      rw [map_mul, scaleZ_C, ← mul_assoc, ← Polynomial.C_mul, mul_inv_rev, mul_comm (γ ^ 7)⁻¹]
    rw [hC_scale, hC_γ_eq_Cs]
  · have hLin_γ :
        belyiLinOp H_γ C_γ =
          Polynomial.C (-17 : K) * (Polynomial.C (G.coeff 10 * γ ^ 10)⁻¹ * scaleZ γ G) := by
      dsimp [H_γ, C_γ]
      rw [belyiLinOp_scaleZ hγ_ne, hLin_C_hat, map_mul, scaleZ_C, ← mul_assoc, ← Polynomial.C_mul]
      have hScalar :
          (γ ^ 10)⁻¹ * (-17 * g10⁻¹) = (-17 : K) * (G.coeff 10 * γ ^ 10)⁻¹ := by
        dsimp [g10]
        field_simp [hg10, hγ_ne]
      rw [hScalar, Polynomial.C_mul, mul_assoc]
    rw [hC_γ_eq_Cs, hGs_rel] at hLin_γ
    refine Polynomial.ext fun m => ?_
    have hm := congrArg (fun p => p.coeff m) hLin_γ
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hm
    exact (mul_left_cancel₀ (by norm_num : (-17 : K) ≠ 0) hm).symm

end TopBandClassification

end TruthMines.JacobianConjecture
