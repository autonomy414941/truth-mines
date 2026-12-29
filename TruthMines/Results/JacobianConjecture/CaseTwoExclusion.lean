module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TruthMines.Results.JacobianConjecture.Defs
public import TruthMines.Results.JacobianConjecture.SupportAndPuiseux
public import TruthMines.Results.JacobianConjecture.DarbouxBands
public import TruthMines.Results.JacobianConjecture.QuinticFieldArithmetic
public import TruthMines.Results.JacobianConjecture.BelyiMacaulayCertificates
public import TruthMines.Results.JacobianConjecture.AdjointNullstellensatzCertificates
public import TruthMines.Results.JacobianConjecture.BelyiTopBand


/-!
# Unconditional Characteristic-Zero Exclusion of Case 2 and Negative-Band Forcing in Case 1

Completes the Darboux-band differential elimination for the minimal open planar Jacobian Conjecture
degree pair `(72, 108)` (root-corner `(8, 28)` of Guccione, Guccione, Horruitiner, and Valqui,
`arXiv:2204.14178`, Proposition 4.3) over any field `K` of characteristic zero:

1. **Right-edge Wronskian discriminant locking**: Combining `caseOne_rightEdge_commutation` at
   `x^19` with `G.coeff 10 ≠ 0` from `belyi_top_band_classification` and
   `rightEdge_square_cube_factorization` proves `(8, 15) ∈ supp(P)`, `(12, 21) ∈ supp(Q)`,
   `(12, 24) ∈ supp(Q)`, and the exact discriminant relation `p_{8, 15}^2 = 4 p_{8, 16} p_{8, 14}`.
2. **Middle-band (`w = 3`) 1-parameter classification**: After normalizing `(C, G)` to the universal
   Belyi pair `(certCs, certGs)` over `ℤ[w]/(w^5 - w^4 + 3 w^3 + 3 w^2 + 26)` and rescaling lower
   bands by `β = 2 p_{8, 14} / p_{8, 15}`, the `6 × 17` left-inverse certificate `certU6Int` plus
   degree-`17`, degree-`16`, and Wronskian-ratio uniqueness prove that `(Bn, Fn)` lies in the exact
   1-dimensional affine pencil `(B_0 + t B_1, F_0 + t F_1)` parameterized by `t = Fn.coeff 10`.
3. **Adjoint Nullstellensatz obstruction (`w = 2, 1`)**: Applying the kernel-checked linear
   functional `(certLamInt, certMu0Int, certMu1Int)` over `ℚ(w)` to the coupled `(w = 2, w = 1)`
   differential equations annihilates `Dn'`, `En`, `An' - 8 z^7`, and all positive powers
   `t, t^2, t^3`, leaving the nonzero constant `221⁻² · eval w certS0ScaledQw ≠ 0`. Consequently
   the weight-`(-1)` band `bandPneg1 P` is unconditionally nonzero in Case 1, and Case 2
   (`bandPneg1 P = 0`) has no solution over any characteristic-zero field.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConjecture

section ListAndLinearFunctionalHelpers

private theorem list_map_getD {α β : Type*} (f : α → β) :
    ∀ (l : List α) (c : ℕ) (dα : α) (dβ : β), c < l.length →
      (l.map f).getD c dβ = f (l.getD c dα)
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, _ => rfl
  | _ :: as, c + 1, dα, dβ, h =>
      list_map_getD f as c dα dβ (Nat.lt_of_succ_lt_succ (by simpa using h))

private theorem list_append_getD_left {α : Type*} :
    ∀ (l₁ l₂ : List α) (c : ℕ) (d : α), c < l₁.length →
      (l₁ ++ l₂).getD c d = l₁.getD c d
  | [], _, _, _, h => by simp at h
  | _ :: _, _, 0, _, _ => rfl
  | _ :: as, l₂, c + 1, d, h =>
      list_append_getD_left as l₂ c d (Nat.lt_of_succ_lt_succ (by simpa using h))

private theorem list_append_getD_right {α : Type*} :
    ∀ (l₁ l₂ : List α) (j : ℕ) (d : α),
      (l₁ ++ l₂).getD (l₁.length + j) d = l₂.getD j d
  | [], l₂, j, d => by simp
  | _ :: as, l₂, j, d => by
      simpa [Nat.succ_add] using list_append_getD_right as l₂ j d

private theorem list_range_getD :
    ∀ (n i : ℕ) (d : ℕ), i < n → (List.range n).getD i d = i := by
  intro n i d hi
  have hlen : i < (List.range n).length := by simpa using hi
  rw [List.getD_eq_getElem _ d hlen, List.getElem_range]

private theorem list_map_range_getD {α : Type*} (g : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map g).getD i d = g i := by
  rw [list_map_getD g (List.range n) i 0 d (by simpa using hi), list_range_getD n i 0 hi]

private theorem toPoly_qwMonomZ {R : Type*} [CommRing R] (w : R) :
    ∀ k : ℕ, QwPoly.toPoly w (qwMonomZ k) = Polynomial.X ^ k
  | 0 => by simp [qwMonomZ]
  | k + 1 => by
      have hcons : qwMonomZ (k + 1) = Qw.zero :: qwMonomZ k := rfl
      rw [hcons, QwPoly.toPoly_cons, Qw.eval_zero, map_zero, zero_add,
        toPoly_qwMonomZ w k, pow_succ']

private theorem poly_eq_sum_range_of_natDegree_le {R : Type*} [CommRing R]
    {P : Polynomial R} {d : ℕ} (hP : P.natDegree ≤ d) :
    P = ∑ k ∈ Finset.range (d + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
  refine Polynomial.ext fun m => ?_
  rw [coeff_sum_range_C_mul_X_pow]
  split_ifs with hm
  · rfl
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (by omega))

/-- Linear functional on `Polynomial R` pairing `v : List Qw` (evaluated at `w`) against the
coefficients of `P` at indices `idxs : List ℕ`. -/
noncomputable def evalLinearOnIdxs {R : Type*} [CommRing R] (w : R)
    (v : List Qw) (idxs : List ℕ) (P : Polynomial R) : R :=
  (List.zipWith (fun a m => Qw.eval w a * P.coeff m) v idxs).sum

@[simp]
private theorem evalLinearOnIdxs_nil_left {R : Type*} [CommRing R] (w : R)
    (idxs : List ℕ) (P : Polynomial R) :
    evalLinearOnIdxs w [] idxs P = 0 := rfl

@[simp]
private theorem evalLinearOnIdxs_nil_right {R : Type*} [CommRing R] (w : R)
    (v : List Qw) (P : Polynomial R) :
    evalLinearOnIdxs w v [] P = 0 := by
  cases v <;> rfl

private theorem evalLinearOnIdxs_cons {R : Type*} [CommRing R] (w : R)
    (a : Qw) (as : List Qw) (m : ℕ) (ms : List ℕ) (P : Polynomial R) :
    evalLinearOnIdxs w (a :: as) (m :: ms) P =
      Qw.eval w a * P.coeff m + evalLinearOnIdxs w as ms P := rfl

private theorem eval_dot_map_coeff {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) :
    ∀ (v : List Qw) (idxs : List ℕ) (p : QwPoly),
      Qw.eval w (Qw.dot v (idxs.map (fun m => QwPoly.coeff m p))) =
        evalLinearOnIdxs w v idxs (QwPoly.toPoly w p)
  | [], _, _ => by simp [Qw.dot]
  | _ :: _, [], _ => by simp [Qw.dot]
  | a :: as, m :: ms, p => by
      rw [List.map_cons, Qw.dot, Qw.eval_add, Qw.eval_mul hw, evalLinearOnIdxs_cons,
        QwPoly.coeff_toPoly, eval_dot_map_coeff hw as ms p]

private theorem eval_dot_polyToVec19 {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (v : List Qw) (p : QwPoly) :
    Qw.eval w (Qw.dot v (polyToVec19 p)) =
      evalLinearOnIdxs w v (List.range 19) (QwPoly.toPoly w p) := by
  unfold polyToVec19
  exact eval_dot_map_coeff hw v (List.range 19) p

private theorem evalLinearOnIdxs_zero {R : Type*} [CommRing R] (w : R) :
    ∀ (v : List Qw) (idxs : List ℕ), evalLinearOnIdxs w v idxs 0 = 0
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, m :: ms => by
      rw [evalLinearOnIdxs_cons, Polynomial.coeff_zero, mul_zero, zero_add,
        evalLinearOnIdxs_zero w as ms]

private theorem evalLinearOnIdxs_add {R : Type*} [CommRing R] (w : R) :
    ∀ (v : List Qw) (idxs : List ℕ) (P Q : Polynomial R),
      evalLinearOnIdxs w v idxs (P + Q) =
        evalLinearOnIdxs w v idxs P + evalLinearOnIdxs w v idxs Q
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: as, m :: ms, P, Q => by
      rw [evalLinearOnIdxs_cons, evalLinearOnIdxs_cons, evalLinearOnIdxs_cons,
        Polynomial.coeff_add, evalLinearOnIdxs_add w as ms P Q]
      ring

private theorem evalLinearOnIdxs_sub {R : Type*} [CommRing R] (w : R)
    (v : List Qw) (idxs : List ℕ) (P Q : Polynomial R) :
    evalLinearOnIdxs w v idxs (P - Q) =
      evalLinearOnIdxs w v idxs P - evalLinearOnIdxs w v idxs Q := by
  have h := evalLinearOnIdxs_add w v idxs (P - Q) Q
  rw [sub_add_cancel] at h
  linear_combination -h

private theorem evalLinearOnIdxs_C_mul {R : Type*} [CommRing R] (w : R) (c : R) :
    ∀ (v : List Qw) (idxs : List ℕ) (P : Polynomial R),
      evalLinearOnIdxs w v idxs (Polynomial.C c * P) = c * evalLinearOnIdxs w v idxs P
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: as, m :: ms, P => by
      rw [evalLinearOnIdxs_cons, evalLinearOnIdxs_cons, Polynomial.coeff_C_mul,
        evalLinearOnIdxs_C_mul w c as ms P]
      ring

private theorem evalLinearOnIdxs_sum {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (w : R) (v : List Qw) (idxs : List ℕ) (s : Finset ι) (f : ι → Polynomial R) :
    evalLinearOnIdxs w v idxs (∑ i ∈ s, f i) =
      ∑ i ∈ s, evalLinearOnIdxs w v idxs (f i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp [evalLinearOnIdxs_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, evalLinearOnIdxs_add, ih, Finset.sum_insert ha]

end ListAndLinearFunctionalHelpers

section DifferentialOperatorsAndMiddleBand

/-- Normalized `w = 3` differential operator on `(B, F)`. -/
noncomputable def e3Op {R : Type*} [CommRing R] (Cs Gs B F : Polynomial R) : Polynomial R :=
  Polynomial.X * (B * Polynomial.derivative Gs - 3 * Gs * Polynomial.derivative B) - B * Gs +
    2 * (Cs * Polynomial.derivative F - F * Polynomial.derivative Cs)

/-- Normalized `w = 2` differential operator on `E`. -/
noncomputable def l2EOp {R : Type*} [CommRing R] (Cs E : Polynomial R) : Polynomial R :=
  Polynomial.X * (2 * Cs * Polynomial.derivative E - E * Polynomial.derivative Cs) + Cs * E

/-- Normalized `w = 2` algebraic operator on `A' - 8 z^7`. -/
noncomputable def l2ApOp {R : Type*} [CommRing R] (Gs Ap : Polynomial R) : Polynomial R :=
  -3 * (Polynomial.X * (Gs * Ap))

/-- Normalized `w = 1` differential operator on `E` for fixed `B`. -/
noncomputable def l1EOp {R : Type*} [CommRing R] (B E : Polynomial R) : Polynomial R :=
  Polynomial.X * (B * Polynomial.derivative E - E * Polynomial.derivative B)

/-- Normalized `w = 1` algebraic operator on `A' - 8 z^7` for fixed `F`. -/
noncomputable def l1ApOp {R : Type*} [CommRing R] (F Ap : Polynomial R) : Polynomial R :=
  -2 * (F * Ap)

/-- Bilinear `(B, F)` differential form appearing in the `w = 2` Darboux equation. -/
noncomputable def quadBFOp {R : Type*} [CommRing R] (B F : Polynomial R) : Polynomial R :=
  Polynomial.X * (B * Polynomial.derivative F - 2 * F * Polynomial.derivative B) - B * F

private theorem toPoly_e3OpQw {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (pB pF : QwPoly) :
    QwPoly.toPoly w (e3OpQw pB pF) =
      e3Op (QwPoly.toPoly w certCs) (QwPoly.toPoly w certGs)
        (QwPoly.toPoly w pB) (QwPoly.toPoly w pF) := by
  unfold e3OpQw e3Op
  simp only [QwPoly.toPoly_add, QwPoly.toPoly_sub, QwPoly.toPoly_shiftX,
    QwPoly.toPoly_smulInt, QwPoly.toPoly_mul hw, QwPoly.toPoly_deriv]
  push_cast
  ring

private theorem toPoly_l2EOpQw {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (pE : QwPoly) :
    QwPoly.toPoly w (l2EOpQw pE) =
      l2EOp (QwPoly.toPoly w certCs) (QwPoly.toPoly w pE) := by
  unfold l2EOpQw l2EOp
  simp only [QwPoly.toPoly_add, QwPoly.toPoly_sub, QwPoly.toPoly_shiftX,
    QwPoly.toPoly_smulInt, QwPoly.toPoly_mul hw, QwPoly.toPoly_deriv]
  push_cast
  ring

private theorem toPoly_l2ApOpQw {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (pAp : QwPoly) :
    QwPoly.toPoly w (l2ApOpQw pAp) =
      l2ApOp (QwPoly.toPoly w certGs) (QwPoly.toPoly w pAp) := by
  unfold l2ApOpQw l2ApOp
  simp only [QwPoly.toPoly_smulInt, QwPoly.toPoly_shiftX, QwPoly.toPoly_mul hw]
  push_cast
  ring

private theorem toPoly_l1EBasisQw {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (pB : QwPoly) (k : ℕ) :
    QwPoly.toPoly w (l1EBasisQw pB k) =
      l1EOp (QwPoly.toPoly w pB) (Polynomial.X ^ k) := by
  unfold l1EBasisQw l1EOp
  simp only [QwPoly.toPoly_shiftX, QwPoly.toPoly_sub, QwPoly.toPoly_mul hw,
    QwPoly.toPoly_deriv, toPoly_qwMonomZ]

private theorem toPoly_l1ApBasisQw {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (pF : QwPoly) (k : ℕ) :
    QwPoly.toPoly w (l1ApBasisQw pF k) =
      l1ApOp (QwPoly.toPoly w pF) (Polynomial.X ^ k) := by
  unfold l1ApBasisQw l1ApOp
  simp only [QwPoly.toPoly_smulInt, QwPoly.toPoly_mul hw, toPoly_qwMonomZ]
  push_cast
  ring

private theorem toPoly_quadBFOpQw {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (pB pF : QwPoly) :
    QwPoly.toPoly w (quadBFOpQw pB pF) =
      quadBFOp (QwPoly.toPoly w pB) (QwPoly.toPoly w pF) := by
  unfold quadBFOpQw quadBFOp
  simp only [QwPoly.toPoly_sub, QwPoly.toPoly_shiftX, QwPoly.toPoly_smulInt,
    QwPoly.toPoly_mul hw, QwPoly.toPoly_deriv]
  push_cast
  ring

private theorem e3Op_zero {R : Type*} [CommRing R] (Cs Gs : Polynomial R) :
    e3Op Cs Gs 0 0 = 0 := by
  unfold e3Op
  simp

private theorem e3Op_add {R : Type*} [CommRing R] (Cs Gs B₁ F₁ B₂ F₂ : Polynomial R) :
    e3Op Cs Gs (B₁ + B₂) (F₁ + F₂) = e3Op Cs Gs B₁ F₁ + e3Op Cs Gs B₂ F₂ := by
  unfold e3Op
  simp only [map_add]
  ring

private theorem e3Op_sub {R : Type*} [CommRing R] (Cs Gs B₁ F₁ B₂ F₂ : Polynomial R) :
    e3Op Cs Gs (B₁ - B₂) (F₁ - F₂) = e3Op Cs Gs B₁ F₁ - e3Op Cs Gs B₂ F₂ := by
  unfold e3Op
  simp only [map_sub]
  ring

private theorem e3Op_C_mul {R : Type*} [CommRing R] (Cs Gs B F : Polynomial R) (c : R) :
    e3Op Cs Gs (Polynomial.C c * B) (Polynomial.C c * F) =
      Polynomial.C c * e3Op Cs Gs B F := by
  unfold e3Op
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  ring

private theorem e3Op_sum_left {R : Type*} [CommRing R] (Cs Gs : Polynomial R)
    (n : ℕ) (f : ℕ → Polynomial R) :
    e3Op Cs Gs (∑ i ∈ Finset.range n, f i) 0 =
      ∑ i ∈ Finset.range n, e3Op Cs Gs (f i) 0 := by
  induction n with
  | zero =>
      simp [e3Op_zero]
  | succ m ih =>
      have h := e3Op_add Cs Gs (∑ i ∈ Finset.range m, f i) 0 (f m) 0
      rw [add_zero] at h
      rw [Finset.sum_range_succ, h, ih, Finset.sum_range_succ]

private theorem e3Op_sum_right {R : Type*} [CommRing R] (Cs Gs : Polynomial R)
    (n : ℕ) (g : ℕ → Polynomial R) :
    e3Op Cs Gs 0 (∑ j ∈ Finset.range n, g j) =
      ∑ j ∈ Finset.range n, e3Op Cs Gs 0 (g j) := by
  induction n with
  | zero =>
      simp [e3Op_zero]
  | succ m ih =>
      have h := e3Op_add Cs Gs 0 (∑ j ∈ Finset.range m, g j) 0 (g m)
      rw [add_zero] at h
      rw [Finset.sum_range_succ, h, ih, Finset.sum_range_succ]

private theorem certM3Basis17_length : certM3Basis17.length = 17 := by
  unfold certM3Basis17
  simp

private theorem certM3Basis17_getD_left {i : ℕ} (hi : i < 7) :
    certM3Basis17.getD i [] = e3OpQw (qwMonomZ i) [] := by
  unfold certM3Basis17
  rw [List.append_assoc,
    list_append_getD_left _ _ i [] (by simpa using hi),
    list_map_range_getD _ 7 i [] hi]

private theorem certM3Basis17_getD_mid {j : ℕ} (hj : j < 9) :
    certM3Basis17.getD (7 + j) [] = e3OpQw [] (qwMonomZ (j + 1)) := by
  unfold certM3Basis17
  rw [List.append_assoc]
  change
    (((List.range 7).map (fun i => e3OpQw (qwMonomZ i) [])) ++
      (((List.range 9).map (fun j => e3OpQw [] (qwMonomZ (j + 1)))) ++
        [e3OpQw [] (qwMonomZ 11)])).getD
      (((List.range 7).map (fun i => e3OpQw (qwMonomZ i) [])).length + j) [] = _
  rw [list_append_getD_right,
    list_append_getD_left _ _ j [] (by simpa using hj),
    list_map_range_getD _ 9 j [] hj]

private theorem certM3Basis17_getD_last :
    certM3Basis17.getD 16 [] = e3OpQw [] (qwMonomZ 11) := by
  unfold certM3Basis17
  change
    ((((List.range 7).map (fun i => e3OpQw (qwMonomZ i) [])) ++
        ((List.range 9).map (fun j => e3OpQw [] (qwMonomZ (j + 1))))) ++
      [e3OpQw [] (qwMonomZ 11)]).getD
      ((((List.range 7).map (fun i => e3OpQw (qwMonomZ i) [])) ++
          ((List.range 9).map (fun j => e3OpQw [] (qwMonomZ (j + 1))))).length + 0) [] = _
  rw [list_append_getD_right]
  rfl

private theorem wronskian_eq_zero_imp_eq_zero {K : Type*} [Field K] [CharZero K]
    {Cs ΔF : Polynomial K}
    (hCs0 : Cs.coeff 0 ≠ 0) (hΔF0 : ΔF.coeff 0 = 0)
    (hW : Cs * Polynomial.derivative ΔF - ΔF * Polynomial.derivative Cs = 0) :
    ΔF = 0 := by
  suffices hAll : ∀ k : ℕ, ΔF.coeff k = 0 by
    refine Polynomial.ext fun k => ?_
    rw [hAll k, Polynomial.coeff_zero]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero => exact hΔF0
      | succ m =>
          have hm := congrArg (fun p => p.coeff m) hW
          rw [Polynomial.coeff_sub, Polynomial.coeff_zero] at hm
          have hRight : (ΔF * Polynomial.derivative Cs).coeff m = 0 := by
            rw [Polynomial.coeff_mul]
            refine Finset.sum_eq_zero fun p hp => ?_
            rw [Finset.mem_antidiagonal] at hp
            rw [ih p.1 (by omega), zero_mul]
          have hLeft :
              (Cs * Polynomial.derivative ΔF).coeff m =
                Cs.coeff 0 * (ΔF.coeff (m + 1) * ((m + 1 : ℕ) : K)) := by
            rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, m)]
            · simp only [Polynomial.coeff_derivative]
              push_cast
              rfl
            · intro p hp hne
              rw [Finset.mem_antidiagonal] at hp
              have hp2_lt : p.2 + 1 < m + 1 := by
                have hp1_ne : p.1 ≠ 0 := by
                  intro h0
                  apply hne
                  ext
                  · exact h0
                  · omega
                omega
              rw [Polynomial.coeff_derivative, ih (p.2 + 1) hp2_lt, zero_mul, mul_zero]
            · intro hnot
              exfalso
              apply hnot
              rw [Finset.mem_antidiagonal, zero_add]
          rw [hLeft, hRight, sub_zero] at hm
          have hprod := (mul_eq_zero.mp hm).resolve_left hCs0
          have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          exact (mul_eq_zero.mp hprod).resolve_right hm1_ne

/-- Homogeneous uniqueness of the normalized `w = 3` differential equation on the 17-dimensional
complement of `(B.coeff 7, F.coeff 10)` with `F.coeff 0 = 0`. -/
theorem e3Op_homogeneous_unique {K : Type*} [Field K] [CharZero K] {w : K}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0)
    {ΔB ΔF : Polynomial K}
    (hΔB_deg : ΔB.natDegree ≤ 6)
    (hΔF_deg : ΔF.natDegree ≤ 11)
    (hΔF_c0 : ΔF.coeff 0 = 0)
    (hΔF_c10 : ΔF.coeff 10 = 0)
    (hHom : e3Op (QwPoly.toPoly w certCs) (QwPoly.toPoly w certGs) ΔB ΔF = 0) :
    ΔB = 0 ∧ ΔF = 0 := by
  classical
  generalize hCs_def : QwPoly.toPoly w certCs = Cs at hHom
  generalize hGs_def : QwPoly.toPoly w certGs = Gs at hHom
  have hCs_deg : Cs.natDegree ≤ 7 := by
    rw [← hCs_def]
    exact QwPoly_natDegree_toPoly_le w (by rw [certCs_len])
  have hCs_top : Cs.coeff 7 = 1 := by
    rw [← hCs_def, QwPoly.coeff_toPoly, certCs_monic, Qw.eval_ofInt, Int.cast_one]
  have hGs_deg : Gs.natDegree ≤ 10 := by
    rw [← hGs_def]
    exact QwPoly_natDegree_toPoly_le w (by rw [certGs_len])
  have hGs_top : Gs.coeff 10 = 1 := by
    rw [← hGs_def, QwPoly.coeff_toPoly, certGs_monic, Qw.eval_ofInt, Int.cast_one]
  have hCs0_ne : Cs.coeff 0 ≠ 0 := by
    have hinv := congrArg (Qw.eval w) certCs0_inv
    rw [Qw.eval_mul hw, Qw.eval_ofInt, ← QwPoly.coeff_toPoly, hCs_def] at hinv
    have hden_ne : (certDenCs0Inv : K) ≠ 0 := by
      exact_mod_cast ne_of_gt (of_decide_eq_true certDenCs0Inv_pos)
    intro h0
    rw [h0, zero_mul] at hinv
    exact hden_ne hinv.symm
  have hSc_ne : Qw.eval w certScNum4 ≠ 0 := by
    have hinv := congrArg (Qw.eval w) certSc_inv
    rw [Qw.eval_mul hw, Qw.eval_ofInt] at hinv
    have hden_ne : (certDenScInv : K) ≠ 0 := by
      exact_mod_cast ne_of_gt (of_decide_eq_true certDenScInv_pos)
    intro h0
    rw [h0, zero_mul] at hinv
    exact hden_ne hinv.symm
  have hDU6_ne : (certDU6 : K) ≠ 0 := by
    exact_mod_cast ne_of_gt (of_decide_eq_true certDU6_pos)
  have hDiag_ne : (certDU6 : K) * (Qw.eval w certScNum4) ^ 10 ≠ 0 :=
    mul_ne_zero hDU6_ne (pow_ne_zero 10 hSc_ne)
  have hΔB_exp :
      ΔB = ∑ i ∈ Finset.range 7, Polynomial.C (ΔB.coeff i) * Polynomial.X ^ i :=
    poly_eq_sum_range_of_natDegree_le hΔB_deg
  have hΔF_exp :
      ΔF =
        (∑ j ∈ Finset.range 9, Polynomial.C (ΔF.coeff (j + 1)) * Polynomial.X ^ (j + 1)) +
          Polynomial.C (ΔF.coeff 11) * Polynomial.X ^ 11 := by
    refine Polynomial.ext fun m => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm0 : m = 0
    · subst hm0
      rw [hΔF_c0, Finset.sum_eq_zero (fun j _ => by simp)]
      simp
    · by_cases hm9 : m ≤ 9
      · rw [Finset.sum_eq_single (m - 1)]
        · have hm_eq : m - 1 + 1 = m := by omega
          simp [hm_eq, show ¬ (m = 11) by omega]
        · intro j _ hne
          have hnej : ¬ (m = j + 1) := by omega
          simp [hnej]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_range.mpr (by omega))
      · rw [Finset.sum_eq_zero (fun j hj => by
          have := Finset.mem_range.mp hj
          have hnej : ¬ (m = j + 1) := by omega
          simp [hnej]), zero_add]
        by_cases hm10 : m = 10
        · subst hm10
          simp [hΔF_c10]
        · by_cases hm11 : m = 11
          · subst hm11
            simp
          · simp only [hm11, ↓reduceIte]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hΔF_deg (by omega))
  have hE3_decomp :
      e3Op Cs Gs ΔB ΔF =
        (∑ i ∈ Finset.range 7,
          Polynomial.C (ΔB.coeff i) * e3Op Cs Gs (Polynomial.X ^ i) 0) +
        (∑ j ∈ Finset.range 9,
          Polynomial.C (ΔF.coeff (j + 1)) * e3Op Cs Gs 0 (Polynomial.X ^ (j + 1))) +
        Polynomial.C (ΔF.coeff 11) * e3Op Cs Gs 0 (Polynomial.X ^ 11) := by
    conv_lhs => rw [hΔB_exp, hΔF_exp]
    have hsplit1 :
        e3Op Cs Gs
          (∑ i ∈ Finset.range 7, Polynomial.C (ΔB.coeff i) * Polynomial.X ^ i)
          ((∑ j ∈ Finset.range 9, Polynomial.C (ΔF.coeff (j + 1)) * Polynomial.X ^ (j + 1)) +
            Polynomial.C (ΔF.coeff 11) * Polynomial.X ^ 11) =
        e3Op Cs Gs (∑ i ∈ Finset.range 7, Polynomial.C (ΔB.coeff i) * Polynomial.X ^ i) 0 +
        e3Op Cs Gs 0
          ((∑ j ∈ Finset.range 9, Polynomial.C (ΔF.coeff (j + 1)) * Polynomial.X ^ (j + 1)) +
            Polynomial.C (ΔF.coeff 11) * Polynomial.X ^ 11) := by
      have h := e3Op_add Cs Gs
        (∑ i ∈ Finset.range 7, Polynomial.C (ΔB.coeff i) * Polynomial.X ^ i) 0
        0 ((∑ j ∈ Finset.range 9, Polynomial.C (ΔF.coeff (j + 1)) * Polynomial.X ^ (j + 1)) +
            Polynomial.C (ΔF.coeff 11) * Polynomial.X ^ 11)
      rw [add_zero, zero_add] at h
      exact h
    have hsplit2 :
        e3Op Cs Gs 0
          ((∑ j ∈ Finset.range 9, Polynomial.C (ΔF.coeff (j + 1)) * Polynomial.X ^ (j + 1)) +
            Polynomial.C (ΔF.coeff 11) * Polynomial.X ^ 11) =
        e3Op Cs Gs 0
          (∑ j ∈ Finset.range 9, Polynomial.C (ΔF.coeff (j + 1)) * Polynomial.X ^ (j + 1)) +
        e3Op Cs Gs 0 (Polynomial.C (ΔF.coeff 11) * Polynomial.X ^ 11) := by
      have h := e3Op_add Cs Gs 0
        (∑ j ∈ Finset.range 9, Polynomial.C (ΔF.coeff (j + 1)) * Polynomial.X ^ (j + 1))
        0 (Polynomial.C (ΔF.coeff 11) * Polynomial.X ^ 11)
      rw [add_zero] at h
      exact h
    rw [hsplit1, hsplit2, e3Op_sum_left, e3Op_sum_right, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hc := e3Op_C_mul Cs Gs (Polynomial.X ^ i) 0 (ΔB.coeff i)
      rw [mul_zero] at hc
      exact hc
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hc := e3Op_C_mul Cs Gs 0 (Polynomial.X ^ (j + 1)) (ΔF.coeff (j + 1))
      rw [mul_zero] at hc
      exact hc
    · have hc := e3Op_C_mul Cs Gs 0 (Polynomial.X ^ 11) (ΔF.coeff 11)
      rw [mul_zero] at hc
      exact hc
  have hU6_entry : ∀ r c : ℕ, r < 6 → c < 17 →
      evalLinearOnIdxs w (certU6Int.getD r []) certPivotRows17
        (QwPoly.toPoly w (certM3Basis17.getD c [])) =
        if r = c then (certDU6 : K) * (Qw.eval w certScNum4) ^ 10 else 0 := by
    intro r c hr hc
    have hRow := List.all_eq_true.mp certU6_left_inv r (List.mem_range.mpr hr)
    have hCol := List.all_eq_true.mp hRow c (List.mem_range.mpr hc)
    rw [beq_iff_eq] at hCol
    have hMap :
        certM3Cols17.getD c [] =
          certPivotRows17.map (fun m => QwPoly.coeff m (certM3Basis17.getD c [])) := by
      unfold certM3Cols17
      exact list_map_getD (fun p => certPivotRows17.map (fun m => QwPoly.coeff m p))
        certM3Basis17 c [] [] (by rw [certM3Basis17_length]; exact hc)
    have hEval := congrArg (Qw.eval w) hCol
    rw [hMap, eval_dot_map_coeff hw] at hEval
    rw [hEval]
    by_cases hrc : r = c
    · subst hrc
      simp [Qw.eval_mul hw, Qw.eval_pow hw]
    · simp [beq_eq_false_iff_ne.mpr hrc, hrc]
  have hΔB_low : ∀ r : ℕ, r < 6 → ΔB.coeff r = 0 := by
    intro r hr
    generalize hur_def : certU6Int.getD r [] = ur
    have hApp := congrArg (evalLinearOnIdxs w ur certPivotRows17) hHom
    rw [evalLinearOnIdxs_zero, hE3_decomp, evalLinearOnIdxs_add, evalLinearOnIdxs_add,
      evalLinearOnIdxs_sum, evalLinearOnIdxs_sum, evalLinearOnIdxs_C_mul] at hApp
    have hSum1 :
        ∑ i ∈ Finset.range 7,
          evalLinearOnIdxs w ur certPivotRows17
            (Polynomial.C (ΔB.coeff i) * e3Op Cs Gs (Polynomial.X ^ i) 0) =
          ΔB.coeff r * ((certDU6 : K) * (Qw.eval w certScNum4) ^ 10) := by
      rw [Finset.sum_eq_single r]
      · rw [evalLinearOnIdxs_C_mul]
        have hBasis := certM3Basis17_getD_left (i := r) (by omega)
        have hPoly :
            QwPoly.toPoly w (certM3Basis17.getD r []) = e3Op Cs Gs (Polynomial.X ^ r) 0 := by
          rw [hBasis, toPoly_e3OpQw hw, hCs_def, hGs_def, toPoly_qwMonomZ, QwPoly.toPoly_nil]
        rw [← hPoly, ← hur_def, hU6_entry r r hr (by omega)]
        simp
      · intro i hi hne
        have hi7 := Finset.mem_range.mp hi
        rw [evalLinearOnIdxs_C_mul]
        have hPoly :
            QwPoly.toPoly w (certM3Basis17.getD i []) = e3Op Cs Gs (Polynomial.X ^ i) 0 := by
          rw [certM3Basis17_getD_left hi7, toPoly_e3OpQw hw, hCs_def, hGs_def,
            toPoly_qwMonomZ, QwPoly.toPoly_nil]
        rw [← hPoly, ← hur_def, hU6_entry r i hr (by omega)]
        simp [hne.symm]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    have hSum2 :
        ∑ j ∈ Finset.range 9,
          evalLinearOnIdxs w ur certPivotRows17
            (Polynomial.C (ΔF.coeff (j + 1)) * e3Op Cs Gs 0 (Polynomial.X ^ (j + 1))) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj9 := Finset.mem_range.mp hj
      rw [evalLinearOnIdxs_C_mul]
      have hPoly :
          QwPoly.toPoly w (certM3Basis17.getD (7 + j) []) =
            e3Op Cs Gs 0 (Polynomial.X ^ (j + 1)) := by
        rw [certM3Basis17_getD_mid hj9, toPoly_e3OpQw hw, hCs_def, hGs_def,
          QwPoly.toPoly_nil, toPoly_qwMonomZ]
      have hne_rc : ¬ (r = 7 + j) := by omega
      rw [← hPoly, ← hur_def, hU6_entry r (7 + j) hr (by omega)]
      simp [hne_rc]
    have hTerm3 :
        evalLinearOnIdxs w ur certPivotRows17 (e3Op Cs Gs 0 (Polynomial.X ^ 11)) = 0 := by
      have hPoly :
          QwPoly.toPoly w (certM3Basis17.getD 16 []) = e3Op Cs Gs 0 (Polynomial.X ^ 11) := by
        rw [certM3Basis17_getD_last, toPoly_e3OpQw hw, hCs_def, hGs_def,
          QwPoly.toPoly_nil, toPoly_qwMonomZ]
      have hne_16 : ¬ (r = 16) := by omega
      rw [← hPoly, ← hur_def, hU6_entry r 16 hr (by omega)]
      simp [hne_16]
    rw [hSum1, hSum2, hTerm3, add_zero, mul_zero, add_zero] at hApp
    exact (mul_eq_zero.mp hApp).resolve_right hDiag_ne
  have hΔB_eq_X6 : ΔB = Polynomial.C (ΔB.coeff 6) * Polynomial.X ^ 6 := by
    refine Polynomial.ext fun m => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hm6
    · subst hm6
      rw [mul_one]
    · rw [mul_zero]
      by_cases hlt : m < 6
      · exact hΔB_low m hlt
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hΔB_deg (by omega))
  have hBPart_deg16 :
      (Polynomial.X * (ΔB * Polynomial.derivative Gs - 3 * Gs * Polynomial.derivative ΔB) -
        ΔB * Gs).natDegree ≤ 16 := by
    have hGp_deg : (Polynomial.derivative Gs).natDegree ≤ 9 :=
      natDegree_derivative_le_of_le hGs_deg
    have hΔBp_deg : (Polynomial.derivative ΔB).natDegree ≤ 5 :=
      natDegree_derivative_le_of_le hΔB_deg
    have hInner_deg :
        (ΔB * Polynomial.derivative Gs - 3 * Gs * Polynomial.derivative ΔB).natDegree ≤ 15 := by
      refine natDegree_sub_le_of_le (natDegree_mul_le_of_le hΔB_deg hGp_deg) ?_
      rw [mul_assoc]
      exact natDegree_ofNat_mul_le_of_le 3 (natDegree_mul_le_of_le hGs_deg hΔBp_deg)
    have hXInner_deg :
        (Polynomial.X * (ΔB * Polynomial.derivative Gs - 3 * Gs * Polynomial.derivative ΔB)).natDegree ≤
          16 := by
      have hX_deg : (Polynomial.X : Polynomial K).natDegree ≤ 1 := Polynomial.natDegree_X_le
      simpa only [Nat.add_comm 1 15] using natDegree_mul_le_of_le hX_deg hInner_deg
    exact natDegree_sub_le_of_le hXInner_deg (natDegree_mul_le_of_le hΔB_deg hGs_deg)
  have hΔF_c11 : ΔF.coeff 11 = 0 := by
    have h17 := congrArg (fun p => p.coeff 17) hHom
    change ((Polynomial.X * (ΔB * Polynomial.derivative Gs - 3 * Gs * Polynomial.derivative ΔB) -
        ΔB * Gs) + 2 * (Cs * Polynomial.derivative ΔF - ΔF * Polynomial.derivative Cs)).coeff 17 =
      (0 : Polynomial K).coeff 17 at h17
    rw [Polynomial.coeff_add, Polynomial.coeff_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hBPart_deg16 (by omega)),
      zero_add, ← Polynomial.C_ofNat, Polynomial.coeff_C_mul, Polynomial.coeff_sub] at h17
    have hΔFp_deg : (Polynomial.derivative ΔF).natDegree ≤ 10 :=
      natDegree_derivative_le_of_le hΔF_deg
    have hCsp_deg : (Polynomial.derivative Cs).natDegree ≤ 6 :=
      natDegree_derivative_le_of_le hCs_deg
    have h1 :
        (Cs * Polynomial.derivative ΔF).coeff 17 = 11 * ΔF.coeff 11 := by
      rw [show (17 : ℕ) = 7 + 10 from rfl, coeff_mul_top hCs_deg hΔFp_deg, hCs_top,
        Polynomial.coeff_derivative]
      norm_num
      ring
    have h2 :
        (ΔF * Polynomial.derivative Cs).coeff 17 = 7 * ΔF.coeff 11 := by
      rw [show (17 : ℕ) = 11 + 6 from rfl, coeff_mul_top hΔF_deg hCsp_deg,
        Polynomial.coeff_derivative, hCs_top]
      norm_num
      ring
    rw [h1, h2] at h17
    have h8 : (8 : K) * ΔF.coeff 11 = 0 := by linear_combination h17
    exact (mul_eq_zero.mp h8).resolve_left (by norm_num)
  have hΔF_deg9 : ΔF.natDegree ≤ 9 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    by_cases hm10 : m = 10
    · subst hm10; exact hΔF_c10
    · by_cases hm11 : m = 11
      · subst hm11; exact hΔF_c11
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hΔF_deg (by omega))
  have hFPart_deg15 :
      (2 * (Cs * Polynomial.derivative ΔF - ΔF * Polynomial.derivative Cs)).natDegree ≤ 15 := by
    have hΔFp_deg : (Polynomial.derivative ΔF).natDegree ≤ 8 :=
      natDegree_derivative_le_of_le hΔF_deg9
    have hCsp_deg : (Polynomial.derivative Cs).natDegree ≤ 6 :=
      natDegree_derivative_le_of_le hCs_deg
    refine natDegree_ofNat_mul_le_of_le 2 (natDegree_sub_le_of_le ?_ ?_)
    · exact natDegree_mul_le_of_le hCs_deg hΔFp_deg
    · exact natDegree_mul_le_of_le hΔF_deg9 hCsp_deg
  have hΔB_c6 : ΔB.coeff 6 = 0 := by
    have h16 := congrArg (fun p => p.coeff 16) hHom
    change ((Polynomial.X * (ΔB * Polynomial.derivative Gs - 3 * Gs * Polynomial.derivative ΔB) -
        ΔB * Gs) + 2 * (Cs * Polynomial.derivative ΔF - ΔF * Polynomial.derivative Cs)).coeff 16 =
      (0 : Polynomial K).coeff 16 at h16
    rw [Polynomial.coeff_add, Polynomial.coeff_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hFPart_deg15 (by omega)),
      add_zero, Polynomial.coeff_sub, show (16 : ℕ) = 15 + 1 from rfl,
      coeff_X_mul_succ, Polynomial.coeff_sub] at h16
    have hGp_deg : (Polynomial.derivative Gs).natDegree ≤ 9 :=
      natDegree_derivative_le_of_le hGs_deg
    have hΔBp_deg : (Polynomial.derivative ΔB).natDegree ≤ 5 :=
      natDegree_derivative_le_of_le hΔB_deg
    have hΔBp_c5 : (Polynomial.derivative ΔB).coeff 5 = 6 * ΔB.coeff 6 := by
      rw [Polynomial.coeff_derivative]
      norm_num
      ring
    have ht1 : (ΔB * Polynomial.derivative Gs).coeff 15 = 10 * ΔB.coeff 6 := by
      rw [show (15 : ℕ) = 6 + 9 from rfl, coeff_mul_top hΔB_deg hGp_deg,
        Polynomial.coeff_derivative, hGs_top]
      norm_num
      ring
    have ht2 : (3 * Gs * Polynomial.derivative ΔB).coeff 15 = 18 * ΔB.coeff 6 := by
      rw [mul_assoc, ← Polynomial.C_ofNat, Polynomial.coeff_C_mul,
        show (15 : ℕ) = 10 + 5 from rfl, coeff_mul_top hGs_deg hΔBp_deg, hGs_top, hΔBp_c5]
      ring
    have ht3 : (ΔB * Gs).coeff (15 + 1) = ΔB.coeff 6 := by
      rw [show 15 + 1 = 6 + 10 from rfl, coeff_mul_top hΔB_deg hGs_deg, hGs_top, mul_one]
    rw [ht1, ht2, ht3] at h16
    have h9 : (-9 : K) * ΔB.coeff 6 = 0 := by linear_combination h16
    exact (mul_eq_zero.mp h9).resolve_left (by norm_num)
  have hΔB_zero : ΔB = 0 := by
    rw [hΔB_eq_X6, hΔB_c6, map_zero, zero_mul]
  refine ⟨hΔB_zero, ?_⟩
  rw [hΔB_zero] at hHom
  have hW2 : 2 * (Cs * Polynomial.derivative ΔF - ΔF * Polynomial.derivative Cs) = 0 := by
    unfold e3Op at hHom
    simpa using hHom
  have hW : Cs * Polynomial.derivative ΔF - ΔF * Polynomial.derivative Cs = 0 := by
    rw [← Polynomial.C_ofNat] at hW2
    refine Polynomial.ext fun m => ?_
    have hm := congrArg (fun p => p.coeff m) hW2
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left (by norm_num : (2 : K) ≠ 0)
  exact wronskian_eq_zero_imp_eq_zero hCs0_ne hΔF_c0 hW

/-- Full 1-parameter classification of the normalized middle-band (`w = 3`) ODE over `K`: every
solution `(Bn, Fn)` with `deg Bn ≤ 7`, `Bn.coeff 7 = 2`, `deg Fn ≤ 11`, and `Fn.coeff 0 = 0` is
uniquely determined by `t = Fn.coeff 10`. -/
theorem middle_band_classification {K : Type*} [Field K] [CharZero K] {w : K}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0)
    {Bn Fn : Polynomial K}
    (hBn_deg : Bn.natDegree ≤ 7) (hBn_top : Bn.coeff 7 = 2)
    (hFn_deg : Fn.natDegree ≤ 11) (hFn_c0 : Fn.coeff 0 = 0)
    (hE3 : e3Op (QwPoly.toPoly w certCs) (QwPoly.toPoly w certGs) Bn Fn = 0) :
    Bn =
      Polynomial.C ((certDS0 : K)⁻¹) * QwPoly.toPoly w certB0Int +
        Polynomial.C (Fn.coeff 10 * (certDS1 : K)⁻¹) * QwPoly.toPoly w certB1Int ∧
    Fn =
      Polynomial.C ((certDS0 : K)⁻¹) * QwPoly.toPoly w certF0Int +
        Polynomial.C (Fn.coeff 10 * (certDS1 : K)⁻¹) * QwPoly.toPoly w certF1Int := by
  let Cs := QwPoly.toPoly w certCs
  let Gs := QwPoly.toPoly w certGs
  let s₀ : K := (certDS0 : K)⁻¹
  let s₁ : K := Fn.coeff 10 * (certDS1 : K)⁻¹
  let B0_int := QwPoly.toPoly w certB0Int
  let F0_int := QwPoly.toPoly w certF0Int
  let B1_int := QwPoly.toPoly w certB1Int
  let F1_int := QwPoly.toPoly w certF1Int
  let Bp := Polynomial.C s₀ * B0_int + Polynomial.C s₁ * B1_int
  let Fp := Polynomial.C s₀ * F0_int + Polynomial.C s₁ * F1_int
  have hDS0_ne : (certDS0 : K) ≠ 0 := by
    exact_mod_cast ne_of_gt (of_decide_eq_true certDS0_pos)
  have hDS1_ne : (certDS1 : K) ≠ 0 := by
    exact_mod_cast ne_of_gt (of_decide_eq_true certDS1_pos)
  have hE3_0 : e3Op Cs Gs B0_int F0_int = 0 := by
    rw [← toPoly_e3OpQw hw]
    exact QwPoly.toPoly_eq_zero_of_isZero w certE3_B0_F0
  have hE3_1 : e3Op Cs Gs B1_int F1_int = 0 := by
    rw [← toPoly_e3OpQw hw]
    exact QwPoly.toPoly_eq_zero_of_isZero w certE3_B1_F1
  have hE3_p : e3Op Cs Gs Bp Fp = 0 := by
    dsimp [Bp, Fp]
    rw [e3Op_add, e3Op_C_mul, e3Op_C_mul, hE3_0, hE3_1, mul_zero, mul_zero, add_zero]
  have hB0_deg : B0_int.natDegree ≤ 7 :=
    QwPoly_natDegree_toPoly_le w (of_decide_eq_true certB0Int_len)
  have hB1_deg : B1_int.natDegree ≤ 7 :=
    QwPoly_natDegree_toPoly_le w (of_decide_eq_true certB1Int_len)
  have hF0_deg : F0_int.natDegree ≤ 11 :=
    QwPoly_natDegree_toPoly_le w (of_decide_eq_true certF0Int_len)
  have hF1_deg : F1_int.natDegree ≤ 11 :=
    QwPoly_natDegree_toPoly_le w (of_decide_eq_true certF1Int_len)
  have hBp_deg : Bp.natDegree ≤ 7 :=
    natDegree_add_le_of_le (natDegree_C_mul_le_of_le s₀ hB0_deg)
      (natDegree_C_mul_le_of_le s₁ hB1_deg)
  have hFp_deg : Fp.natDegree ≤ 11 :=
    natDegree_add_le_of_le (natDegree_C_mul_le_of_le s₀ hF0_deg)
      (natDegree_C_mul_le_of_le s₁ hF1_deg)
  have hBp_c7 : Bp.coeff 7 = 2 := by
    dsimp [Bp, B0_int, B1_int, s₀, s₁]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      QwPoly.coeff_toPoly, QwPoly.coeff_toPoly, certB0Int_c7, certB1Int_c7,
      Qw.eval_ofInt, Qw.eval_zero, mul_zero, add_zero, Int.cast_mul, Int.cast_ofNat]
    field_simp [hDS0_ne]
  have hFp_c0 : Fp.coeff 0 = 0 := by
    dsimp [Fp, F0_int, F1_int]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      QwPoly.coeff_toPoly, QwPoly.coeff_toPoly, certF0Int_c0, certF1Int_c0,
      Qw.eval_zero, mul_zero, mul_zero, add_zero]
  have hFp_c10 : Fp.coeff 10 = Fn.coeff 10 := by
    dsimp [Fp, F0_int, F1_int, s₀, s₁]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      QwPoly.coeff_toPoly, QwPoly.coeff_toPoly, certF0Int_c10, certF1Int_c10,
      Qw.eval_zero, Qw.eval_ofInt, mul_zero, zero_add]
    field_simp [hDS1_ne]
  have hΔB_deg6 : (Bn - Bp).natDegree ≤ 6 := by
    have h7 : (Bn - Bp).natDegree ≤ 7 := natDegree_sub_le_of_le hBn_deg hBp_deg
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    by_cases hm7 : m = 7
    · subst hm7
      rw [Polynomial.coeff_sub, hBn_top, hBp_c7, sub_self]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h7 (by omega))
  have hΔF_deg11 : (Fn - Fp).natDegree ≤ 11 :=
    natDegree_sub_le_of_le hFn_deg hFp_deg
  have hΔF_c0 : (Fn - Fp).coeff 0 = 0 := by
    rw [Polynomial.coeff_sub, hFn_c0, hFp_c0, sub_self]
  have hΔF_c10 : (Fn - Fp).coeff 10 = 0 := by
    rw [Polynomial.coeff_sub, hFp_c10, sub_self]
  have hHom : e3Op Cs Gs (Bn - Bp) (Fn - Fp) = 0 := by
    rw [e3Op_sub, hE3, hE3_p, sub_self]
  obtain ⟨hB_sub, hF_sub⟩ :=
    e3Op_homogeneous_unique hw hΔB_deg6 hΔF_deg11 hΔF_c0 hΔF_c10 hHom
  exact ⟨sub_eq_zero.mp hB_sub, sub_eq_zero.mp hF_sub⟩

end DifferentialOperatorsAndMiddleBand

section AdjointNullstellensatzElimination

private theorem l1EOp_C_mul_right {R : Type*} [CommRing R] (B E : Polynomial R) (c : R) :
    l1EOp B (Polynomial.C c * E) = Polynomial.C c * l1EOp B E := by
  unfold l1EOp
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  ring

private theorem l1EOp_sum_right {R : Type*} [CommRing R] (B : Polynomial R)
    (n : ℕ) (f : ℕ → Polynomial R) :
    l1EOp B (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range n, l1EOp B (f k) := by
  induction n with
  | zero =>
      unfold l1EOp
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      unfold l1EOp
      simp only [map_add]
      ring

private theorem l1EOp_C_mul_left_add {R : Type*} [CommRing R]
    (B₀ B₁ E : Polynomial R) (s₀ s₁ : R) :
    l1EOp (Polynomial.C s₀ * B₀ + Polynomial.C s₁ * B₁) E =
      Polynomial.C s₀ * l1EOp B₀ E + Polynomial.C s₁ * l1EOp B₁ E := by
  unfold l1EOp
  simp only [map_add, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  ring

private theorem l2EOp_C_mul_right {R : Type*} [CommRing R] (Cs E : Polynomial R) (c : R) :
    l2EOp Cs (Polynomial.C c * E) = Polynomial.C c * l2EOp Cs E := by
  unfold l2EOp
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  ring

private theorem l2EOp_sum_right {R : Type*} [CommRing R] (Cs : Polynomial R)
    (n : ℕ) (f : ℕ → Polynomial R) :
    l2EOp Cs (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range n, l2EOp Cs (f k) := by
  induction n with
  | zero =>
      unfold l2EOp
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      unfold l2EOp
      simp only [map_add]
      ring

private theorem l1ApOp_C_mul_right {R : Type*} [CommRing R] (F Ap : Polynomial R) (c : R) :
    l1ApOp F (Polynomial.C c * Ap) = Polynomial.C c * l1ApOp F Ap := by
  unfold l1ApOp
  ring

private theorem l1ApOp_sum_right {R : Type*} [CommRing R] (F : Polynomial R)
    (n : ℕ) (f : ℕ → Polynomial R) :
    l1ApOp F (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range n, l1ApOp F (f k) := by
  induction n with
  | zero =>
      unfold l1ApOp
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      unfold l1ApOp
      ring

private theorem l2ApOp_C_mul_right {R : Type*} [CommRing R] (Gs Ap : Polynomial R) (c : R) :
    l2ApOp Gs (Polynomial.C c * Ap) = Polynomial.C c * l2ApOp Gs Ap := by
  unfold l2ApOp
  ring

private theorem l2ApOp_sum_right {R : Type*} [CommRing R] (Gs : Polynomial R)
    (n : ℕ) (f : ℕ → Polynomial R) :
    l2ApOp Gs (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range n, l2ApOp Gs (f k) := by
  induction n with
  | zero =>
      unfold l2ApOp
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      unfold l2ApOp
      ring

private theorem quadBFOp_pencil {R : Type*} [CommRing R]
    (B₀ B₁ F₀ F₁ : Polynomial R) (s₀ s₁ : R) :
    quadBFOp (Polynomial.C s₀ * B₀ + Polynomial.C s₁ * B₁)
      (Polynomial.C s₀ * F₀ + Polynomial.C s₁ * F₁) =
      Polynomial.C (s₀ ^ 2) * quadBFOp B₀ F₀ +
      Polynomial.C (s₀ * s₁) * (quadBFOp B₀ F₁ + quadBFOp B₁ F₀) +
      Polynomial.C (s₁ ^ 2) * quadBFOp B₁ F₁ := by
  unfold quadBFOp
  simp only [map_add, map_pow, map_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add]
  ring

private theorem toPoly_certRhs2_0Int {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) :
    QwPoly.toPoly w certRhs2_0Int =
      quadBFOp (QwPoly.toPoly w certB0Int) (QwPoly.toPoly w certF0Int) -
        Polynomial.C (24 * (certDS0 : R) * (certDS0 : R)) *
          (Polynomial.X * (QwPoly.toPoly w certGs * Polynomial.X ^ 7)) := by
  unfold certRhs2_0Int
  rw [QwPoly.toPoly_add, toPoly_quadBFOpQw hw, QwPoly.toPoly_smulInt,
    QwPoly.toPoly_shiftX, QwPoly.toPoly_mul hw, toPoly_qwMonomZ]
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, map_mul, map_intCast,
    map_ofNat]
  ring

private theorem toPoly_certRhs2_1Int {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) :
    QwPoly.toPoly w certRhs2_1Int =
      quadBFOp (QwPoly.toPoly w certB0Int) (QwPoly.toPoly w certF1Int) +
        quadBFOp (QwPoly.toPoly w certB1Int) (QwPoly.toPoly w certF0Int) := by
  unfold certRhs2_1Int
  rw [QwPoly.toPoly_add, toPoly_quadBFOpQw hw, toPoly_quadBFOpQw hw]

private theorem toPoly_certRhs2_2Int {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) :
    QwPoly.toPoly w certRhs2_2Int =
      quadBFOp (QwPoly.toPoly w certB1Int) (QwPoly.toPoly w certF1Int) := by
  unfold certRhs2_2Int
  exact toPoly_quadBFOpQw hw certB1Int certF1Int

private theorem toPoly_certEta1_0Int {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) :
    QwPoly.toPoly w certEta1_0Int = -16 * (QwPoly.toPoly w certF0Int * Polynomial.X ^ 7) := by
  unfold certEta1_0Int
  rw [QwPoly.toPoly_smulInt, QwPoly.toPoly_mul hw, toPoly_qwMonomZ]
  push_cast
  ring

private theorem toPoly_certEta1_1Int {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) :
    QwPoly.toPoly w certEta1_1Int = -16 * (QwPoly.toPoly w certF1Int * Polynomial.X ^ 7) := by
  unfold certEta1_1Int
  rw [QwPoly.toPoly_smulInt, QwPoly.toPoly_mul hw, toPoly_qwMonomZ]
  push_cast
  ring

/-- One-shot adjoint Nullstellensatz obstruction on the coupled `(w = 2, w = 1)` normalized
Darboux band equations: for any pencil parameter `t = Fn.coeff 10` and any polynomials `An, En, Dn`
with `deg An ≤ 8`, `An.coeff 8 = 1`, `deg En ≤ 11`, and `deg Dn ≤ 12`, the negative-weight band
`Pm1n` is unconditionally nonzero. -/
theorem adjoint_nullstellensatz_obstruction {K : Type*} [Field K] [CharZero K] {w : K}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0)
    {Bn An Pm1n Fn En Dn : Polynomial K}
    (hAn_deg : An.natDegree ≤ 8) (hAn_top : An.coeff 8 = 1)
    (hEn_deg : En.natDegree ≤ 11) (hDn_deg : Dn.natDegree ≤ 12)
    (hBn_eq :
      Bn =
        Polynomial.C ((certDS0 : K)⁻¹) * QwPoly.toPoly w certB0Int +
          Polynomial.C (Fn.coeff 10 * (certDS1 : K)⁻¹) * QwPoly.toPoly w certB1Int)
    (hFn_eq :
      Fn =
        Polynomial.C ((certDS0 : K)⁻¹) * QwPoly.toPoly w certF0Int +
          Polynomial.C (Fn.coeff 10 * (certDS1 : K)⁻¹) * QwPoly.toPoly w certF1Int)
    (hE2 :
      Polynomial.X *
        (Bn * Polynomial.derivative Fn - 2 * Fn * Polynomial.derivative Bn +
          2 * QwPoly.toPoly w certCs * Polynomial.derivative En -
          En * Polynomial.derivative (QwPoly.toPoly w certCs) -
          3 * QwPoly.toPoly w certGs * Polynomial.derivative An) +
        QwPoly.toPoly w certCs * En - Bn * Fn = 0)
    (hE1 :
      Polynomial.X * (Bn * Polynomial.derivative En - En * Polynomial.derivative Bn) +
        2 * (QwPoly.toPoly w certCs * Polynomial.derivative Dn - Fn * Polynomial.derivative An) -
        (2 * Pm1n * QwPoly.toPoly w certGs +
          Polynomial.X * Pm1n * Polynomial.derivative (QwPoly.toPoly w certGs) +
          3 * Polynomial.X * Polynomial.derivative Pm1n * QwPoly.toPoly w certGs) = 0) :
    Pm1n ≠ 0 := by
  classical
  let Cs := QwPoly.toPoly w certCs
  let Gs := QwPoly.toPoly w certGs
  let B0_int := QwPoly.toPoly w certB0Int
  let F0_int := QwPoly.toPoly w certF0Int
  let B1_int := QwPoly.toPoly w certB1Int
  let F1_int := QwPoly.toPoly w certF1Int
  let Rhs2_0 := QwPoly.toPoly w certRhs2_0Int
  let Rhs2_1 := QwPoly.toPoly w certRhs2_1Int
  let Rhs2_2 := QwPoly.toPoly w certRhs2_2Int
  let Eta1_0 := QwPoly.toPoly w certEta1_0Int
  let Eta1_1 := QwPoly.toPoly w certEta1_1Int
  let d₀ : K := (certDS0 : K)
  let d₁ : K := (certDS1 : K)
  let s₀ : K := d₀⁻¹
  let s₁ : K := Fn.coeff 10 * d₁⁻¹
  let Ap_rem : Polynomial K := Polynomial.derivative An - 8 * Polynomial.X ^ 7
  let R_neg1_n : Polynomial K :=
    2 * Pm1n * Gs + Polynomial.X * Pm1n * Polynomial.derivative Gs +
      3 * Polynomial.X * Polynomial.derivative Pm1n * Gs
  have hd₀_ne : d₀ ≠ 0 := by
    dsimp [d₀]
    exact_mod_cast ne_of_gt (of_decide_eq_true certDS0_pos)
  have hd₁_ne : d₁ ≠ 0 := by
    dsimp [d₁]
    exact_mod_cast ne_of_gt (of_decide_eq_true certDS1_pos)
  have hs0 : s₀ * d₀ = 1 := inv_mul_cancel₀ hd₀_ne
  have hAp_deg : Ap_rem.natDegree ≤ 6 := by
    have hAnp_deg : (Polynomial.derivative An).natDegree ≤ 7 :=
      natDegree_derivative_le_of_le hAn_deg
    have h8X7_deg : ((8 : Polynomial K) * Polynomial.X ^ 7).natDegree ≤ 7 := by
      refine natDegree_ofNat_mul_le_of_le 8 ?_
      exact Polynomial.natDegree_X_pow_le 7
    have h7 : Ap_rem.natDegree ≤ 7 := natDegree_sub_le_of_le hAnp_deg h8X7_deg
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    by_cases hm7 : m = 7
    · subst hm7
      dsimp [Ap_rem]
      rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, hAn_top,
        show (8 : Polynomial K) * Polynomial.X ^ 7 = Polynomial.C (8 : K) * Polynomial.X ^ 7 by
          rw [Polynomial.C_ofNat],
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
      norm_num
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h7 (by omega))
  have hDp_deg : (Polynomial.derivative Dn).natDegree ≤ 11 :=
    natDegree_derivative_le_of_le hDn_deg
  have hKill_Dp :
      evalLinearOnIdxs w certLamInt (List.range 19) (2 * Cs * Polynomial.derivative Dn) = 0 := by
    have hDp_exp := poly_eq_sum_range_of_natDegree_le hDp_deg
    have hSum :
        2 * Cs * Polynomial.derivative Dn =
          ∑ k ∈ Finset.range 12,
            Polynomial.C ((Polynomial.derivative Dn).coeff k) * (2 * Cs * Polynomial.X ^ k) := by
      conv_lhs => rw [hDp_exp]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hSum, evalLinearOnIdxs_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [evalLinearOnIdxs_C_mul]
    have hk12 := Finset.mem_range.mp hk
    have hCert := List.all_eq_true.mp certLam_kills_Dp k (List.mem_range.mpr hk12)
    rw [beq_iff_eq] at hCert
    have hEval := congrArg (Qw.eval w) hCert
    rw [Qw.eval_zero, eval_dot_polyToVec19 hw, QwPoly.toPoly_smulInt,
      QwPoly.toPoly_mul hw, toPoly_qwMonomZ] at hEval
    have hPoly :
        ((2 : Int) : Polynomial K) * (Cs * Polynomial.X ^ k) = 2 * Cs * Polynomial.X ^ k := by
      push_cast; ring
    dsimp [Cs] at hPoly ⊢
    rw [hPoly] at hEval
    rw [hEval, mul_zero]
  have hKill_E0 :
      evalLinearOnIdxs w certLamInt (List.range 19) (l1EOp B0_int En) +
        d₀ * evalLinearOnIdxs w certMu0Int (List.range 19) (l2EOp Cs En) = 0 := by
    have hEn_exp := poly_eq_sum_range_of_natDegree_le hEn_deg
    conv_lhs => rw [hEn_exp]
    rw [l1EOp_sum_right, l2EOp_sum_right, evalLinearOnIdxs_sum, evalLinearOnIdxs_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [l1EOp_C_mul_right, l2EOp_C_mul_right, evalLinearOnIdxs_C_mul, evalLinearOnIdxs_C_mul]
    have hk12 := Finset.mem_range.mp hk
    have hCert := List.all_eq_true.mp certAdj_kills_E0 k (List.mem_range.mpr hk12)
    rw [beq_iff_eq] at hCert
    have hEval := congrArg (Qw.eval w) hCert
    rw [Qw.eval_zero, Qw.eval_add, Qw.eval_smul, eval_dot_polyToVec19 hw,
      eval_dot_polyToVec19 hw, toPoly_l1EBasisQw hw, toPoly_l2EOpQw hw,
      toPoly_qwMonomZ] at hEval
    dsimp [B0_int, Cs, d₀]
    linear_combination En.coeff k * hEval
  have hKill_E1 :
      evalLinearOnIdxs w certLamInt (List.range 19) (l1EOp B1_int En) +
        d₁ * evalLinearOnIdxs w certMu1Int (List.range 19) (l2EOp Cs En) = 0 := by
    have hEn_exp := poly_eq_sum_range_of_natDegree_le hEn_deg
    conv_lhs => rw [hEn_exp]
    rw [l1EOp_sum_right, l2EOp_sum_right, evalLinearOnIdxs_sum, evalLinearOnIdxs_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [l1EOp_C_mul_right, l2EOp_C_mul_right, evalLinearOnIdxs_C_mul, evalLinearOnIdxs_C_mul]
    have hk12 := Finset.mem_range.mp hk
    have hCert := List.all_eq_true.mp certAdj_kills_E1 k (List.mem_range.mpr hk12)
    rw [beq_iff_eq] at hCert
    have hEval := congrArg (Qw.eval w) hCert
    rw [Qw.eval_zero, Qw.eval_add, Qw.eval_smul, eval_dot_polyToVec19 hw,
      eval_dot_polyToVec19 hw, toPoly_l1EBasisQw hw, toPoly_l2EOpQw hw,
      toPoly_qwMonomZ] at hEval
    dsimp [B1_int, Cs, d₁]
    linear_combination En.coeff k * hEval
  have hKill_Ap0 :
      evalLinearOnIdxs w certLamInt (List.range 19) (l1ApOp F0_int Ap_rem) +
        d₀ * evalLinearOnIdxs w certMu0Int (List.range 19) (l2ApOp Gs Ap_rem) = 0 := by
    have hAp_exp := poly_eq_sum_range_of_natDegree_le hAp_deg
    conv_lhs => rw [hAp_exp]
    rw [l1ApOp_sum_right, l2ApOp_sum_right, evalLinearOnIdxs_sum, evalLinearOnIdxs_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [l1ApOp_C_mul_right, l2ApOp_C_mul_right, evalLinearOnIdxs_C_mul, evalLinearOnIdxs_C_mul]
    have hk7 := Finset.mem_range.mp hk
    have hCert := List.all_eq_true.mp certAdj_kills_Ap0 k (List.mem_range.mpr hk7)
    rw [beq_iff_eq] at hCert
    have hEval := congrArg (Qw.eval w) hCert
    rw [Qw.eval_zero, Qw.eval_add, Qw.eval_smul, eval_dot_polyToVec19 hw,
      eval_dot_polyToVec19 hw, toPoly_l1ApBasisQw hw, toPoly_l2ApOpQw hw,
      toPoly_qwMonomZ] at hEval
    dsimp [F0_int, Gs, d₀]
    linear_combination Ap_rem.coeff k * hEval
  have hKill_Ap1 :
      evalLinearOnIdxs w certLamInt (List.range 19) (l1ApOp F1_int Ap_rem) +
        d₁ * evalLinearOnIdxs w certMu1Int (List.range 19) (l2ApOp Gs Ap_rem) = 0 := by
    have hAp_exp := poly_eq_sum_range_of_natDegree_le hAp_deg
    conv_lhs => rw [hAp_exp]
    rw [l1ApOp_sum_right, l2ApOp_sum_right, evalLinearOnIdxs_sum, evalLinearOnIdxs_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [l1ApOp_C_mul_right, l2ApOp_C_mul_right, evalLinearOnIdxs_C_mul, evalLinearOnIdxs_C_mul]
    have hk7 := Finset.mem_range.mp hk
    have hCert := List.all_eq_true.mp certAdj_kills_Ap1 k (List.mem_range.mpr hk7)
    rw [beq_iff_eq] at hCert
    have hEval := congrArg (Qw.eval w) hCert
    rw [Qw.eval_zero, Qw.eval_add, Qw.eval_smul, eval_dot_polyToVec19 hw,
      eval_dot_polyToVec19 hw, toPoly_l1ApBasisQw hw, toPoly_l2ApOpQw hw,
      toPoly_qwMonomZ] at hEval
    dsimp [F1_int, Gs, d₁]
    linear_combination Ap_rem.coeff k * hEval
  have ht3 : evalLinearOnIdxs w certMu1Int (List.range 19) Rhs2_2 = 0 := by
    have h := congrArg (Qw.eval w) certAdj_t3
    rw [Qw.eval_zero, eval_dot_polyToVec19 hw] at h
    exact h
  have ht2 :
      d₀ * evalLinearOnIdxs w certMu0Int (List.range 19) Rhs2_2 +
        d₁ * evalLinearOnIdxs w certMu1Int (List.range 19) Rhs2_1 = 0 := by
    have h := congrArg (Qw.eval w) certAdj_t2
    rw [Qw.eval_zero, Qw.eval_add, Qw.eval_smul, Qw.eval_smul,
      eval_dot_polyToVec19 hw, eval_dot_polyToVec19 hw] at h
    exact h
  have ht1 :
      d₀ * d₀ * evalLinearOnIdxs w certLamInt (List.range 19) Eta1_1 +
        (d₀ * evalLinearOnIdxs w certMu0Int (List.range 19) Rhs2_1 +
          d₁ * evalLinearOnIdxs w certMu1Int (List.range 19) Rhs2_0) = 0 := by
    have h := congrArg (Qw.eval w) certAdj_t1
    rw [Qw.eval_zero, Qw.eval_add, Qw.eval_add, Qw.eval_smul, Qw.eval_smul, Qw.eval_smul,
      Int.cast_mul, eval_dot_polyToVec19 hw, eval_dot_polyToVec19 hw,
      eval_dot_polyToVec19 hw] at h
    exact h
  have ht0 :
      d₀ * evalLinearOnIdxs w certLamInt (List.range 19) Eta1_0 +
        evalLinearOnIdxs w certMu0Int (List.range 19) Rhs2_0 = Qw.eval w certS0ScaledQw := by
    have h := congrArg (Qw.eval w) certAdj_t0
    rw [Qw.eval_add, Qw.eval_smul, eval_dot_polyToVec19 hw, eval_dot_polyToVec19 hw] at h
    exact h
  have hE2_rew :
      l2EOp Cs En + l2ApOp Gs Ap_rem +
        (Polynomial.C (s₀ ^ 2) * Rhs2_0 + Polynomial.C (s₀ * s₁) * Rhs2_1 +
          Polynomial.C (s₁ ^ 2) * Rhs2_2) = 0 := by
    have hQuad :
        Polynomial.C (s₀ ^ 2) * Rhs2_0 + Polynomial.C (s₀ * s₁) * Rhs2_1 +
            Polynomial.C (s₁ ^ 2) * Rhs2_2 =
          quadBFOp Bn Fn - 24 * (Polynomial.X * (Gs * Polynomial.X ^ 7)) := by
      have hB : Bn = Polynomial.C s₀ * B0_int + Polynomial.C s₁ * B1_int := hBn_eq
      have hF : Fn = Polynomial.C s₀ * F0_int + Polynomial.C s₁ * F1_int := hFn_eq
      have h24 : s₀ ^ 2 * (24 * d₀ * d₀) = 24 := by
        linear_combination (24 * s₀ * d₀ + 24) * hs0
      rw [hB, hF, quadBFOp_pencil]
      have hR0 : Rhs2_0 =
          quadBFOp B0_int F0_int -
            Polynomial.C (24 * d₀ * d₀) * (Polynomial.X * (Gs * Polynomial.X ^ 7)) :=
        toPoly_certRhs2_0Int hw
      have hR1 : Rhs2_1 = quadBFOp B0_int F1_int + quadBFOp B1_int F0_int :=
        toPoly_certRhs2_1Int hw
      have hR2 : Rhs2_2 = quadBFOp B1_int F1_int :=
        toPoly_certRhs2_2Int hw
      rw [hR0, hR1, hR2, mul_sub, ← mul_assoc, ← Polynomial.C_mul, h24,
        Polynomial.C_ofNat]
      ring
    rw [hQuad]
    have hAnp : Polynomial.derivative An = Ap_rem + 8 * Polynomial.X ^ 7 := by
      dsimp [Ap_rem]; ring
    dsimp [l2EOp, l2ApOp, quadBFOp, Cs, Gs] at hE2 ⊢
    rw [hAnp] at hE2
    linear_combination hE2
  have hE1_rew :
      R_neg1_n =
        2 * Cs * Polynomial.derivative Dn +
          (Polynomial.C s₀ * l1EOp B0_int En + Polynomial.C s₁ * l1EOp B1_int En) +
          (Polynomial.C s₀ * l1ApOp F0_int Ap_rem + Polynomial.C s₁ * l1ApOp F1_int Ap_rem) +
          (Polynomial.C s₀ * Eta1_0 + Polynomial.C s₁ * Eta1_1) := by
    have hB : Bn = Polynomial.C s₀ * B0_int + Polynomial.C s₁ * B1_int := hBn_eq
    have hF : Fn = Polynomial.C s₀ * F0_int + Polynomial.C s₁ * F1_int := hFn_eq
    have hAnp : Polynomial.derivative An = Ap_rem + 8 * Polynomial.X ^ 7 := by
      dsimp [Ap_rem]; ring
    have hEta0 : Eta1_0 = -16 * (F0_int * Polynomial.X ^ 7) := toPoly_certEta1_0Int hw
    have hEta1 : Eta1_1 = -16 * (F1_int * Polynomial.X ^ 7) := toPoly_certEta1_1Int hw
    have hL1B :
        Polynomial.X * (Bn * Polynomial.derivative En - En * Polynomial.derivative Bn) =
          Polynomial.C s₀ * l1EOp B0_int En + Polynomial.C s₁ * l1EOp B1_int En := by
      rw [show Polynomial.X * (Bn * Polynomial.derivative En - En * Polynomial.derivative Bn) =
        l1EOp Bn En from rfl, hB, l1EOp_C_mul_left_add]
    have hL1F :
        -2 * (Fn * Polynomial.derivative An) =
          (Polynomial.C s₀ * l1ApOp F0_int Ap_rem + Polynomial.C s₁ * l1ApOp F1_int Ap_rem) +
            (Polynomial.C s₀ * Eta1_0 + Polynomial.C s₁ * Eta1_1) := by
      rw [hF, hAnp, hEta0, hEta1]
      unfold l1ApOp
      ring
    dsimp [R_neg1_n, Cs, Gs] at hE1 ⊢
    linear_combination -hE1 + hL1B + hL1F
  have hMu0_eq :
      evalLinearOnIdxs w certMu0Int (List.range 19) (l2EOp Cs En) +
        evalLinearOnIdxs w certMu0Int (List.range 19) (l2ApOp Gs Ap_rem) +
        (s₀ ^ 2 * evalLinearOnIdxs w certMu0Int (List.range 19) Rhs2_0 +
          s₀ * s₁ * evalLinearOnIdxs w certMu0Int (List.range 19) Rhs2_1 +
          s₁ ^ 2 * evalLinearOnIdxs w certMu0Int (List.range 19) Rhs2_2) = 0 := by
    have h := congrArg (evalLinearOnIdxs w certMu0Int (List.range 19)) hE2_rew
    simp only [evalLinearOnIdxs_zero, evalLinearOnIdxs_add, evalLinearOnIdxs_C_mul] at h
    exact h
  have hMu1_eq :
      evalLinearOnIdxs w certMu1Int (List.range 19) (l2EOp Cs En) +
        evalLinearOnIdxs w certMu1Int (List.range 19) (l2ApOp Gs Ap_rem) +
        (s₀ ^ 2 * evalLinearOnIdxs w certMu1Int (List.range 19) Rhs2_0 +
          s₀ * s₁ * evalLinearOnIdxs w certMu1Int (List.range 19) Rhs2_1 +
          s₁ ^ 2 * evalLinearOnIdxs w certMu1Int (List.range 19) Rhs2_2) = 0 := by
    have h := congrArg (evalLinearOnIdxs w certMu1Int (List.range 19)) hE2_rew
    simp only [evalLinearOnIdxs_zero, evalLinearOnIdxs_add, evalLinearOnIdxs_C_mul] at h
    exact h
  have hLam_eq :
      evalLinearOnIdxs w certLamInt (List.range 19) R_neg1_n =
        s₀ * evalLinearOnIdxs w certLamInt (List.range 19) (l1EOp B0_int En) +
          s₁ * evalLinearOnIdxs w certLamInt (List.range 19) (l1EOp B1_int En) +
          s₀ * evalLinearOnIdxs w certLamInt (List.range 19) (l1ApOp F0_int Ap_rem) +
          s₁ * evalLinearOnIdxs w certLamInt (List.range 19) (l1ApOp F1_int Ap_rem) +
          s₀ * evalLinearOnIdxs w certLamInt (List.range 19) Eta1_0 +
          s₁ * evalLinearOnIdxs w certLamInt (List.range 19) Eta1_1 := by
    have h := congrArg (evalLinearOnIdxs w certLamInt (List.range 19)) hE1_rew
    simp only [evalLinearOnIdxs_add, evalLinearOnIdxs_C_mul] at h
    rw [hKill_Dp] at h
    linear_combination h
  have hLam_val :
      evalLinearOnIdxs w certLamInt (List.range 19) R_neg1_n =
        s₀ ^ 2 * Qw.eval w certS0ScaledQw := by
    linear_combination
      hLam_eq - hMu0_eq - (s₁ * d₁) * hMu1_eq
      + s₀ * hKill_E0
      - evalLinearOnIdxs w certMu0Int (List.range 19) (l2EOp Cs En) * hs0
      + s₁ * hKill_E1
      + s₀ * hKill_Ap0
      - evalLinearOnIdxs w certMu0Int (List.range 19) (l2ApOp Gs Ap_rem) * hs0
      + s₁ * hKill_Ap1
      + s₀ ^ 2 * ht0
      - s₀ * evalLinearOnIdxs w certLamInt (List.range 19) Eta1_0 * hs0
      + (s₀ ^ 2 * s₁) * ht1
      - (s₀ * d₀ + 1) * s₁ * evalLinearOnIdxs w certLamInt (List.range 19) Eta1_1 * hs0
      - s₀ * s₁ * evalLinearOnIdxs w certMu0Int (List.range 19) Rhs2_1 * hs0
      + (s₀ * s₁ ^ 2) * ht2
      - s₁ ^ 2 * evalLinearOnIdxs w certMu0Int (List.range 19) Rhs2_2 * hs0
      + (s₁ ^ 3 * d₁) * ht3
  have hS0_ne : Qw.eval w certS0ScaledQw ≠ 0 := by
    have hinv := congrArg (Qw.eval w) certS0_inv
    rw [Qw.eval_mul hw, Qw.eval_ofInt] at hinv
    have hden_ne : (certDenS0Inv : K) ≠ 0 := by
      exact_mod_cast ne_of_gt (of_decide_eq_true certDenS0Inv_pos)
    intro h0
    rw [h0, zero_mul] at hinv
    exact hden_ne hinv.symm
  have hs₀_ne : s₀ ≠ 0 := inv_ne_zero hd₀_ne
  have hLam_ne : evalLinearOnIdxs w certLamInt (List.range 19) R_neg1_n ≠ 0 := by
    rw [hLam_val]
    exact mul_ne_zero (pow_ne_zero 2 hs₀_ne) hS0_ne
  intro hPm1_zero
  apply hLam_ne
  have hR_zero : R_neg1_n = 0 := by
    dsimp [R_neg1_n]
    rw [hPm1_zero, Polynomial.derivative_zero]
    ring
  rw [hR_zero, evalLinearOnIdxs_zero]

end AdjointNullstellensatzElimination

section RightEdgeAndCaseTwoExclusion

private theorem coeff_X_pow_mul_add {R : Type*} [Semiring R] :
    ∀ (n m : ℕ) (P : Polynomial R),
      (Polynomial.X ^ n * P).coeff (m + n) = P.coeff m
  | 0, m, P => by simp
  | n + 1, m, P => by
      rw [pow_succ', mul_assoc, show m + (n + 1) = (m + n) + 1 by omega,
        Polynomial.coeff_X_mul, coeff_X_pow_mul_add n m P]

private theorem cancel_rightEdge_monomials {K : Type*} [Field K] [CharZero K]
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
  refine Polynomial.ext fun m => ?_
  have hm := congrArg (fun p => p.coeff (m + 35)) hX35
  have hsh := coeff_X_pow_mul_add 35 m
    (Polynomial.C (4 : K) * (2 * u * Polynomial.derivative v - 3 * Polynomial.derivative u * v))
  rw [hsh, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_zero] at hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (by norm_num : (4 : K) ≠ 0))

/-- Over any field `K` of characteristic zero, any pair `(P, Q)` supported in the Case 1 polygons
of GGHV Proposition 4.3 (`(8, 28)` / degree pair `(72, 108)`) with `coeffXY P 8 14 ≠ 0`,
`coeffXY P 8 16 ≠ 0`, and `[P, Q] = κ x^2` (`κ ≠ 0`) unconditionally satisfies:
- `bandPneg1 P ≠ 0` (its weight-`(-1)` band `y P_{-1}(x y^2)` does not vanish),
- `coeffXY P 8 15 ≠ 0` and `(coeffXY P 8 15) ^ 2 = 4 * coeffXY P 8 16 * coeffXY P 8 14`,
- `coeffXY Q 12 21 ≠ 0` and `coeffXY Q 12 24 ≠ 0`,
- `coeffXY P 1 0 ≠ 0` and `coeffXY Q 2 1 ≠ 0`. -/
theorem caseOne_negativeBand_and_boundary_forcing {K : Type*} [Field K] [CharZero K]
    {P Q : MvPolynomial (Fin 2) K} {κ : K}
    (hκ : κ ≠ 0)
    (hP : SupportedIn inCaseOnePolygonP P)
    (hQ : SupportedIn inCaseOnePolygonQ Q)
    (h814 : coeffXY P 8 14 ≠ 0)
    (h816 : coeffXY P 8 16 ≠ 0)
    (hBr : jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0 ^ 2) :
    bandPneg1 P ≠ 0 ∧
      coeffXY P 8 15 ≠ 0 ∧
      (coeffXY P 8 15) ^ 2 = 4 * coeffXY P 8 16 * coeffXY P 8 14 ∧
      coeffXY Q 12 21 ≠ 0 ∧
      coeffXY Q 12 24 ≠ 0 ∧
      coeffXY P 1 0 ≠ 0 ∧
      coeffXY Q 2 1 ≠ 0 := by
  let C := bandP2 P
  let B := bandP1 P
  let A := bandP0 P
  let Pm1 := bandPneg1 P
  let G := bandQ3 Q
  let F := bandQ2 Q
  let E := bandQ1 Q
  let D := bandQ0 Q
  obtain ⟨hODE4, hODE3, hODE2, hODE1⟩ := caseOne_darboux_bands hP hQ hBr
  have hC_deg : C.natDegree ≤ 7 := natDegree_bandP2_le P
  have hB_deg : B.natDegree ≤ 7 := natDegree_bandP1_le P
  have hA_deg : A.natDegree ≤ 8 := natDegree_bandP0_le P
  have hG_deg : G.natDegree ≤ 10 := natDegree_bandQ3_le Q
  have hF_deg : F.natDegree ≤ 11 := natDegree_bandQ2_le Q
  have hE_deg : E.natDegree ≤ 11 := natDegree_bandQ1_le Q
  have hD_deg : D.natDegree ≤ 12 := natDegree_bandQ0_le Q
  have hc7_eq : C.coeff 7 = coeffXY P 8 14 := by
    dsimp [C, bandP2]
    rw [coeff_sum_range_C_mul_X_pow]
    simp
  have hb7_eq : B.coeff 7 = coeffXY P 8 15 := by
    dsimp [B, bandP1]
    rw [coeff_sum_range_C_mul_X_pow]
    simp
  have ha8_eq : A.coeff 8 = coeffXY P 8 16 := by
    dsimp [A, bandP0]
    rw [coeff_sum_range_C_mul_X_pow]
    simp
  have hg10_eq : G.coeff 10 = coeffXY Q 12 21 := by
    dsimp [G, bandQ3]
    rw [coeff_sum_range_C_mul_X_pow]
    simp
  have hc7 : C.coeff 7 ≠ 0 := by rw [hc7_eq]; exact h814
  have ha8 : A.coeff 8 ≠ 0 := by rw [ha8_eq]; exact h816
  obtain ⟨hg10, w, γ, hw_quintic, hγ_ne, hCs_eq, hGs_eq⟩ :=
    belyi_top_band_classification hκ hC_deg hc7 hG_deg hODE4
  have h12_21 : coeffXY Q 12 21 ≠ 0 := by rw [← hg10_eq]; exact hg10
  have hv_ne : rightEdgeV Q ≠ 0 := by
    intro hv0
    have h0 := congrArg (fun p => p.coeff 0) hv0
    unfold rightEdgeV at h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow] at h0
    norm_num at h0
    exact h12_21 h0
  have hEdgeComm :
      2 * rightEdgeU P * Polynomial.derivative (rightEdgeV Q) =
        3 * Polynomial.derivative (rightEdgeU P) * rightEdgeV Q :=
    cancel_rightEdge_monomials (caseOne_rightEdge_commutation hP hQ hBr)
  obtain ⟨_, h12_24, α, hα_ne, hu_fac, _⟩ :=
    rightEdge_square_cube_factorization h814 h816 hv_ne hEdgeComm
  have hu_exp :
      Polynomial.C (coeffXY P 8 16) * (Polynomial.X + Polynomial.C α) ^ 2 =
        Polynomial.C (coeffXY P 8 16 * α ^ 2) +
          Polynomial.C (2 * coeffXY P 8 16 * α) * Polynomial.X +
          Polynomial.C (coeffXY P 8 16) * Polynomial.X ^ 2 := by
    calc
      Polynomial.C (coeffXY P 8 16) * (Polynomial.X + Polynomial.C α) ^ 2
        = Polynomial.C (coeffXY P 8 16) * (Polynomial.C α * Polynomial.C α) +
            (Polynomial.C (2 : K) * Polynomial.C (coeffXY P 8 16) * Polynomial.C α) *
              Polynomial.X +
            Polynomial.C (coeffXY P 8 16) * Polynomial.X ^ 2 := by
            simp only [map_ofNat]
            ring
      _ = Polynomial.C (coeffXY P 8 16 * α ^ 2) +
            Polynomial.C (2 * coeffXY P 8 16 * α) * Polynomial.X +
            Polynomial.C (coeffXY P 8 16) * Polynomial.X ^ 2 := by
            simp only [← Polynomial.C_mul, sq]
  have hu_c0 : coeffXY P 8 14 = coeffXY P 8 16 * α ^ 2 := by
    have h := congrArg (fun p => p.coeff 0) hu_fac
    rw [hu_exp] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow] at h
    norm_num at h
    exact h
  have hu_c1 : coeffXY P 8 15 = 2 * coeffXY P 8 16 * α := by
    have h := congrArg (fun p => p.coeff 1) hu_fac
    rw [hu_exp] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow] at h
    norm_num at h
    exact h
  have h815 : coeffXY P 8 15 ≠ 0 := by
    rw [hu_c1]
    exact mul_ne_zero (mul_ne_zero two_ne_zero h816) hα_ne
  have hDisc : (coeffXY P 8 15) ^ 2 = 4 * coeffXY P 8 16 * coeffXY P 8 14 := by
    rw [hu_c1, hu_c0]
    ring
  have hb7 : B.coeff 7 ≠ 0 := by rw [hb7_eq]; exact h815
  have hb7_sq : (B.coeff 7) ^ 2 = 4 * A.coeff 8 * C.coeff 7 := by
    rw [hb7_eq, ha8_eq, hc7_eq]
    exact hDisc
  let c7 := C.coeff 7
  let b7 := B.coeff 7
  let a8 := A.coeff 8
  let g10 := G.coeff 10
  let β : K := 2 * c7 * b7⁻¹
  have hβ_ne : β ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hc7) (inv_ne_zero hb7)
  let αC : K := (c7 * γ ^ 7)⁻¹
  let αB : K := β * (c7 * γ ^ 7)⁻¹
  let αA : K := β ^ 2 * (c7 * γ ^ 8)⁻¹
  let αPm1 : K := β ^ 3 * (c7 * γ ^ 8)⁻¹
  let αG : K := (g10 * γ ^ 10)⁻¹
  let αF : K := β * (g10 * γ ^ 11)⁻¹
  let αE : K := β ^ 2 * (g10 * γ ^ 11)⁻¹
  let αD : K := β ^ 3 * (g10 * γ ^ 12)⁻¹
  let Cs := QwPoly.toPoly w certCs
  let Gs := QwPoly.toPoly w certGs
  let Bn := Polynomial.C αB * scaleZ γ B
  let An := Polynomial.C αA * scaleZ γ A
  let Pm1n := Polynomial.C αPm1 * scaleZ γ Pm1
  let Fn := Polynomial.C αF * scaleZ γ F
  let En := Polynomial.C αE * scaleZ γ E
  let Dn := Polynomial.C αD * scaleZ γ D
  have hCs_scale : Polynomial.C αC * scaleZ γ C = Cs := hCs_eq
  have hGs_scale : Polynomial.C αG * scaleZ γ G = Gs := hGs_eq
  have hBn_deg : Bn.natDegree ≤ 7 :=
    natDegree_C_mul_le_of_le αB (natDegree_scaleZ_le γ hB_deg)
  have hAn_deg : An.natDegree ≤ 8 :=
    natDegree_C_mul_le_of_le αA (natDegree_scaleZ_le γ hA_deg)
  have hFn_deg : Fn.natDegree ≤ 11 :=
    natDegree_C_mul_le_of_le αF (natDegree_scaleZ_le γ hF_deg)
  have hEn_deg : En.natDegree ≤ 11 :=
    natDegree_C_mul_le_of_le αE (natDegree_scaleZ_le γ hE_deg)
  have hDn_deg : Dn.natDegree ≤ 12 :=
    natDegree_C_mul_le_of_le αD (natDegree_scaleZ_le γ hD_deg)
  have hBn_top : Bn.coeff 7 = 2 := by
    dsimp [Bn, αB, β, c7, b7]
    rw [Polynomial.coeff_C_mul, coeff_scaleZ]
    field_simp [hc7, hb7, hγ_ne]
  have hAn_top : An.coeff 8 = 1 := by
    dsimp [An, αA, β, c7, b7, a8]
    rw [Polynomial.coeff_C_mul, coeff_scaleZ]
    have hγ8 : γ ^ 8 ≠ 0 := pow_ne_zero 8 hγ_ne
    field_simp [hc7, hb7, hγ8]
    linear_combination -hb7_sq
  have hFn_c0 : Fn.coeff 0 = 0 := by
    dsimp [Fn, F]
    rw [Polynomial.coeff_C_mul, coeff_scaleZ, bandQ2_coeff_zero_of_caseOne hQ, mul_zero, mul_zero]
  have hEuler : ∀ (αs : K) (U : Polynomial K),
      Polynomial.X * Polynomial.derivative (Polynomial.C αs * scaleZ γ U) =
        Polynomial.C αs * scaleZ γ (Polynomial.X * Polynomial.derivative U) := by
    intro αs U
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      ← mul_assoc, mul_comm Polynomial.X (Polynomial.C αs), mul_assoc,
      X_mul_derivative_scaleZ]
  have hDeriv : ∀ (αs : K) (U : Polynomial K),
      Polynomial.derivative (Polynomial.C αs * scaleZ γ U) =
        Polynomial.C (αs * γ) * scaleZ γ (Polynomial.derivative U) := by
    intro αs U
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      derivative_scaleZ, ← mul_assoc, Polynomial.C_mul]
  have hE3_norm : e3Op Cs Gs Bn Fn = 0 := by
    have hMul :
        αB * αG = β * (c7 * g10 * γ ^ 17)⁻¹ ∧
        αC * (αF * γ) = β * (c7 * g10 * γ ^ 17)⁻¹ ∧
        αF * (αC * γ) = β * (c7 * g10 * γ ^ 17)⁻¹ := by
      dsimp [αC, αB, αG, αF]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp [hc7, hg10, hγ_ne]
    unfold e3Op
    rw [← hCs_scale, ← hGs_scale]
    dsimp [Bn, Fn]
    have hScale :
        Polynomial.X *
          ((Polynomial.C αB * scaleZ γ B) *
              Polynomial.derivative (Polynomial.C αG * scaleZ γ G) -
            3 * (Polynomial.C αG * scaleZ γ G) *
              Polynomial.derivative (Polynomial.C αB * scaleZ γ B)) -
          (Polynomial.C αB * scaleZ γ B) * (Polynomial.C αG * scaleZ γ G) +
          2 *
            ((Polynomial.C αC * scaleZ γ C) *
                Polynomial.derivative (Polynomial.C αF * scaleZ γ F) -
              (Polynomial.C αF * scaleZ γ F) *
                Polynomial.derivative (Polynomial.C αC * scaleZ γ C)) =
        Polynomial.C (αB * αG) *
          scaleZ γ (Polynomial.X * (B * Polynomial.derivative G - 3 * G * Polynomial.derivative B) -
            B * G) +
        Polynomial.C (αC * (αF * γ)) * scaleZ γ (2 * (C * Polynomial.derivative F)) -
        Polynomial.C (αF * (αC * γ)) * scaleZ γ (2 * (F * Polynomial.derivative C)) := by
      have h1 := hEuler αG G
      have h2 := hEuler αB B
      have h3 := hDeriv αF F
      have h4 := hDeriv αC C
      have hrw1 :
          Polynomial.X *
            ((Polynomial.C αB * scaleZ γ B) *
                Polynomial.derivative (Polynomial.C αG * scaleZ γ G) -
              3 * (Polynomial.C αG * scaleZ γ G) *
                Polynomial.derivative (Polynomial.C αB * scaleZ γ B)) =
          (Polynomial.C αB * scaleZ γ B) *
            (Polynomial.X * Polynomial.derivative (Polynomial.C αG * scaleZ γ G)) -
          3 * (Polynomial.C αG * scaleZ γ G) *
            (Polynomial.X * Polynomial.derivative (Polynomial.C αB * scaleZ γ B)) := by ring
      rw [hrw1, h1, h2, h3, h4]
      simp only [map_sub, map_mul, map_ofNat]
      ring
    rw [hScale, hMul.1, hMul.2.1, hMul.2.2]
    have hComb :
        Polynomial.C (β * (c7 * g10 * γ ^ 17)⁻¹) *
            scaleZ γ (Polynomial.X * (B * Polynomial.derivative G - 3 * G * Polynomial.derivative B) -
              B * G) +
          Polynomial.C (β * (c7 * g10 * γ ^ 17)⁻¹) * scaleZ γ (2 * (C * Polynomial.derivative F)) -
          Polynomial.C (β * (c7 * g10 * γ ^ 17)⁻¹) * scaleZ γ (2 * (F * Polynomial.derivative C)) =
        Polynomial.C (β * (c7 * g10 * γ ^ 17)⁻¹) *
          scaleZ γ
            (Polynomial.X * (B * Polynomial.derivative G - 3 * G * Polynomial.derivative B) - B * G +
              2 * (C * Polynomial.derivative F - F * Polynomial.derivative C)) := by
      simp only [map_add, map_sub, map_mul, map_ofNat]
      ring
    rw [hComb, hODE3, map_zero, mul_zero]
  have hE2_norm :
      Polynomial.X *
        (Bn * Polynomial.derivative Fn - 2 * Fn * Polynomial.derivative Bn +
          2 * Cs * Polynomial.derivative En - En * Polynomial.derivative Cs -
          3 * Gs * Polynomial.derivative An) +
        Cs * En - Bn * Fn = 0 := by
    let μ2 : K := β ^ 2 * (c7 * g10 * γ ^ 18)⁻¹
    have hBF : αB * αF = μ2 := by
      dsimp [αB, αF, μ2]; field_simp [hc7, hg10, hγ_ne]
    have hCE : αC * αE = μ2 := by
      dsimp [αC, αE, μ2]; field_simp [hc7, hg10, hγ_ne]
    have hGA : αG * αA = μ2 := by
      dsimp [αG, αA, μ2]; field_simp [hc7, hg10, hγ_ne]
    rw [← hCs_scale, ← hGs_scale]
    dsimp [Bn, Fn, En, An]
    have hhrw :
        Polynomial.X *
          ((Polynomial.C αB * scaleZ γ B) * Polynomial.derivative (Polynomial.C αF * scaleZ γ F) -
            2 * (Polynomial.C αF * scaleZ γ F) *
              Polynomial.derivative (Polynomial.C αB * scaleZ γ B) +
            2 * (Polynomial.C αC * scaleZ γ C) *
              Polynomial.derivative (Polynomial.C αE * scaleZ γ E) -
            (Polynomial.C αE * scaleZ γ E) *
              Polynomial.derivative (Polynomial.C αC * scaleZ γ C) -
            3 * (Polynomial.C αG * scaleZ γ G) *
              Polynomial.derivative (Polynomial.C αA * scaleZ γ A)) +
          (Polynomial.C αC * scaleZ γ C) * (Polynomial.C αE * scaleZ γ E) -
          (Polynomial.C αB * scaleZ γ B) * (Polynomial.C αF * scaleZ γ F) =
        (Polynomial.C αB * scaleZ γ B) *
          (Polynomial.X * Polynomial.derivative (Polynomial.C αF * scaleZ γ F)) -
        2 * (Polynomial.C αF * scaleZ γ F) *
          (Polynomial.X * Polynomial.derivative (Polynomial.C αB * scaleZ γ B)) +
        2 * (Polynomial.C αC * scaleZ γ C) *
          (Polynomial.X * Polynomial.derivative (Polynomial.C αE * scaleZ γ E)) -
        (Polynomial.C αE * scaleZ γ E) *
          (Polynomial.X * Polynomial.derivative (Polynomial.C αC * scaleZ γ C)) -
        3 * (Polynomial.C αG * scaleZ γ G) *
          (Polynomial.X * Polynomial.derivative (Polynomial.C αA * scaleZ γ A)) +
        (Polynomial.C αC * scaleZ γ C) * (Polynomial.C αE * scaleZ γ E) -
        (Polynomial.C αB * scaleZ γ B) * (Polynomial.C αF * scaleZ γ F) := by ring
    rw [hhrw, hEuler αF F, hEuler αB B, hEuler αE E, hEuler αC C, hEuler αA A]
    have hFactor :
        (Polynomial.C αB * scaleZ γ B) *
            (Polynomial.C αF * scaleZ γ (Polynomial.X * Polynomial.derivative F)) -
          2 * (Polynomial.C αF * scaleZ γ F) *
            (Polynomial.C αB * scaleZ γ (Polynomial.X * Polynomial.derivative B)) +
          2 * (Polynomial.C αC * scaleZ γ C) *
            (Polynomial.C αE * scaleZ γ (Polynomial.X * Polynomial.derivative E)) -
          (Polynomial.C αE * scaleZ γ E) *
            (Polynomial.C αC * scaleZ γ (Polynomial.X * Polynomial.derivative C)) -
          3 * (Polynomial.C αG * scaleZ γ G) *
            (Polynomial.C αA * scaleZ γ (Polynomial.X * Polynomial.derivative A)) +
          (Polynomial.C αC * scaleZ γ C) * (Polynomial.C αE * scaleZ γ E) -
          (Polynomial.C αB * scaleZ γ B) * (Polynomial.C αF * scaleZ γ F) =
        Polynomial.C (αB * αF) *
          scaleZ γ (Polynomial.X * (B * Polynomial.derivative F - 2 * F * Polynomial.derivative B) -
            B * F) +
        Polynomial.C (αC * αE) *
          scaleZ γ (Polynomial.X * (2 * C * Polynomial.derivative E - E * Polynomial.derivative C) +
            C * E) -
        Polynomial.C (αG * αA) *
          scaleZ γ (Polynomial.X * (3 * G * Polynomial.derivative A)) := by
      simp only [map_add, map_sub, map_mul, map_ofNat]
      ring
    rw [hFactor, hBF, hCE, hGA]
    have hComb :
        Polynomial.C μ2 *
            scaleZ γ (Polynomial.X * (B * Polynomial.derivative F - 2 * F * Polynomial.derivative B) -
              B * F) +
          Polynomial.C μ2 *
            scaleZ γ (Polynomial.X * (2 * C * Polynomial.derivative E - E * Polynomial.derivative C) +
              C * E) -
          Polynomial.C μ2 *
            scaleZ γ (Polynomial.X * (3 * G * Polynomial.derivative A)) =
        Polynomial.C μ2 *
          scaleZ γ
            (Polynomial.X *
              (B * Polynomial.derivative F - 2 * F * Polynomial.derivative B +
                2 * C * Polynomial.derivative E - E * Polynomial.derivative C -
                3 * G * Polynomial.derivative A) +
              C * E - B * F) := by
      simp only [map_add, map_sub, map_mul, map_ofNat]
      ring
    rw [hComb, hODE2, map_zero, mul_zero]
  have hE1_norm :
      Polynomial.X * (Bn * Polynomial.derivative En - En * Polynomial.derivative Bn) +
        2 * (Cs * Polynomial.derivative Dn - Fn * Polynomial.derivative An) -
        (2 * Pm1n * Gs + Polynomial.X * Pm1n * Polynomial.derivative Gs +
          3 * Polynomial.X * Polynomial.derivative Pm1n * Gs) = 0 := by
    let μ1 : K := β ^ 3 * (c7 * g10 * γ ^ 18)⁻¹
    have hBE : αB * αE = μ1 := by
      dsimp [αB, αE, μ1]; field_simp [hc7, hg10, hγ_ne]
    have hCD : αC * (αD * γ) = μ1 := by
      dsimp [αC, αD, μ1]; field_simp [hc7, hg10, hγ_ne]
    have hFA : αF * (αA * γ) = μ1 := by
      dsimp [αF, αA, μ1]; field_simp [hc7, hg10, hγ_ne]
    have hPG : αPm1 * αG = μ1 := by
      dsimp [αPm1, αG, μ1]; field_simp [hc7, hg10, hγ_ne]
    rw [← hCs_scale, ← hGs_scale]
    dsimp [Bn, En, Dn, Fn, An, Pm1n]
    have hhrw :
        Polynomial.X *
          ((Polynomial.C αB * scaleZ γ B) * Polynomial.derivative (Polynomial.C αE * scaleZ γ E) -
            (Polynomial.C αE * scaleZ γ E) *
              Polynomial.derivative (Polynomial.C αB * scaleZ γ B)) +
          2 *
            ((Polynomial.C αC * scaleZ γ C) *
                Polynomial.derivative (Polynomial.C αD * scaleZ γ D) -
              (Polynomial.C αF * scaleZ γ F) *
                Polynomial.derivative (Polynomial.C αA * scaleZ γ A)) -
          (2 * (Polynomial.C αPm1 * scaleZ γ Pm1) * (Polynomial.C αG * scaleZ γ G) +
            Polynomial.X * (Polynomial.C αPm1 * scaleZ γ Pm1) *
              Polynomial.derivative (Polynomial.C αG * scaleZ γ G) +
            3 * Polynomial.X * Polynomial.derivative (Polynomial.C αPm1 * scaleZ γ Pm1) *
              (Polynomial.C αG * scaleZ γ G)) =
        (Polynomial.C αB * scaleZ γ B) *
          (Polynomial.X * Polynomial.derivative (Polynomial.C αE * scaleZ γ E)) -
        (Polynomial.C αE * scaleZ γ E) *
          (Polynomial.X * Polynomial.derivative (Polynomial.C αB * scaleZ γ B)) +
        2 *
          ((Polynomial.C αC * scaleZ γ C) *
              Polynomial.derivative (Polynomial.C αD * scaleZ γ D) -
            (Polynomial.C αF * scaleZ γ F) *
              Polynomial.derivative (Polynomial.C αA * scaleZ γ A)) -
        (2 * (Polynomial.C αPm1 * scaleZ γ Pm1) * (Polynomial.C αG * scaleZ γ G) +
          (Polynomial.C αPm1 * scaleZ γ Pm1) *
            (Polynomial.X * Polynomial.derivative (Polynomial.C αG * scaleZ γ G)) +
          3 * (Polynomial.X * Polynomial.derivative (Polynomial.C αPm1 * scaleZ γ Pm1)) *
            (Polynomial.C αG * scaleZ γ G)) := by ring
    rw [hhrw, hEuler αE E, hEuler αB B, hDeriv αD D, hDeriv αA A, hEuler αG G, hEuler αPm1 Pm1]
    have hFactor :
        (Polynomial.C αB * scaleZ γ B) *
            (Polynomial.C αE * scaleZ γ (Polynomial.X * Polynomial.derivative E)) -
          (Polynomial.C αE * scaleZ γ E) *
            (Polynomial.C αB * scaleZ γ (Polynomial.X * Polynomial.derivative B)) +
          2 *
            ((Polynomial.C αC * scaleZ γ C) *
                (Polynomial.C (αD * γ) * scaleZ γ (Polynomial.derivative D)) -
              (Polynomial.C αF * scaleZ γ F) *
                (Polynomial.C (αA * γ) * scaleZ γ (Polynomial.derivative A))) -
          (2 * (Polynomial.C αPm1 * scaleZ γ Pm1) * (Polynomial.C αG * scaleZ γ G) +
            (Polynomial.C αPm1 * scaleZ γ Pm1) *
              (Polynomial.C αG * scaleZ γ (Polynomial.X * Polynomial.derivative G)) +
            3 * (Polynomial.C αPm1 * scaleZ γ (Polynomial.X * Polynomial.derivative Pm1)) *
              (Polynomial.C αG * scaleZ γ G)) =
        Polynomial.C (αB * αE) *
          scaleZ γ (Polynomial.X * (B * Polynomial.derivative E - E * Polynomial.derivative B)) +
        Polynomial.C (αC * (αD * γ)) * scaleZ γ (2 * (C * Polynomial.derivative D)) -
        Polynomial.C (αF * (αA * γ)) * scaleZ γ (2 * (F * Polynomial.derivative A)) -
        Polynomial.C (αPm1 * αG) *
          scaleZ γ
            (2 * Pm1 * G + Polynomial.X * Pm1 * Polynomial.derivative G +
              3 * Polynomial.X * Polynomial.derivative Pm1 * G) := by
      simp only [map_add, map_sub, map_mul, map_ofNat]
      ring
    rw [hFactor, hBE, hCD, hFA, hPG]
    have hComb :
        Polynomial.C μ1 *
            scaleZ γ (Polynomial.X * (B * Polynomial.derivative E - E * Polynomial.derivative B)) +
          Polynomial.C μ1 * scaleZ γ (2 * (C * Polynomial.derivative D)) -
          Polynomial.C μ1 * scaleZ γ (2 * (F * Polynomial.derivative A)) -
          Polynomial.C μ1 *
            scaleZ γ
              (2 * Pm1 * G + Polynomial.X * Pm1 * Polynomial.derivative G +
                3 * Polynomial.X * Polynomial.derivative Pm1 * G) =
        Polynomial.C μ1 *
          scaleZ γ
            (Polynomial.X * (B * Polynomial.derivative E - E * Polynomial.derivative B) +
              2 * (C * Polynomial.derivative D - F * Polynomial.derivative A) -
              (2 * Pm1 * G + Polynomial.X * Pm1 * Polynomial.derivative G +
                3 * Polynomial.X * Polynomial.derivative Pm1 * G)) := by
      simp only [map_add, map_sub, map_mul, map_ofNat]
      ring
    rw [hComb, hODE1, map_zero, mul_zero]
  obtain ⟨hBn_pencil, hFn_pencil⟩ :=
    middle_band_classification hw_quintic hBn_deg hBn_top hFn_deg hFn_c0 hE3_norm
  have hPm1n_ne : Pm1n ≠ 0 :=
    adjoint_nullstellensatz_obstruction hw_quintic hAn_deg hAn_top hEn_deg hDn_deg
      hBn_pencil hFn_pencil hE2_norm hE1_norm
  have hPm1_ne : bandPneg1 P ≠ 0 := by
    intro h0
    apply hPm1n_ne
    dsimp [Pm1n, Pm1]
    rw [h0, map_zero, mul_zero]
  obtain ⟨h10_mem, h21_mem⟩ := support_one_zero_and_two_one_forced_caseOne hP hQ hBr hκ
  have h10_ne : coeffXY P 1 0 ≠ 0 := MvPolynomial.mem_support_iff.mp h10_mem
  have h21_ne : coeffXY Q 2 1 ≠ 0 := MvPolynomial.mem_support_iff.mp h21_mem
  exact ⟨hPm1_ne, h815, hDisc, h12_21, h12_24, h10_ne, h21_ne⟩

/-- **Case 1 negative-band support forcing**: over any field `K` of characteristic zero, any
solution `(P, Q)` to `[P, Q] = κ x^2` (`κ ≠ 0`) supported in the Case 1 polygons of GGHV
Proposition 4.3 (`(8, 28)` / degree pair `(72, 108)`) with `coeffXY P 8 14 ≠ 0` and
`coeffXY P 8 16 ≠ 0` must contain at least one lattice point `(k, 2k + 1)` (`0 ≤ k ≤ 7`) on the
negative Darboux weight line `2i - j = -1` in the support of `P`. -/
theorem caseOne_negativeBand_support_forcing {K : Type*} [Field K] [CharZero K]
    {P Q : MvPolynomial (Fin 2) K} {κ : K}
    (hκ : κ ≠ 0)
    (hP : SupportedIn inCaseOnePolygonP P)
    (hQ : SupportedIn inCaseOnePolygonQ Q)
    (h814 : coeffXY P 8 14 ≠ 0)
    (h816 : coeffXY P 8 16 ≠ 0)
    (hBr : jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0 ^ 2) :
    ∃ k ∈ Finset.range 8, coeffXY P k (2 * k + 1) ≠ 0 := by
  have hPm1_ne := (caseOne_negativeBand_and_boundary_forcing hκ hP hQ h814 h816 hBr).1
  by_contra hAll0
  push Not at hAll0
  apply hPm1_ne
  unfold bandPneg1
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [hAll0 k hk, map_zero, zero_mul]

/-- **Unconditional exclusion of Case 2 for the `(72, 108)` planar Jacobian Conjecture**: over any
field `K` of characteristic zero, there exist no bivariate polynomials `P, Q ∈ K[x, y]` and
nonzero scalar `κ ∈ K` supported in the Case 2 polygons `inCaseTwoPolygonP` and `inCaseTwoPolygonQ`
of Guccione, Guccione, Horruitiner, and Valqui (`arXiv:2204.14178`, Proposition 4.3, root-corner
`(8, 28)` / degree pair `(72, 108)`) with `coeffXY P 8 14 ≠ 0`, `coeffXY P 8 16 ≠ 0`, and
`[P, Q] = κ x^2`. -/
theorem not_exists_caseTwo_jacobian_counterexample {K : Type*} [Field K] [CharZero K] :
    ¬ ∃ (P Q : MvPolynomial (Fin 2) K) (κ : K),
        κ ≠ 0 ∧
        SupportedIn inCaseTwoPolygonP P ∧
        SupportedIn inCaseTwoPolygonQ Q ∧
        coeffXY P 8 14 ≠ 0 ∧
        coeffXY P 8 16 ≠ 0 ∧
        jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0 ^ 2 := by
  rintro ⟨P, Q, κ, hκ, hP2, hQ2, h814, h816, hBr⟩
  have hPm1_ne :=
    (caseOne_negativeBand_and_boundary_forcing hκ
      (supportedIn_caseOneP_of_caseTwoP hP2)
      (supportedIn_caseOneQ_of_caseTwoQ hQ2)
      h814 h816 hBr).1
  exact hPm1_ne (bandPneg1_eq_zero_of_caseTwo hP2)

end RightEdgeAndCaseTwoExclusion

end TruthMines.JacobianConjecture
