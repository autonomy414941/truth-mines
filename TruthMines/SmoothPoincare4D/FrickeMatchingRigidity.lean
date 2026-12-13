/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.ComputeDegree

/-!
# Fricke Matching Charts, Markoff-Cubic `𝔸¹`-Rigidity, and Knot-Bar Quartic Invariants

Machine-checked algebraic core of Pillar II of the December 2026 Khovanov skein lasagna
exotic 4-sphere constructions — covering both Qiuyu Ren's knot-free product-bar width-reduction
proof (*An exotic four-sphere detected by Khovanov homology*, Sections 4 & 8) and OpenAI's
double-twist satellite knot-bar matching-surface proof (*Exotic four-spheres detected by Khovanov
homology*, `X-param.tex`, Section 3):

1. **Universal `2 × 2` Adjugate-Commutator Trace Identity & `PGL₂` Squared-Trace Fricke Equation**
   (`mat2_trace_mul_adj_comm_eq`, `sl2_trace_commutator_eq_fricke`, `pgl2_squared_trace_fricke_eq` —
   Lemma 4.1(1) and Section 8.2 Equation (9) of Ren).
2. **Pair-of-Pants Reducibility Nonvanishing & Étale Three-Bar Matching Chart Discriminants**
   (`pants_reducibility_eval_zero_eq_sixteen`, `three_bar_discriminants_ne_zero` — Lemmas 4.2(2)
   and 4.5(b) of Ren).
3. **Vieta Degree-Descent `𝔸¹`-Rigidity on Markoff-Type Affine Cubic Surfaces and Sweep Rigidity
   on Bars `03` and `12`** (`markoff_cubic_exists_vieta_orbit_const`, `vietaOrbit_eRk_eq`,
   `transcendental_of_markoffCubicPt_of_two_le_eRk`, `markoff_cubic_polynomial_curve_constant`,
   `bar03_sweep_polynomial_family_constant`, `bar12_sweep_polynomial_family_constant`, and
   generic-point non-vacuity `exists_bar03_generic_pin_witness` — Lemma 8.5 of Ren).
4. **Knot-Bar Binary Quartic Invariants `i(T)` and `j₄(T)` Modulo `101`**
   (`knot_bar_quartic_invariants_coprime_mod101` — `X-param.tex`, Proposition 3.2): first-principles
   derivation from the conic parametrization `(q, Q, h, H') = (2, 3, 1, 2)` proving exact degrees
   `12` and `18`, Bézout coprimality `IsCoprime i j₄` in `(ZMod 101)[X]`, and nonvanishing
   discriminant `4 i ^ 3 - j₄ ^ 2 ≠ 0`.
-/

namespace TruthMines.SmoothPoincare4D

open Polynomial Matrix Subalgebra

/-! ## Section 1: Universal `SL₂` / `PGL₂` Fricke Commutator-Trace Identities -/

section FrickeTrace

/-- Explicit `2 × 2` adjugate matrix `[[A₁₁, -A₀₁], [-A₁₀, A₀₀]]`. For `A.det = 1`, `mat2Adj A` is
the two-sided inverse of `A` in `Matrix (Fin 2) (Fin 2) R`. -/
def mat2Adj {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![A 1 1, -A 0 1; -A 1 0, A 0 0]

/-- Two-sided inverse relation `A * mat2Adj A = A.det • 1` and `mat2Adj A * A = A.det • 1`. -/
theorem mat2_mul_adj {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * mat2Adj A = A.det • (1 : Matrix (Fin 2) (Fin 2) R) ∧
      mat2Adj A * A = A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat2Adj, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Universal `2 × 2` Adjugate-Commutator Trace Identity**:
For arbitrary `2 × 2` matrices `A, B` over any commutative ring `R`,
`tr(A B A* B*) = (det B)(tr A)² + (det A)(tr B)² + tr(A B)² - (tr A)(tr B) tr(A B) - 2(det A)(det B)`.
-/
theorem mat2_trace_mul_adj_comm_eq {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B * mat2Adj A * mat2Adj B).trace =
      B.det * A.trace ^ 2 + A.det * B.trace ^ 2 + (A * B).trace ^ 2 -
        A.trace * B.trace * (A * B).trace - 2 * A.det * B.det := by
  simp only [mat2Adj, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- **`SL₂(R)` Fricke Commutator-Trace Identity (Lemma 4.1(1) of Ren)**:
For `2 × 2` determinant-one matrices `A, B` over any commutative ring `R`,
`tr(A B A⁻¹ B⁻¹) = (tr A)² + (tr B)² + tr(A B)² - (tr A)(tr B) tr(A B) - 2`. -/
theorem sl2_trace_commutator_eq_fricke {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) (hA : A.det = 1) (hB : B.det = 1) :
    (A * B * mat2Adj A * mat2Adj B).trace =
      A.trace ^ 2 + B.trace ^ 2 + (A * B).trace ^ 2 -
        A.trace * B.trace * (A * B).trace - 2 := by
  rw [mat2_trace_mul_adj_comm_eq, hA, hB]
  ring

/-- **`PGL₂` Squared-Trace Sweep Fricke Equation (Section 8.2 Equation (9) of Ren)**:
Whenever `p, r, w, c : R` satisfy the `SL₂` Fricke commutator-trace equation
`c = p ^ 2 + r ^ 2 + w ^ 2 - p * r * w - 2`, the sign-invariant squared traces
`P_a = p ^ 2`, `P_b = r ^ 2`, `P_ab = w ^ 2`, `P_d = c ^ 2` and `σ = P_a + P_b + P_ab - 2`
satisfy `(σ ^ 2 + P_a * P_b * P_ab - P_d) ^ 2 = 4 * σ ^ 2 * P_a * P_b * P_ab`. -/
theorem pgl2_squared_trace_fricke_eq {R : Type*} [CommRing R]
    {p r w c : R} (hfricke : c = p ^ 2 + r ^ 2 + w ^ 2 - p * r * w - 2) :
    let P_a := p ^ 2
    let P_b := r ^ 2
    let P_ab := w ^ 2
    let P_d := c ^ 2
    let σ := P_a + P_b + P_ab - 2
    (σ ^ 2 + P_a * P_b * P_ab - P_d) ^ 2 = 4 * σ ^ 2 * P_a * P_b * P_ab := by
  dsimp only
  subst hfricke
  ring

end FrickeTrace

/-! ## Section 2: Pair-of-Pants Reducibility and Three-Bar Étale Matching Discriminants -/

section MatchingChart

/-- Pair-of-pants `PGL₂` reducibility polynomial `(t₁ + t₂ + t₃ - 4)² - t₁ t₂ t₃`
(Lemma 4.5(a) of Ren). -/
def pantsReducibilityPoly {R : Type*} [CommRing R] (t₁ t₂ t₃ : R) : R :=
  (t₁ + t₂ + t₃ - 4) ^ 2 - t₁ * t₂ * t₃

/-- **Constant-Term Nonvanishing of Pants Reducibility Fractions (Lemma 4.5(b) of Ren)**:
In `MvPolynomial (Fin 4) R`, for *every* assignment `(i₁, i₂, i₃ : Fin 4)` of the four polygon
coordinates (allowing arbitrary variable repetitions), evaluating `pantsReducibilityPoly` at
`(0, 0, 0, 0)` yields `16`; hence over any ring where `(16 : R) ≠ 0`, every prescribed pants
reducibility denominator is nonzero in `MvPolynomial (Fin 4) R`. -/
theorem pants_reducibility_eval_zero_eq_sixteen {R : Type*} [CommRing R]
    (i₁ i₂ i₃ : Fin 4) :
    MvPolynomial.eval (fun _ : Fin 4 => (0 : R))
      (pantsReducibilityPoly
        (MvPolynomial.X i₁ : MvPolynomial (Fin 4) R)
        (MvPolynomial.X i₂)
        (MvPolynomial.X i₃)) = 16 := by
  simp only [pantsReducibilityPoly, map_sub, map_add, map_mul, map_pow, map_ofNat,
    MvPolynomial.eval_X]
  ring

theorem pants_reducibility_ne_zero {R : Type*} [CommRing R] (h16 : (16 : R) ≠ 0)
    (i₁ i₂ i₃ : Fin 4) :
    pantsReducibilityPoly
      (MvPolynomial.X i₁ : MvPolynomial (Fin 4) R)
      (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) ≠ 0 := by
  intro hzero
  have heval := pants_reducibility_eval_zero_eq_sixteen (R := R) i₁ i₂ i₃
  rw [hzero, map_zero] at heval
  exact h16 heval.symm

/-- Relative `z`-discriminant norm polynomial `((a - 4)(b - 4) - 8)² - 16 t` of the rank-4
free-pair presentation `c² = t`, `z² - a b z + a b (a + b - 2 - c) = 0` (Lemma 4.2 of Ren). -/
def barMatchingDiscriminant {R : Type*} [CommRing R] (a b t : R) : R :=
  ((a - 4) * (b - 4) - 8) ^ 2 - 16 * t

/-- **Nonvanishing of All Three Product-Bar Matching Discriminants (Lemma 4.2(2) of Ren)**:
Over any commutative ring `R` with `(16 : R) ≠ 0`, the three product-bar matching discriminants on
`(a, b, t) = (t₀, t₁, t₀)` (bar `03`), `(t₂, t₃, t₁)` (bar `12`), and `(t₂, t₀, t₃)` (bar `45`)
are all nonzero polynomials in `MvPolynomial (Fin 4) R`. -/
theorem three_bar_discriminants_ne_zero {R : Type*} [CommRing R] (h16 : (16 : R) ≠ 0) :
    let t : Fin 4 → MvPolynomial (Fin 4) R := MvPolynomial.X
    barMatchingDiscriminant (t 0) (t 1) (t 0) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 3) (t 1) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 0) (t 3) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hev := congrArg (MvPolynomial.eval ![5, 4, 0, 0]) h0
    simp only [barMatchingDiscriminant, map_sub, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_zero] at hev
    have hneg : ((5 - 4 : R) * (4 - 4) - 8) ^ 2 - 16 * 5 = -16 := by ring
    rw [hneg] at hev
    exact h16 (neg_eq_zero.mp hev)
  · intro h1
    have hev := congrArg (MvPolynomial.eval ![0, 5, 4, 0]) h1
    simp only [barMatchingDiscriminant, map_sub, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_X] at hev
    have hval : (![(0 : R), 5, 4, 0] 2 - 4) * (![(0 : R), 5, 4, 0] 3 - 4) - 8 = -8 := by
      simp
    have ht1 : ![(0 : R), 5, 4, 0] 1 = 5 := rfl
    rw [hval, ht1] at hev
    have hneg : (-8 : R) ^ 2 - 16 * 5 = -16 := by ring
    rw [hneg] at hev
    exact h16 (neg_eq_zero.mp hev)
  · intro h2
    have hev := congrArg (MvPolynomial.eval ![0, 0, 4, 5]) h2
    simp only [barMatchingDiscriminant, map_sub, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_X] at hev
    have hval : (![(0 : R), 0, 4, 5] 2 - 4) * (![(0 : R), 0, 4, 5] 0 - 4) - 8 = -8 := by
      simp
    have ht3 : ![(0 : R), 0, 4, 5] 3 = 5 := rfl
    rw [hval, ht3] at hev
    have hneg : (-8 : R) ^ 2 - 16 * 5 = -16 := by ring
    rw [hneg] at hev
    exact h16 (neg_eq_zero.mp hev)

end MatchingChart

/-! ## Section 3: Vieta Degree-Descent `𝔸¹`-Rigidity on Markoff-Type Affine Cubic Surfaces -/

section MarkoffRigidity

/-- Point `(x, y, z)` on the Markoff-type affine cubic surface
`x² + y² + z² + x y z = A x + B y + C₀ z + D` (Lemma 8.5 Equation (10) of Ren). -/
def MarkoffCubicPt {R : Type*} [CommRing R] (A B C₀ D x y z : R) : Prop :=
  x ^ 2 + y ^ 2 + z ^ 2 + x * y * z = A * x + B * y + C₀ * z + D

/-- Vieta root-flipping involution in the first coordinate `x ↦ A - x - y z`. -/
def vietaX {R : Type*} [CommRing R] (A : R) (p : R × R × R) : R × R × R :=
  (A - p.1 - p.2.1 * p.2.2, p.2.1, p.2.2)

/-- Vieta root-flipping involution in the second coordinate `y ↦ B - y - x z`. -/
def vietaY {R : Type*} [CommRing R] (B : R) (p : R × R × R) : R × R × R :=
  (p.1, B - p.2.1 - p.1 * p.2.2, p.2.2)

/-- Vieta root-flipping involution in the third coordinate `z ↦ C₀ - z - x y`. -/
def vietaZ {R : Type*} [CommRing R] (C₀ : R) (p : R × R × R) : R × R × R :=
  (p.1, p.2.1, C₀ - p.2.2 - p.1 * p.2.1)

theorem vietaX_involutive {R : Type*} [CommRing R] (A : R) (p : R × R × R) :
    vietaX A (vietaX A p) = p := by
  rcases p with ⟨x, y, z⟩
  simp only [vietaX, Prod.mk.injEq, and_true]
  ring

theorem vietaY_involutive {R : Type*} [CommRing R] (B : R) (p : R × R × R) :
    vietaY B (vietaY B p) = p := by
  rcases p with ⟨x, y, z⟩
  simp only [vietaY, Prod.mk.injEq, true_and, and_true]
  ring

theorem vietaZ_involutive {R : Type*} [CommRing R] (C₀ : R) (p : R × R × R) :
    vietaZ C₀ (vietaZ C₀ p) = p := by
  rcases p with ⟨x, y, z⟩
  simp only [vietaZ, Prod.mk.injEq, true_and]
  ring

theorem MarkoffCubicPt.vieta_x {R : Type*} [CommRing R] {A B C₀ D x y z : R}
    (h : MarkoffCubicPt A B C₀ D x y z) :
    MarkoffCubicPt A B C₀ D (A - x - y * z) y z := by
  unfold MarkoffCubicPt at h ⊢
  linear_combination h

theorem MarkoffCubicPt.vieta_y {R : Type*} [CommRing R] {A B C₀ D x y z : R}
    (h : MarkoffCubicPt A B C₀ D x y z) :
    MarkoffCubicPt A B C₀ D x (B - y - x * z) z := by
  unfold MarkoffCubicPt at h ⊢
  linear_combination h

theorem MarkoffCubicPt.vieta_z {R : Type*} [CommRing R] {A B C₀ D x y z : R}
    (h : MarkoffCubicPt A B C₀ D x y z) :
    MarkoffCubicPt A B C₀ D x y (C₀ - z - x * y) := by
  unfold MarkoffCubicPt at h ⊢
  linear_combination h

theorem MarkoffCubicPt.perm_xy {R : Type*} [CommRing R] {A B C₀ D x y z : R}
    (h : MarkoffCubicPt A B C₀ D x y z) :
    MarkoffCubicPt B A C₀ D y x z := by
  unfold MarkoffCubicPt at h ⊢
  linear_combination h

theorem MarkoffCubicPt.perm_xz {R : Type*} [CommRing R] {A B C₀ D x y z : R}
    (h : MarkoffCubicPt A B C₀ D x y z) :
    MarkoffCubicPt C₀ B A D z y x := by
  unfold MarkoffCubicPt at h ⊢
  linear_combination h

theorem MarkoffCubicPt.mul_vieta_x {R : Type*} [CommRing R] {A B C₀ D x y z : R}
    (h : MarkoffCubicPt A B C₀ D x y z) :
    x * (A - x - y * z) = y ^ 2 + z ^ 2 - B * y - C₀ * z - D := by
  unfold MarkoffCubicPt at h
  linear_combination -h

/-- Orbit of `p₀ = (x₀, y₀, z₀)` under the three Vieta polynomial involutions. -/
inductive MarkoffVietaOrbit {R : Type*} [CommRing R] (A B C₀ : R) (p₀ : R × R × R) :
    R × R × R → Prop
  | refl : MarkoffVietaOrbit A B C₀ p₀ p₀
  | stepX {p : R × R × R} :
      MarkoffVietaOrbit A B C₀ p₀ p → MarkoffVietaOrbit A B C₀ p₀ (vietaX A p)
  | stepY {p : R × R × R} :
      MarkoffVietaOrbit A B C₀ p₀ p → MarkoffVietaOrbit A B C₀ p₀ (vietaY B p)
  | stepZ {p : R × R × R} :
      MarkoffVietaOrbit A B C₀ p₀ p → MarkoffVietaOrbit A B C₀ p₀ (vietaZ C₀ p)

theorem MarkoffVietaOrbit.trans {R : Type*} [CommRing R] {A B C₀ : R}
    {p₀ p₁ p₂ : R × R × R}
    (h₁ : MarkoffVietaOrbit A B C₀ p₀ p₁) (h₂ : MarkoffVietaOrbit A B C₀ p₁ p₂) :
    MarkoffVietaOrbit A B C₀ p₀ p₂ := by
  induction h₂ with
  | refl => exact h₁
  | stepX _ ih => exact .stepX ih
  | stepY _ ih => exact .stepY ih
  | stepZ _ ih => exact .stepZ ih

theorem MarkoffVietaOrbit.preserve_cubic {R : Type*} [CommRing R] {A B C₀ D : R}
    {p₀ p : R × R × R}
    (h₀ : MarkoffCubicPt A B C₀ D p₀.1 p₀.2.1 p₀.2.2)
    (horb : MarkoffVietaOrbit A B C₀ p₀ p) :
    MarkoffCubicPt A B C₀ D p.1 p.2.1 p.2.2 := by
  induction horb with
  | refl => exact h₀
  | stepX _ ih => exact ih.vieta_x
  | stepY _ ih => exact ih.vieta_y
  | stepZ _ ih => exact ih.vieta_z

theorem MarkoffVietaOrbit.map_ringHom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {A B C₀ : R} {p₀ p : R × R × R}
    (horb : MarkoffVietaOrbit A B C₀ p₀ p) :
    MarkoffVietaOrbit (f A) (f B) (f C₀)
      (f p₀.1, f p₀.2.1, f p₀.2.2) (f p.1, f p.2.1, f p.2.2) := by
  induction horb with
  | refl => exact .refl
  | @stepX q _ ih =>
    have hstep : MarkoffVietaOrbit (f A) (f B) (f C₀) (f p₀.1, f p₀.2.1, f p₀.2.2)
        (vietaX (f A) (f q.1, f q.2.1, f q.2.2)) := .stepX ih
    simpa [vietaX, map_sub, map_mul] using hstep
  | @stepY q _ ih =>
    have hstep : MarkoffVietaOrbit (f A) (f B) (f C₀) (f p₀.1, f p₀.2.1, f p₀.2.2)
        (vietaY (f B) (f q.1, f q.2.1, f q.2.2)) := .stepY ih
    simpa [vietaY, map_sub, map_mul] using hstep
  | @stepZ q _ ih =>
    have hstep : MarkoffVietaOrbit (f A) (f B) (f C₀) (f p₀.1, f p₀.2.1, f p₀.2.2)
        (vietaZ (f C₀) (f q.1, f q.2.1, f q.2.2)) := .stepZ ih
    simpa [vietaZ, map_sub, map_mul] using hstep

theorem MarkoffVietaOrbit.eval_zero {L : Type*} [CommRing L]
    {A B C₀ : L} {p₀ p : L[X] × L[X] × L[X]}
    (horb : MarkoffVietaOrbit (C A) (C B) (C C₀) p₀ p) :
    MarkoffVietaOrbit A B C₀
      (p₀.1.eval 0, p₀.2.1.eval 0, p₀.2.2.eval 0)
      (p.1.eval 0, p.2.1.eval 0, p.2.2.eval 0) := by
  simpa [Polynomial.eval_C] using horb.map_ringHom (Polynomial.evalRingHom (0 : L))

theorem MarkoffCubicPt.eval_zero {L : Type*} [CommRing L]
    {A B C₀ D : L} {x y z : L[X]}
    (hcubic : MarkoffCubicPt (C A) (C B) (C C₀) (C D) x y z) :
    MarkoffCubicPt A B C₀ D (x.eval 0) (y.eval 0) (z.eval 0) := by
  have h0 := congrArg (Polynomial.eval (0 : L)) hcubic
  unfold MarkoffCubicPt at h0 ⊢
  simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] using h0

/-- If any point in the Vieta orbit of `(x₀, y₀, z₀) ∈ L[X]³` has all three coordinates of degree `0`,
then `(x₀, y₀, z₀)` itself has all three coordinates of degree `0`. -/
theorem MarkoffVietaOrbit.natDegree_zero_of_orbit {L : Type*} [CommRing L]
    {A B C₀ : L} {p₀ p : L[X] × L[X] × L[X]}
    (horb : MarkoffVietaOrbit (C A) (C B) (C C₀) p₀ p)
    (hp : p.1.natDegree = 0 ∧ p.2.1.natDegree = 0 ∧ p.2.2.natDegree = 0) :
    p₀.1.natDegree = 0 ∧ p₀.2.1.natDegree = 0 ∧ p₀.2.2.natDegree = 0 := by
  have hstep_deg : ∀ {a : L} {u v w : L[X]},
      (C a - u - v * w).natDegree = 0 → v.natDegree = 0 → w.natDegree = 0 →
      u.natDegree = 0 := by
    intro a u v w huvw hv hw
    have hu_eq : u = (C a - v * w) - (C a - u - v * w) := by ring
    rw [hu_eq]
    have hvw : (v * w).natDegree = 0 := by
      refine Nat.eq_zero_of_le_zero ((Polynomial.natDegree_mul_le).trans ?_)
      omega
    have h1 : (C a - v * w).natDegree = 0 := by
      refine Nat.eq_zero_of_le_zero ((Polynomial.natDegree_sub_le _ _).trans ?_)
      simp [Polynomial.natDegree_C, hvw]
    refine Nat.eq_zero_of_le_zero ((Polynomial.natDegree_sub_le _ _).trans ?_)
    omega
  induction horb with
  | refl => exact hp
  | @stepX q _ ih =>
    rcases hp with ⟨h1, h2, h3⟩
    exact ih ⟨hstep_deg h1 h2 h3, h2, h3⟩
  | @stepY q _ ih =>
    rcases hp with ⟨h1, h2, h3⟩
    exact ih ⟨h1, hstep_deg h2 h1 h3, h3⟩
  | @stepZ q _ ih =>
    rcases hp with ⟨h1, h2, h3⟩
    exact ih ⟨h1, h2, hstep_deg h3 h1 h2⟩

/-- Core Vieta degree-drop step: when all three coordinates have positive degree and `x` achieves
the maximum degree, `dx = dy + dz` and `(C A - x - y * z).natDegree < x.natDegree`. -/
theorem vieta_x_natDegree_lt {L : Type*} [CommRing L] [IsDomain L]
    {A B C₀ D : L} {x y z : L[X]}
    (hcubic : MarkoffCubicPt (C A) (C B) (C C₀) (C D) x y z)
    (hx1 : 1 ≤ x.natDegree) (hy1 : 1 ≤ y.natDegree) (hz1 : 1 ≤ z.natDegree)
    (hyx : y.natDegree ≤ x.natDegree) (hzx : z.natDegree ≤ x.natDegree) :
    (C A - x - y * z).natDegree < x.natDegree := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx1
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy1
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz1
  -- First rule out dy + dz < dx by comparing x^2 against all other terms
  have hsum_ge : x.natDegree ≤ y.natDegree + z.natDegree := by
    by_contra hlt
    push Not at hlt
    have hx2_eq : x ^ 2 =
        C A * x + C B * y + C C₀ * z + C D - y ^ 2 - z ^ 2 - x * y * z := by
      unfold MarkoffCubicPt at hcubic
      linear_combination hcubic
    have hdeg_x2 : (x ^ 2).natDegree = 2 * x.natDegree := by
      rw [sq, Polynomial.natDegree_mul hx0 hx0]; omega
    have hdeg_y2 : (y ^ 2).natDegree < 2 * x.natDegree := by
      rw [sq, Polynomial.natDegree_mul hy0 hy0]; omega
    have hdeg_z2 : (z ^ 2).natDegree < 2 * x.natDegree := by
      rw [sq, Polynomial.natDegree_mul hz0 hz0]; omega
    have hdeg_xyz : (x * y * z).natDegree < 2 * x.natDegree := by
      rw [Polynomial.natDegree_mul (mul_ne_zero hx0 hy0) hz0, Polynomial.natDegree_mul hx0 hy0]
      omega
    have hAx : (C A * x).natDegree < 2 * x.natDegree :=
      (Polynomial.natDegree_C_mul_le A x).trans_lt (by omega)
    have hBy : (C B * y).natDegree < 2 * x.natDegree :=
      (Polynomial.natDegree_C_mul_le B y).trans_lt (by omega)
    have hCz : (C C₀ * z).natDegree < 2 * x.natDegree :=
      (Polynomial.natDegree_C_mul_le C₀ z).trans_lt (by omega)
    have hCD : (C D : L[X]).natDegree < 2 * x.natDegree := by
      rw [Polynomial.natDegree_C]; omega
    have hrhs_lt :
        (C A * x + C B * y + C C₀ * z + C D - y ^ 2 - z ^ 2 - x * y * z).natDegree <
          2 * x.natDegree := by
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ hdeg_xyz)
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ hdeg_z2)
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ hdeg_y2)
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ hCD)
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ hCz)
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hAx hBy)
    rw [← hx2_eq, hdeg_x2] at hrhs_lt
    exact lt_irrefl _ hrhs_lt
  -- Next show dy + dz ≤ dx from x * y * z = C A * x + ... - z^2 (all terms ≤ 2 * dx)
  have hsum_le : y.natDegree + z.natDegree ≤ x.natDegree := by
    have hxyz_eq : x * y * z =
        C A * x + C B * y + C C₀ * z + C D - x ^ 2 - y ^ 2 - z ^ 2 := by
      unfold MarkoffCubicPt at hcubic
      linear_combination hcubic
    have hxyz_deg : (x * y * z).natDegree = x.natDegree + y.natDegree + z.natDegree := by
      rw [Polynomial.natDegree_mul (mul_ne_zero hx0 hy0) hz0, Polynomial.natDegree_mul hx0 hy0]
    have hrhs_le :
        (C A * x + C B * y + C C₀ * z + C D - x ^ 2 - y ^ 2 - z ^ 2).natDegree ≤
          2 * x.natDegree := by
      have hx2 : (x ^ 2).natDegree ≤ 2 * x.natDegree := by
        rw [sq, Polynomial.natDegree_mul hx0 hx0]; omega
      have hy2 : (y ^ 2).natDegree ≤ 2 * x.natDegree := by
        rw [sq, Polynomial.natDegree_mul hy0 hy0]; omega
      have hz2 : (z ^ 2).natDegree ≤ 2 * x.natDegree := by
        rw [sq, Polynomial.natDegree_mul hz0 hz0]; omega
      have hAx : (C A * x).natDegree ≤ 2 * x.natDegree :=
        (Polynomial.natDegree_C_mul_le A x).trans (by omega)
      have hBy : (C B * y).natDegree ≤ 2 * x.natDegree :=
        (Polynomial.natDegree_C_mul_le B y).trans (by omega)
      have hCz : (C C₀ * z).natDegree ≤ 2 * x.natDegree :=
        (Polynomial.natDegree_C_mul_le C₀ z).trans (by omega)
      have hCD : (C D : L[X]).natDegree ≤ 2 * x.natDegree := by
        rw [Polynomial.natDegree_C]; omega
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hz2)
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hy2)
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hx2)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hCD)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hCz)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le hAx hBy)
    rw [← hxyz_eq, hxyz_deg] at hrhs_le
    omega
  -- Hence dy < dx and dz < dx, so deg(x * x') < 2 * dx
  have hprod := hcubic.mul_vieta_x
  by_cases hxp : C A - x - y * z = 0
  · rw [hxp, Polynomial.natDegree_zero]; omega
  · have hprod_deg : (x * (C A - x - y * z)).natDegree < 2 * x.natDegree := by
      rw [hprod]
      have hy2 : (y ^ 2).natDegree < 2 * x.natDegree := by
        rw [sq, Polynomial.natDegree_mul hy0 hy0]; omega
      have hz2 : (z ^ 2).natDegree < 2 * x.natDegree := by
        rw [sq, Polynomial.natDegree_mul hz0 hz0]; omega
      have hBy : (C B * y).natDegree < 2 * x.natDegree :=
        (Polynomial.natDegree_C_mul_le B y).trans_lt (by omega)
      have hCz : (C C₀ * z).natDegree < 2 * x.natDegree :=
        (Polynomial.natDegree_C_mul_le C₀ z).trans_lt (by omega)
      have hCD : (C D : L[X]).natDegree < 2 * x.natDegree := by
        rw [Polynomial.natDegree_C]; omega
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ hCD)
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ hCz)
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ hBy)
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hy2 hz2)
    rw [Polynomial.natDegree_mul hx0 hxp] at hprod_deg
    omega

/-- **Vieta Degree-Descent Theorem on Markoff-Type Affine Cubic Surfaces**:
Over any integral domain `L`, every polynomial curve `(x(t), y(t), z(t)) ∈ L[X]³` on
`x² + y² + z² + x y z = A x + B y + C₀ z + D` can be reduced by finitely many Vieta involutions to
an orbit representative `(x₁, y₁, z₁)` in which at least one coordinate is constant (`natDegree = 0`).
-/
theorem markoff_cubic_exists_vieta_orbit_const {L : Type*} [CommRing L] [IsDomain L]
    {A B C₀ D : L} {x y z : L[X]}
    (hcubic : MarkoffCubicPt (C A) (C B) (C C₀) (C D) x y z) :
    ∃ p : L[X] × L[X] × L[X],
      MarkoffVietaOrbit (C A) (C B) (C C₀) (x, y, z) p ∧
        (p.1.natDegree = 0 ∨ p.2.1.natDegree = 0 ∨ p.2.2.natDegree = 0) := by
  suffices hmain : ∀ n : ℕ, ∀ x y z : L[X],
      x.natDegree + y.natDegree + z.natDegree ≤ n →
      MarkoffCubicPt (C A) (C B) (C C₀) (C D) x y z →
      ∃ p : L[X] × L[X] × L[X],
        MarkoffVietaOrbit (C A) (C B) (C C₀) (x, y, z) p ∧
          (p.1.natDegree = 0 ∨ p.2.1.natDegree = 0 ∨ p.2.2.natDegree = 0) from
    hmain (x.natDegree + y.natDegree + z.natDegree) x y z le_rfl hcubic
  intro n
  induction n with
  | zero =>
    intro x y z hle _
    exact ⟨(x, y, z), .refl, Or.inl (by dsimp; omega)⟩
  | succ n ih =>
    intro x y z hle hpt
    by_cases hzero : x.natDegree = 0 ∨ y.natDegree = 0 ∨ z.natDegree = 0
    · exact ⟨(x, y, z), .refl, hzero⟩
    push Not at hzero
    rcases hzero with ⟨hx0, hy0, hz0⟩
    have hx1 : 1 ≤ x.natDegree := Nat.one_le_iff_ne_zero.mpr hx0
    have hy1 : 1 ≤ y.natDegree := Nat.one_le_iff_ne_zero.mpr hy0
    have hz1 : 1 ≤ z.natDegree := Nat.one_le_iff_ne_zero.mpr hz0
    by_cases hmax_x : y.natDegree ≤ x.natDegree ∧ z.natDegree ≤ x.natDegree
    · have hlt := vieta_x_natDegree_lt hpt hx1 hy1 hz1 hmax_x.1 hmax_x.2
      obtain ⟨p, horb, hp⟩ :=
        ih (C A - x - y * z) y z (by omega) hpt.vieta_x
      exact ⟨p, (MarkoffVietaOrbit.stepX .refl).trans horb, hp⟩
    · by_cases hmax_y : x.natDegree ≤ y.natDegree ∧ z.natDegree ≤ y.natDegree
      · have hlt := vieta_x_natDegree_lt hpt.perm_xy hy1 hx1 hz1 hmax_y.1 hmax_y.2
        obtain ⟨p, horb, hp⟩ :=
          ih x (C B - y - x * z) z (by omega) hpt.vieta_y
        exact ⟨p, (MarkoffVietaOrbit.stepY .refl).trans horb, hp⟩
      · have hmax_z : y.natDegree ≤ z.natDegree ∧ x.natDegree ≤ z.natDegree := by omega
        have hlt := vieta_x_natDegree_lt hpt.perm_xz hz1 hy1 hx1 hmax_z.1 hmax_z.2
        have hlt' : (C C₀ - z - x * y).natDegree < z.natDegree := by
          simpa [mul_comm y x] using hlt
        obtain ⟨p, horb, hp⟩ :=
          ih x y (C C₀ - z - x * y) (by omega) hpt.vieta_z
        exact ⟨p, (MarkoffVietaOrbit.stepZ .refl).trans horb, hp⟩

/-- Product coefficient at `2 * m` when both factors have `natDegree ≤ m`. -/
theorem coeff_mul_two_mul_of_natDegree_le {R : Type*} [Semiring R]
    {f g : R[X]} {m : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ m) :
    (f * g).coeff (2 * m) = f.coeff m * g.coeff m := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (m, m) ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : m < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi), zero_mul]
    · have hj : m < j := by
        have hne' : i ≠ m ∨ j ≠ m := by
          by_contra hboth
          push Not at hboth
          exact hne (Prod.ext hboth.1 hboth.2)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt hj), mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr (by omega))

theorem range_pair_eq {α : Type*} (a b : α) : Set.range ![a, b] = {a, b} := by
  ext t
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

theorem range_triple_eq {α : Type*} (a b c : α) :
    Set.range ![a, b, c] = insert a ({b, c} : Set α) := by
  ext t
  simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Every Vieta flip preserves the `F`-transcendence matroid rank `eRk` in any domain `L` over a
field `F`. -/
theorem vietaOrbit_eRk_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    {A B C₀ : F} {p₀ p : L × L × L}
    (horb : MarkoffVietaOrbit (algebraMap F L A) (algebraMap F L B) (algebraMap F L C₀) p₀ p) :
    (AlgebraicIndependent.matroid F L).eRk ({p.1, p.2.1, p.2.2} : Set L) =
      (AlgebraicIndependent.matroid F L).eRk ({p₀.1, p₀.2.1, p₀.2.2} : Set L) := by
  let M := AlgebraicIndependent.matroid F L
  have hflip : ∀ (a : F) (u v w : L),
      M.eRk ({algebraMap F L a - u - v * w, v, w} : Set L) ≤ M.eRk ({u, v, w} : Set L) := by
    intro a u v w
    let S : Set L := {u, v, w}
    have hu : u ∈ Algebra.adjoin F S := Algebra.subset_adjoin (by simp [S])
    have hv : v ∈ Algebra.adjoin F S := Algebra.subset_adjoin (by simp [S])
    have hw : w ∈ Algebra.adjoin F S := Algebra.subset_adjoin (by simp [S])
    have hflip_mem : algebraMap F L a - u - v * w ∈ Algebra.adjoin F S :=
      Subalgebra.sub_mem _ (Subalgebra.sub_mem _ (Subalgebra.algebraMap_mem _ a) hu)
        (Subalgebra.mul_mem _ hv hw)
    have hcl_sub : ({algebraMap F L a - u - v * w, v, w} : Set L) ⊆ M.closure S := by
      rw [AlgebraicIndependent.matroid_closure_eq]
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rw [SetLike.mem_coe, mem_algebraicClosure]
      rcases ht with h | h | h
      · rw [h]; exact isAlgebraic_algebraMap (A := L) (⟨_, hflip_mem⟩ : Algebra.adjoin F S)
      · rw [h]; exact isAlgebraic_algebraMap (A := L) (⟨v, hv⟩ : Algebra.adjoin F S)
      · rw [h]; exact isAlgebraic_algebraMap (A := L) (⟨w, hw⟩ : Algebra.adjoin F S)
    calc
      M.eRk ({algebraMap F L a - u - v * w, v, w} : Set L) ≤ M.eRk (M.closure S) :=
        M.eRk_mono hcl_sub
      _ = M.eRk S := M.eRk_closure_eq S
  have hX : ∀ (a : F) (q : L × L × L),
      M.eRk ({(vietaX (algebraMap F L a) q).1, (vietaX (algebraMap F L a) q).2.1,
        (vietaX (algebraMap F L a) q).2.2} : Set L) =
      M.eRk ({q.1, q.2.1, q.2.2} : Set L) := by
    intro a ⟨u, v, w⟩
    refine le_antisymm (hflip a u v w) ?_
    have h2 := hflip a (algebraMap F L a - u - v * w) v w
    have heq : algebraMap F L a - (algebraMap F L a - u - v * w) - v * w = u := by ring
    rwa [heq] at h2
  have hperm12 : ∀ u v w : L, ({u, v, w} : Set L) = {v, u, w} := by
    intro u v w; ext t; simp [or_left_comm]
  have hperm13 : ∀ u v w : L, ({u, v, w} : Set L) = {w, v, u} := by
    intro u v w; ext t; simp; tauto
  induction horb with
  | refl => rfl
  | @stepX q _ ih => exact (hX A q).trans ih
  | @stepY q _ ih =>
    rcases q with ⟨u, v, w⟩
    dsimp [vietaY]
    rw [hperm12 u (algebraMap F L B - v - u * w) w, show u * w = w * u by ring]
    have h1 : M.eRk ({algebraMap F L B - v - w * u, u, w} : Set L) =
        M.eRk ({v, u, w} : Set L) := by
      have := hX B (v, w, u)
      dsimp [vietaX] at this
      have hs1 : ({algebraMap F L B - v - w * u, w, u} : Set L) =
          {algebraMap F L B - v - w * u, u, w} := by ext t; simp; tauto
      have hs2 : ({v, w, u} : Set L) = {v, u, w} := by ext t; simp; tauto
      rwa [hs1, hs2] at this
    rw [h1, ← hperm12 u v w]
    exact ih
  | @stepZ q _ ih =>
    rcases q with ⟨u, v, w⟩
    dsimp [vietaZ]
    rw [hperm13 u v (algebraMap F L C₀ - w - u * v)]
    have h1 : M.eRk ({algebraMap F L C₀ - w - u * v, v, u} : Set L) =
        M.eRk ({w, v, u} : Set L) := by
      have := hX C₀ (w, u, v)
      dsimp [vietaX] at this
      have hs1 : ({algebraMap F L C₀ - w - u * v, u, v} : Set L) =
          {algebraMap F L C₀ - w - u * v, v, u} := by ext t; simp; tauto
      have hs2 : ({w, u, v} : Set L) = {w, v, u} := by ext t; simp; tauto
      rwa [hs1, hs2] at this
    rw [h1, ← hperm13 u v w]
    exact ih

/-- Every coordinate of a generic point (`eRk ≥ 2`) on the Markoff-type cubic
`x² + y² + z² + x y z = A x + B y + C₀ z + D` over `F` is transcendental over `F`. -/
theorem transcendental_of_markoffCubicPt_of_two_le_eRk
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    {A B C₀ D : F} {x y z : L}
    (hcubic : MarkoffCubicPt (algebraMap F L A) (algebraMap F L B)
      (algebraMap F L C₀) (algebraMap F L D) x y z)
    (hrk : 2 ≤ (AlgebraicIndependent.matroid F L).eRk ({x, y, z} : Set L)) :
    Transcendental F x := by
  intro hx_alg
  let M := AlgebraicIndependent.matroid F L
  -- Step 1: z is integral (hence algebraic) over F[x, y], so {x, y, z} ⊆ M.closure {x, y}
  have hz_cl : ({x, y, z} : Set L) ⊆ M.closure ({x, y} : Set L) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    let S := Algebra.adjoin F ({x, y} : Set L)
    have hxS : x ∈ S := Algebra.subset_adjoin (by simp)
    have hyS : y ∈ S := Algebra.subset_adjoin (by simp)
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rw [SetLike.mem_coe, mem_algebraicClosure]
    rcases ht with h | h | h
    · rw [h]; exact isAlgebraic_algebraMap (A := L) (⟨x, hxS⟩ : S)
    · rw [h]; exact isAlgebraic_algebraMap (A := L) (⟨y, hyS⟩ : S)
    · rw [h]
      let p₁ : S := ⟨x * y - algebraMap F L C₀,
        S.sub_mem (S.mul_mem hxS hyS) (S.algebraMap_mem C₀)⟩
      let p₀ : S := ⟨x ^ 2 + y ^ 2 - algebraMap F L A * x - algebraMap F L B * y -
          algebraMap F L D,
        S.sub_mem
          (S.sub_mem
            (S.sub_mem (S.add_mem (S.pow_mem hxS 2) (S.pow_mem hyS 2))
              (S.mul_mem (S.algebraMap_mem A) hxS))
            (S.mul_mem (S.algebraMap_mem B) hyS))
          (S.algebraMap_mem D)⟩
      let P : S[X] := X ^ 2 + C p₁ * X + C p₀
      have hP_ne : P ≠ 0 := by
        intro h0
        have hc2 : P.coeff 2 = 0 := by rw [h0, Polynomial.coeff_zero]
        have hc2' : P.coeff 2 = (1 : S) := by
          simp [P, Polynomial.coeff_X_pow]
        rw [hc2'] at hc2
        exact one_ne_zero (congrArg Subtype.val hc2)
      refine ⟨P, hP_ne, ?_⟩
      simp only [P, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      change z ^ 2 + (x * y - algebraMap F L C₀) * z +
        (x ^ 2 + y ^ 2 - algebraMap F L A * x - algebraMap F L B * y - algebraMap F L D) = 0
      unfold MarkoffCubicPt at hcubic
      linear_combination hcubic
  -- Step 2: x is algebraic over F ⊆ F[y], so {x, y} ⊆ M.closure {y}
  have hxy_cl : ({x, y} : Set L) ⊆ M.closure ({y} : Set L) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    let Sy := Algebra.adjoin F ({y} : Set L)
    have hySy : y ∈ Sy := Algebra.subset_adjoin (by simp)
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rw [SetLike.mem_coe, mem_algebraicClosure]
    rcases ht with h | h
    · rw [h]; exact hx_alg.extendScalars (algebraMap F Sy).injective
    · rw [h]; exact isAlgebraic_algebraMap (A := L) (⟨y, hySy⟩ : Sy)
  have hle1 : M.eRk ({x, y, z} : Set L) ≤ 1 := by
    calc
      M.eRk ({x, y, z} : Set L) ≤ M.eRk (M.closure ({x, y} : Set L)) := M.eRk_mono hz_cl
      _ = M.eRk ({x, y} : Set L) := M.eRk_closure_eq _
      _ ≤ M.eRk (M.closure ({y} : Set L)) := M.eRk_mono hxy_cl
      _ = M.eRk ({y} : Set L) := M.eRk_closure_eq _
      _ ≤ ({y} : Set L).encard := M.eRk_le_encard _
      _ = 1 := Set.encard_singleton y
  exact absurd (hrk.trans hle1) (by decide)

/-- **`𝔾_m` Conic Factorization Theorem (Constancy Once One Coordinate Is Constant & Transcendental)**:
If `x(t) = C c` is constant with `Transcendental F c`, then any polynomial solution `(C c, y(t), z(t))`
in `L[X]³` to `MarkoffCubicPt` over `F` satisfies `y.natDegree = 0 ∧ z.natDegree = 0`. -/
theorem markoff_cubic_const_of_first_const_transcendental
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    {A B C₀ D : F} {c : L} {y z : L[X]}
    (hc : Transcendental F c)
    (hcubic : MarkoffCubicPt
      (C (algebraMap F L A)) (C (algebraMap F L B))
      (C (algebraMap F L C₀)) (C (algebraMap F L D))
      (C c) y z) :
    y.natDegree = 0 ∧ z.natDegree = 0 := by
  by_contra hnot
  have hm1 : 1 ≤ max y.natDegree z.natDegree := by omega
  let m := max y.natDegree z.natDegree
  have hmy : y.natDegree ≤ m := le_max_left _ _
  have hmz : z.natDegree ≤ m := le_max_right _ _
  let η := y.coeff m
  let ζ := z.coeff m
  have hηζ_ne : η ≠ 0 ∨ ζ ≠ 0 := by
    by_cases hyz : z.natDegree ≤ y.natDegree
    · have hm_eq : m = y.natDegree := max_eq_left hyz
      have hy1 : 1 ≤ y.natDegree := by omega
      have hy0 : y ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hy1; omega
      left
      dsimp [η]
      rw [hm_eq]
      exact Polynomial.leadingCoeff_ne_zero.mpr hy0
    · push Not at hyz
      have hm_eq : m = z.natDegree := max_eq_right (le_of_lt hyz)
      have hz1 : 1 ≤ z.natDegree := by omega
      have hz0 : z ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hz1; omega
      right
      dsimp [ζ]
      rw [hm_eq]
      exact Polynomial.leadingCoeff_ne_zero.mpr hz0
  -- Extract the degree-(2*m) leading relation η^2 + ζ^2 + c * η * ζ = 0
  have hlead : η ^ 2 + ζ ^ 2 + c * η * ζ = 0 := by
    have hcoeff := congrArg (fun p : L[X] => p.coeff (2 * m)) hcubic
    have hlhs : ((C c) ^ 2 + y ^ 2 + z ^ 2 + C c * y * z).coeff (2 * m) =
        η ^ 2 + ζ ^ 2 + c * η * ζ := by
      have hc2_zero : ((C c : L[X]) ^ 2).coeff (2 * m) = 0 := by
        rw [sq, ← C_mul, Polynomial.coeff_C_of_ne_zero (by omega)]
      have hy2 : (y ^ 2).coeff (2 * m) = η ^ 2 := by
        rw [sq, coeff_mul_two_mul_of_natDegree_le hmy hmy, sq]
      have hz2 : (z ^ 2).coeff (2 * m) = ζ ^ 2 := by
        rw [sq, coeff_mul_two_mul_of_natDegree_le hmz hmz, sq]
      have hcyz : (C c * y * z).coeff (2 * m) = c * η * ζ := by
        rw [mul_assoc, Polynomial.coeff_C_mul, coeff_mul_two_mul_of_natDegree_le hmy hmz]
        ring
      simp only [Polynomial.coeff_add, hc2_zero, hy2, hz2, hcyz, zero_add]
    have hrhs : (C (algebraMap F L A) * C c + C (algebraMap F L B) * y +
        C (algebraMap F L C₀) * z + C (algebraMap F L D)).coeff (2 * m) = 0 := by
      have hdeg_rhs : (C (algebraMap F L A) * C c + C (algebraMap F L B) * y +
          C (algebraMap F L C₀) * z + C (algebraMap F L D)).natDegree < 2 * m := by
        have h1 : (C (algebraMap F L A) * C c).natDegree < 2 * m := by
          rw [← C_mul, Polynomial.natDegree_C]; omega
        have h2 : (C (algebraMap F L B) * y).natDegree < 2 * m :=
          (Polynomial.natDegree_C_mul_le _ _).trans_lt (by omega)
        have h3 : (C (algebraMap F L C₀) * z).natDegree < 2 * m :=
          (Polynomial.natDegree_C_mul_le _ _).trans_lt (by omega)
        have h4 : (C (algebraMap F L D) : L[X]).natDegree < 2 * m := by
          rw [Polynomial.natDegree_C]; omega
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ h4)
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ h3)
        exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt h1 h2)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_rhs
    rw [hlhs, hrhs] at hcoeff
    exact hcoeff
  have hζ_ne : ζ ≠ 0 := by
    intro hζ0
    rw [hζ0] at hlead
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero] at hlead
    have hη0 : η = 0 := sq_eq_zero_iff.mp hlead
    rcases hηζ_ne with h | h
    · exact h hη0
    · exact h hζ0
  -- Hence r := η / ζ ∈ L satisfies r^2 + c * r + 1 = 0 inside L itself!
  let r : L := η / ζ
  have hr : r ^ 2 + c * r + 1 = 0 := by
    have hmul : ζ ^ 2 * (r ^ 2 + c * r + 1) = η ^ 2 + ζ ^ 2 + c * η * ζ := by
      dsimp [r]
      field_simp [hζ_ne]
      ring
    rw [hlead] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hζ_ne)
  let rp : L := -c - r
  let d : L := r - rp
  have hd_sq : d ^ 2 = c ^ 2 - 4 := by
    dsimp [d, rp]
    linear_combination 4 * hr
  -- Transcendence of c over F implies d ≠ 0 and κ₁ ≠ 0
  have hc2_ne : c ^ 2 - 4 ≠ 0 := by
    intro h0
    let P₂ : F[X] := X ^ 2 - C 4
    have hP₂_ne : P₂ ≠ 0 := by
      intro hp0
      have hc2 := congrArg (fun p : F[X] => p.coeff 2) hp0
      simp [P₂, Polynomial.coeff_X_pow] at hc2
    apply hc
    refine ⟨P₂, hP₂_ne, ?_⟩
    simp only [P₂, map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
    exact h0
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply hc2_ne
    rw [← hd_sq, hd0, zero_pow (by decide)]
  let aA := algebraMap F L A
  let aB := algebraMap F L B
  let aC := algebraMap F L C₀
  let aD := algebraMap F L D
  let κ₁ : L :=
    -c ^ 4 + aA * c ^ 3 + (aD + 4) * c ^ 2 + (aB * aC - 4 * aA) * c +
      (-4 * aD - aB ^ 2 - aC ^ 2)
  have hκ₁_ne : κ₁ ≠ 0 := by
    intro hκ0
    let c₂ : F := D + 4
    let c₁ : F := B * C₀ - 4 * A
    let c₀ : F := -4 * D - B ^ 2 - C₀ ^ 2
    let P₄ : F[X] := -X ^ 4 + C A * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀
    have hP₄_ne : P₄ ≠ 0 := by
      intro hp0
      have hc4 := congrArg (fun p : F[X] => p.coeff 4) hp0
      simp only [P₄, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero]
        at hc4
      norm_num at hc4
    apply hc
    refine ⟨P₄, hP₄_ne, ?_⟩
    simp only [P₄, c₂, c₁, c₀, map_add, map_neg, map_pow, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C, map_sub, map_ofNat]
    dsimp [κ₁, aA, aB, aC, aD] at hκ0
    linear_combination hκ0
  -- Denominator-free factorization U₁ * V₁ = C κ₁ in L[X]
  let U₁ : L[X] := C d * y - C (r * d) * z - C (aB * r + aC)
  let V₁ : L[X] := C d * y - C (rp * d) * z + C (aB * rp + aC)
  have hUV : U₁ * V₁ = C κ₁ := by
    have hcub0 : (C c) ^ 2 + y ^ 2 + z ^ 2 + C c * y * z -
        (C aA * C c + C aB * y + C aC * z + C aD) = 0 := by
      unfold MarkoffCubicPt at hcubic
      dsimp [aA, aB, aC, aD]
      linear_combination hcubic
    have hE0 : (C (r ^ 2 + c * r + 1) : L[X]) = 0 := by rw [hr, map_zero]
    apply sub_eq_zero.mp
    dsimp only [U₁, V₁, κ₁, d, rp]
    have hring :
        (C (r - (-c - r)) * y - C (r * (r - (-c - r))) * z - C (aB * r + aC)) *
          (C (r - (-c - r)) * y - C ((-c - r) * (r - (-c - r))) * z +
            C (aB * (-c - r) + aC)) -
          C (-c ^ 4 + aA * c ^ 3 + (aD + 4) * c ^ 2 + (aB * aC - 4 * aA) * c +
            (-4 * aD - aB ^ 2 - aC ^ 2)) =
        C ((2 * r + c) ^ 2) *
          (C (c ^ 2) + y ^ 2 + z ^ 2 + C c * y * z -
            (C (aA * c) + C aB * y + C aC * z + C aD)) +
        C (r ^ 2 + c * r + 1) *
          (-C ((2 * r + c) ^ 2) * z ^ 2 + C (aB ^ 2 - 4 * (c ^ 2 - aA * c - aD))) := by
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
      ring
    rw [hring]
    have hcub0' : C (c ^ 2) + y ^ 2 + z ^ 2 + C c * y * z -
        (C (aA * c) + C aB * y + C aC * z + C aD) = 0 := by
      simpa [C_pow, C_mul] using hcub0
    rw [hcub0', hE0, mul_zero, zero_mul, add_zero]
  have hU_ne : U₁ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hUV; exact hκ₁_ne (C_eq_zero.mp hUV.symm)
  have hV_ne : V₁ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hUV; exact hκ₁_ne (C_eq_zero.mp hUV.symm)
  have hUV_deg : U₁.natDegree + V₁.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hU_ne hV_ne, hUV, Polynomial.natDegree_C]
  have hU_deg : U₁.natDegree = 0 := by omega
  have hV_deg : V₁.natDegree = 0 := by omega
  -- Recover z and y from U₁ and V₁
  have hz_lin : C (d ^ 2) * z = V₁ - U₁ - C (aB * (r + rp) + 2 * aC) := by
    dsimp only [U₁, V₁, d]
    simp only [C_add, C_sub, C_mul, C_pow, C_ofNat]
    ring
  have hy_lin : C (d ^ 2) * y =
      C r * V₁ - C rp * U₁ - C (r * (aB * rp + aC) + rp * (aB * r + aC)) := by
    dsimp only [U₁, V₁, d]
    simp only [C_add, C_sub, C_mul, C_pow]
    ring
  have hd2_ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
  have hz_deg0 : z.natDegree = 0 := by
    have h1 : (C (d ^ 2) * z).natDegree = 0 := by
      rw [hz_lin]
      have hsub1 : (V₁ - U₁).natDegree ≤ 0 :=
        (Polynomial.natDegree_sub_le _ _).trans (by omega)
      have hC_deg : (C (aB * (r + rp) + 2 * aC) : L[X]).natDegree = 0 :=
        Polynomial.natDegree_C _
      have hsub2 := Polynomial.natDegree_sub_le (V₁ - U₁) (C (aB * (r + rp) + 2 * aC))
      omega
    rwa [Polynomial.natDegree_C_mul hd2_ne] at h1
  have hy_deg0 : y.natDegree = 0 := by
    have h1 : (C (d ^ 2) * y).natDegree = 0 := by
      rw [hy_lin]
      have hrV : (C r * V₁).natDegree ≤ 0 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
      have hrpU : (C rp * U₁).natDegree ≤ 0 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
      have hsub1 : (C r * V₁ - C rp * U₁).natDegree ≤ 0 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hrV hrpU)
      have hC_deg : (C (r * (aB * rp + aC) + rp * (aB * r + aC)) : L[X]).natDegree = 0 :=
        Polynomial.natDegree_C _
      have hsub2 := Polynomial.natDegree_sub_le (C r * V₁ - C rp * U₁)
        (C (r * (aB * rp + aC) + rp * (aB * r + aC)))
      omega
    rwa [Polynomial.natDegree_C_mul hd2_ne] at h1
  exact hnot ⟨hy_deg0, hz_deg0⟩

/-- **Markoff-Cubic `𝔸¹`-Rigidity Theorem at Generic Points (Core Claim of Lemma 8.5 of Ren)**:
Over any base field `F` and any extension field `L / F`, every polynomial curve
`(x(t), y(t), z(t)) ∈ L[X]³` on `x² + y² + z² + x y z = A x + B y + C₀ z + D` (`A, B, C₀, D ∈ F`)
whose basepoint `(x(0), y(0), z(0))` has `F`-transcendence rank at least `2` is constant
(`x.natDegree = 0 ∧ y.natDegree = 0 ∧ z.natDegree = 0`). -/
theorem markoff_cubic_polynomial_curve_constant
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    {A B C₀ D : F} {x y z : L[X]}
    (hcubic : MarkoffCubicPt
      (C (algebraMap F L A)) (C (algebraMap F L B))
      (C (algebraMap F L C₀)) (C (algebraMap F L D))
      x y z)
    (hrk : 2 ≤ (AlgebraicIndependent.matroid F L).eRk
      ({x.eval 0, y.eval 0, z.eval 0} : Set L)) :
    x.natDegree = 0 ∧ y.natDegree = 0 ∧ z.natDegree = 0 := by
  obtain ⟨p, horb, hp_const⟩ := markoff_cubic_exists_vieta_orbit_const hcubic
  have hp_cubic : MarkoffCubicPt
      (C (algebraMap F L A)) (C (algebraMap F L B))
      (C (algebraMap F L C₀)) (C (algebraMap F L D))
      p.1 p.2.1 p.2.2 :=
    MarkoffVietaOrbit.preserve_cubic (p₀ := (x, y, z)) (D := C (algebraMap F L D)) hcubic horb
  -- Map the Vieta orbit to t = 0 via Polynomial.evalRingHom 0
  have horb_eval : MarkoffVietaOrbit
      (algebraMap F L A) (algebraMap F L B) (algebraMap F L C₀)
      (x.eval 0, y.eval 0, z.eval 0)
      (p.1.eval 0, p.2.1.eval 0, p.2.2.eval 0) :=
    horb.eval_zero
  have hrk_p : 2 ≤ (AlgebraicIndependent.matroid F L).eRk
      ({p.1.eval 0, p.2.1.eval 0, p.2.2.eval 0} : Set L) :=
    hrk.trans_eq (vietaOrbit_eRk_eq horb_eval).symm
  have hp_eval_cubic : MarkoffCubicPt
      (algebraMap F L A) (algebraMap F L B)
      (algebraMap F L C₀) (algebraMap F L D)
      (p.1.eval 0) (p.2.1.eval 0) (p.2.2.eval 0) :=
    hp_cubic.eval_zero
  have hp_all : p.1.natDegree = 0 ∧ p.2.1.natDegree = 0 ∧ p.2.2.natDegree = 0 := by
    rcases hp_const with hx0 | hy0 | hz0
    · have hxeq : p.1 = C (p.1.eval 0) :=
        (Polynomial.eq_C_of_natDegree_eq_zero hx0).trans
          (congrArg C (Polynomial.coeff_zero_eq_eval_zero p.1))
      have htr : Transcendental F (p.1.eval 0) :=
        transcendental_of_markoffCubicPt_of_two_le_eRk hp_eval_cubic hrk_p
      rw [hxeq] at hp_cubic
      exact ⟨hx0, markoff_cubic_const_of_first_const_transcendental htr hp_cubic⟩
    · have hyeq : p.2.1 = C (p.2.1.eval 0) :=
        (Polynomial.eq_C_of_natDegree_eq_zero hy0).trans
          (congrArg C (Polynomial.coeff_zero_eq_eval_zero p.2.1))
      have hset : ({p.2.1.eval 0, p.1.eval 0, p.2.2.eval 0} : Set L) =
          {p.1.eval 0, p.2.1.eval 0, p.2.2.eval 0} := by ext t; simp [or_left_comm]
      have hrk_y : 2 ≤ (AlgebraicIndependent.matroid F L).eRk
          ({p.2.1.eval 0, p.1.eval 0, p.2.2.eval 0} : Set L) :=
        hrk_p.trans_eq (congrArg (AlgebraicIndependent.matroid F L).eRk hset.symm)
      have htr : Transcendental F (p.2.1.eval 0) :=
        transcendental_of_markoffCubicPt_of_two_le_eRk hp_eval_cubic.perm_xy hrk_y
      have hp_perm := hp_cubic.perm_xy
      rw [hyeq] at hp_perm
      obtain ⟨hx0, hz0⟩ := markoff_cubic_const_of_first_const_transcendental htr hp_perm
      exact ⟨hx0, hy0, hz0⟩
    · have hzeq : p.2.2 = C (p.2.2.eval 0) :=
        (Polynomial.eq_C_of_natDegree_eq_zero hz0).trans
          (congrArg C (Polynomial.coeff_zero_eq_eval_zero p.2.2))
      have hset : ({p.2.2.eval 0, p.2.1.eval 0, p.1.eval 0} : Set L) =
          {p.1.eval 0, p.2.1.eval 0, p.2.2.eval 0} := by ext t; simp; tauto
      have hrk_z : 2 ≤ (AlgebraicIndependent.matroid F L).eRk
          ({p.2.2.eval 0, p.2.1.eval 0, p.1.eval 0} : Set L) :=
        hrk_p.trans_eq (congrArg (AlgebraicIndependent.matroid F L).eRk hset.symm)
      have htr : Transcendental F (p.2.2.eval 0) :=
        transcendental_of_markoffCubicPt_of_two_le_eRk hp_eval_cubic.perm_xz hrk_z
      have hp_perm := hp_cubic.perm_xz
      rw [hzeq] at hp_perm
      obtain ⟨hy0, hx0⟩ := markoff_cubic_const_of_first_const_transcendental htr hp_perm
      exact ⟨hx0, hy0, hz0⟩
  exact horb.natDegree_zero_of_orbit hp_all

/-- Integral-closedness square-division lemma in any `EuclideanDomain`: if `U² = V² W` with `V ≠ 0`,
then `U = V z` with `z² = W`. -/
theorem exists_eq_mul_and_sq_eq_of_sq_eq_mul_sq {E : Type*} [EuclideanDomain E]
    {U V W : E} (hV : V ≠ 0) (h : U ^ 2 = V ^ 2 * W) :
    ∃ z : E, U = V * z ∧ z ^ 2 = W := by
  classical
  let g := EuclideanDomain.gcd U V
  have hgU : g ∣ U := EuclideanDomain.gcd_dvd_left U V
  have hgV : g ∣ V := EuclideanDomain.gcd_dvd_right U V
  obtain ⟨u₁, hu₁⟩ := hgU
  obtain ⟨v₁, hv₁⟩ := hgV
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, zero_mul] at hv₁
    exact hV hv₁
  have hbez := EuclideanDomain.gcd_eq_gcd_ab U V
  have hcop : IsCoprime u₁ v₁ := by
    refine ⟨EuclideanDomain.gcdA U V, EuclideanDomain.gcdB U V, ?_⟩
    apply mul_left_cancel₀ hg_ne
    calc
      g * (EuclideanDomain.gcdA U V * u₁ + EuclideanDomain.gcdB U V * v₁) =
          (g * u₁) * EuclideanDomain.gcdA U V + (g * v₁) * EuclideanDomain.gcdB U V := by ring
      _ = U * EuclideanDomain.gcdA U V + V * EuclideanDomain.gcdB U V := by rw [← hu₁, ← hv₁]
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  have hv₁_dvd : v₁ ∣ u₁ ^ 2 := by
    have hsq : g ^ 2 * u₁ ^ 2 = g ^ 2 * (v₁ ^ 2 * W) := by
      calc
        g ^ 2 * u₁ ^ 2 = (g * u₁) ^ 2 := by ring
        _ = U ^ 2 := by rw [← hu₁]
        _ = V ^ 2 * W := h
        _ = (g * v₁) ^ 2 * W := by rw [hv₁]
        _ = g ^ 2 * (v₁ ^ 2 * W) := by ring
    have hu₁_sq : u₁ ^ 2 = v₁ ^ 2 * W := mul_left_cancel₀ (pow_ne_zero 2 hg_ne) hsq
    exact ⟨v₁ * W, by linear_combination hu₁_sq⟩
  have hv₁_unit : IsUnit v₁ := (hcop.symm.pow_right).isUnit_of_dvd' dvd_rfl hv₁_dvd
  obtain ⟨v_inv, hv_inv⟩ := hv₁_unit.exists_right_inv
  refine ⟨v_inv * u₁, ?_, ?_⟩
  · calc
      U = g * (1 * u₁) := by rw [one_mul, ← hu₁]
      _ = g * ((v₁ * v_inv) * u₁) := by rw [hv_inv]
      _ = (g * v₁) * (v_inv * u₁) := by ring
      _ = V * (v_inv * u₁) := by rw [← hv₁]
  · apply mul_left_cancel₀ (pow_ne_zero 2 hV)
    calc
      V ^ 2 * (v_inv * u₁) ^ 2 = (V * (v_inv * u₁)) ^ 2 := by ring
      _ = ((g * v₁) * (v_inv * u₁)) ^ 2 := by rw [hv₁]
      _ = (g * ((v₁ * v_inv) * u₁)) ^ 2 := by ring
      _ = (g * u₁) ^ 2 := by rw [hv_inv, one_mul]
      _ = U ^ 2 := by rw [← hu₁]
      _ = V ^ 2 * W := h

/-- **Bar-`03` Sweep Polynomial Rigidity Theorem (Lemma 8.5(1) of Ren)**:
Over any characteristic-zero field `F` and any extension field `L / F`, let
`P_a, P_b, P_d, P_ab : L[X]` be a polynomial family of the four punctured-torus face readings on
bar `03` satisfying `(σ² + P_a P_b P_ab - P_d)² = 4 σ² P_a P_b P_ab` (`σ = P_a + P_b + P_ab - 2`)
with `P_d = P_a` throughout the family, and suppose the pin readings `(P_a(0), P_b(0)) = (t₀, t₁)`
are algebraically independent over `F`. Then all four readings are constant. -/
theorem bar03_sweep_polynomial_family_constant
    {F L : Type*} [Field F] [CharZero F] [Field L] [Algebra F L]
    {P_a P_b P_d P_ab : L[X]}
    (hfricke :
      let σ := P_a + P_b + P_ab - 2
      (σ ^ 2 + P_a * P_b * P_ab - P_d) ^ 2 = 4 * σ ^ 2 * P_a * P_b * P_ab)
    (hPd : P_d = P_a)
    (hpin : AlgebraicIndependent F ![P_a.eval 0, P_b.eval 0]) :
    P_a.natDegree = 0 ∧ P_b.natDegree = 0 ∧ P_d.natDegree = 0 ∧ P_ab.natDegree = 0 := by
  let σ : L[X] := P_a + P_b + P_ab - 2
  have h2_ne : (2 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap F L) 2]
    exact (map_ne_zero (algebraMap F L)).mpr two_ne_zero
  -- Step 1: Rule out σ(0) = 0 using AlgebraicIndependent F ![P_a(0), P_b(0)]
  have hσ0_ne : σ.eval 0 ≠ 0 := by
    intro hσ0
    have hev : ((σ.eval 0) ^ 2 + P_a.eval 0 * P_b.eval 0 * P_ab.eval 0 - P_d.eval 0) ^ 2 =
        4 * (σ.eval 0) ^ 2 * (P_a.eval 0 * P_b.eval 0 * P_ab.eval 0) := by
      have h0 := congrArg (Polynomial.eval (0 : L)) hfricke
      simp only [σ, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_ofNat] at h0 ⊢
      linear_combination h0
    rw [hσ0, hPd] at hev
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero,
      zero_mul] at hev
    have h1 : P_a.eval 0 * P_b.eval 0 * P_ab.eval 0 - P_a.eval 0 = 0 := sq_eq_zero_iff.mp hev
    have h2 : P_ab.eval 0 = 2 - P_a.eval 0 - P_b.eval 0 := by
      have hs : P_a.eval 0 + P_b.eval 0 + P_ab.eval 0 - 2 = 0 := by
        simpa [σ, Polynomial.eval_sub, Polynomial.eval_add] using hσ0
      linear_combination hs
    rw [h2] at h1
    let Q_bad : MvPolynomial (Fin 2) F :=
      MvPolynomial.X 0 * MvPolynomial.X 1 * (2 - MvPolynomial.X 0 - MvPolynomial.X 1) -
        MvPolynomial.X 0
    have hQ_eval : MvPolynomial.aeval ![P_a.eval 0, P_b.eval 0] Q_bad = 0 := by
      simp only [Q_bad, map_sub, map_mul, map_ofNat, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact h1
    have hQ_zero : Q_bad = 0 := (algebraicIndependent_iff.mp hpin) Q_bad hQ_eval
    have hQ_ev1 : MvPolynomial.eval ![(1 : F), 0] Q_bad = 0 := by rw [hQ_zero, map_zero]
    simp only [Q_bad, map_sub, map_mul, map_ofNat, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hQ_ev1
    norm_num at hQ_ev1
  have h2σ_ne : (2 * σ : L[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : L)) h0
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_zero] at hev
    exact (mul_ne_zero h2_ne hσ0_ne) hev
  -- Step 2: Recover polynomial z₀ with σ^2 + P_a P_b P_ab - P_d = 2 σ z₀ and z₀^2 = P_a P_b P_ab
  have hfricke' : (σ ^ 2 + P_a * P_b * P_ab - P_d) ^ 2 = (2 * σ) ^ 2 * (P_a * P_b * P_ab) := by
    have hf : (σ ^ 2 + P_a * P_b * P_ab - P_d) ^ 2 = 4 * σ ^ 2 * P_a * P_b * P_ab := hfricke
    linear_combination hf
  obtain ⟨z₀, hz₀_lin, hz₀_sq⟩ := exists_eq_mul_and_sq_eq_of_sq_eq_mul_sq h2σ_ne hfricke'
  let p : L[X] := σ - z₀
  have hp_sq : p ^ 2 = P_a := by
    rw [← hPd]
    dsimp [p]
    linear_combination hz₀_lin + hz₀_sq
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hPa0 : P_a.eval 0 = 0 := by rw [← hp_sq, hp0]; simp
    have hX0 : MvPolynomial.aeval ![P_a.eval 0, P_b.eval 0]
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) = 0 := by
      simp [hPa0]
    have hX0_eq := (algebraicIndependent_iff.mp hpin) (MvPolynomial.X 0) hX0
    have hev := congrArg (MvPolynomial.eval ![(1 : F), 0]) hX0_eq
    simp at hev
  -- Step 3: Since z₀^2 = p^2 * (P_b * P_ab), recover polynomial v with z₀ = p * v and v^2 = P_b * P_ab
  have hz₀_sq' : z₀ ^ 2 = p ^ 2 * (P_b * P_ab) := by
    rw [hp_sq]; linear_combination hz₀_sq
  obtain ⟨v, hv_lin, hv_sq⟩ := exists_eq_mul_and_sq_eq_of_sq_eq_mul_sq hp_ne hz₀_sq'
  have hPab_eq : P_ab = p + 2 - p ^ 2 - P_b + p * v := by
    have hdef : p = P_a + P_b + P_ab - 2 - z₀ := rfl
    rw [← hp_sq, hv_lin] at hdef
    linear_combination -hdef
  -- Step 4: (x, y, z) = (p, 2 - P_b, v - p + 1) lies on x^2 + y^2 + z^2 + x y z = 2(x + y + z) - 1
  let x : L[X] := p
  let y : L[X] := 2 - P_b
  let z : L[X] := v - p + 1
  have hcubic : MarkoffCubicPt
      (C (algebraMap F L 2)) (C (algebraMap F L 2))
      (C (algebraMap F L 2)) (C (algebraMap F L (-1)))
      x y z := by
    unfold MarkoffCubicPt
    simp only [map_ofNat, map_neg, map_one]
    dsimp [x, y, z]
    have hrel : P_b ^ 2 + v ^ 2 - p * P_b * v + (p ^ 2 - p - 2) * P_b = 0 := by
      have hv2 := hv_sq
      rw [hPab_eq] at hv2
      linear_combination hv2
    linear_combination hrel
  -- Step 5: Check 2 ≤ eRk {x(0), y(0), z(0)} via {P_a(0), P_b(0)} ⊆ closure {x(0), y(0), z(0)}
  have hrk : 2 ≤ (AlgebraicIndependent.matroid F L).eRk
      ({x.eval 0, y.eval 0, z.eval 0} : Set L) := by
    let S₀ : Set L := {x.eval 0, y.eval 0, z.eval 0}
    have hind_range : (AlgebraicIndependent.matroid F L).Indep
        (Set.range ![P_a.eval 0, P_b.eval 0]) := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact hpin.to_subtype_range
    have hsub_cl : Set.range ![P_a.eval 0, P_b.eval 0] ⊆
        (AlgebraicIndependent.matroid F L).closure S₀ := by
      rw [AlgebraicIndependent.matroid_closure_eq]
      let A₀ := Algebra.adjoin F S₀
      have hx_mem : x.eval 0 ∈ A₀ := Algebra.subset_adjoin (by simp [S₀])
      have hy_mem : y.eval 0 ∈ A₀ := Algebra.subset_adjoin (by simp [S₀])
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_algebraicClosure]
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        have hPa_eq : P_a.eval 0 = (x.eval 0) ^ 2 := by
          have h0 := congrArg (Polynomial.eval (0 : L)) hp_sq
          rw [Polynomial.eval_pow] at h0
          exact h0.symm
        rw [hPa_eq]
        exact isAlgebraic_algebraMap (A := L) (⟨_, A₀.pow_mem hx_mem 2⟩ : A₀)
      · simp only [Fin.mk_one, Matrix.cons_val_one]
        have hPb_eq : P_b.eval 0 = algebraMap F L 2 - y.eval 0 := by
          dsimp [y]
          simp only [Polynomial.eval_sub, Polynomial.eval_ofNat, map_ofNat]
          ring
        rw [hPb_eq]
        exact isAlgebraic_algebraMap (A := L)
          (⟨_, A₀.sub_mem (A₀.algebraMap_mem 2) hy_mem⟩ : A₀)
    have hinj := hpin.injective
    have henc : (Set.range ![P_a.eval 0, P_b.eval 0]).encard = 2 := by
      have hne : P_a.eval 0 ≠ P_b.eval 0 := fun h => by
        have := hinj (show ![P_a.eval 0, P_b.eval 0] 0 = ![P_a.eval 0, P_b.eval 0] 1 from h)
        revert this; decide
      rw [range_pair_eq, Set.encard_pair hne]
    generalize AlgebraicIndependent.matroid F L = M at hind_range hsub_cl ⊢
    calc
      (2 : ℕ∞) = (Set.range ![P_a.eval 0, P_b.eval 0]).encard := henc.symm
      _ = M.eRk (Set.range ![P_a.eval 0, P_b.eval 0]) := hind_range.eRk_eq_encard.symm
      _ ≤ M.eRk (M.closure S₀) := M.eRk_mono hsub_cl
      _ = M.eRk S₀ := M.eRk_closure_eq S₀
  obtain ⟨hx0, hy0, hz0⟩ := markoff_cubic_polynomial_curve_constant hcubic hrk
  have hp0 : p.natDegree = 0 := hx0
  have hPb0 : P_b.natDegree = 0 := by
    have hPb_eq : P_b = C 2 - y := by dsimp [y]; simp [C_ofNat]
    rw [hPb_eq]
    refine Nat.eq_zero_of_le_zero ((Polynomial.natDegree_sub_le _ _).trans ?_)
    simp [Polynomial.natDegree_C, hy0]
  have hv0 : v.natDegree = 0 := by
    have hv_eq : v = z + p - C 1 := by dsimp [z]; simp only [C_1]; ring
    rw [hv_eq]
    have h1 : (z + p).natDegree ≤ 0 := (Polynomial.natDegree_add_le _ _).trans (by omega)
    have hC1 : (C 1 : L[X]).natDegree = 0 := Polynomial.natDegree_C _
    have h2 := Polynomial.natDegree_sub_le (z + p) (C 1)
    omega
  have hPa0 : P_a.natDegree = 0 := by
    rw [← hp_sq, sq]
    refine Nat.eq_zero_of_le_zero ((Polynomial.natDegree_mul_le).trans ?_)
    omega
  have hPd0 : P_d.natDegree = 0 := by rwa [hPd]
  have hPab0 : P_ab.natDegree = 0 := by
    rw [hPab_eq]
    have hpv0 : (p * v).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((Polynomial.natDegree_mul_le).trans (by omega))
    have hp2_0 : (p ^ 2).natDegree = 0 := by rwa [hp_sq]
    have h1 : (p + C 2).natDegree = 0 := by
      refine Nat.eq_zero_of_le_zero ((Polynomial.natDegree_add_le _ _).trans ?_)
      simp [Polynomial.natDegree_C, hp0]
    have heq : p + 2 - p ^ 2 - P_b + p * v = ((p + C 2) - p ^ 2 - P_b) + p * v := by
      simp [C_ofNat]
    rw [heq]
    have h2 : (p + C 2 - p ^ 2).natDegree ≤ 0 :=
      (Polynomial.natDegree_sub_le _ _).trans (by omega)
    have h3 : (p + C 2 - p ^ 2 - P_b).natDegree ≤ 0 :=
      (Polynomial.natDegree_sub_le _ _).trans (by omega)
    have h4 := Polynomial.natDegree_add_le (p + C 2 - p ^ 2 - P_b) (p * v)
    omega
  exact ⟨hPa0, hPb0, hPd0, hPab0⟩

/-- **Bar-`12` Sweep Polynomial Rigidity Theorem (Lemma 8.5(2) of Ren)**:
Over any characteristic-zero field `F` and any extension field `L / F`, let
`P_a, P_b, P_d, P_ab : L[X]` be a polynomial family of the four punctured-torus face readings on
bar `12` satisfying `(σ² + P_a P_b P_ab - P_d)² = 4 σ² P_a P_b P_ab` (`σ = P_a + P_b + P_ab - 2`)
with `P_d` constant (`P_d.natDegree = 0`), and suppose the pin readings
`(P_d(0), P_a(0), P_b(0)) = (t₁, t₂, t₃)` are algebraically independent over `F`. Then all four
readings are constant. -/
theorem bar12_sweep_polynomial_family_constant
    {F L : Type*} [Field F] [CharZero F] [Field L] [Algebra F L]
    {P_a P_b P_d P_ab : L[X]}
    (hfricke :
      let σ := P_a + P_b + P_ab - 2
      (σ ^ 2 + P_a * P_b * P_ab - P_d) ^ 2 = 4 * σ ^ 2 * P_a * P_b * P_ab)
    (hPd_const : P_d.natDegree = 0)
    (hpin : AlgebraicIndependent F ![P_d.eval 0, P_a.eval 0, P_b.eval 0]) :
    P_a.natDegree = 0 ∧ P_b.natDegree = 0 ∧ P_d.natDegree = 0 ∧ P_ab.natDegree = 0 := by
  let σ : L[X] := P_a + P_b + P_ab - 2
  have h2_ne : (2 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap F L) 2]
    exact (map_ne_zero (algebraMap F L)).mpr two_ne_zero
  -- Step 1: Rule out σ(0) = 0 using AlgebraicIndependent F ![P_d(0), P_a(0), P_b(0)]
  have hσ0_ne : σ.eval 0 ≠ 0 := by
    intro hσ0
    have hev : ((σ.eval 0) ^ 2 + P_a.eval 0 * P_b.eval 0 * P_ab.eval 0 - P_d.eval 0) ^ 2 =
        4 * (σ.eval 0) ^ 2 * (P_a.eval 0 * P_b.eval 0 * P_ab.eval 0) := by
      have h0 := congrArg (Polynomial.eval (0 : L)) hfricke
      simp only [σ, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_ofNat] at h0 ⊢
      linear_combination h0
    rw [hσ0] at hev
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero,
      zero_mul] at hev
    have h1 : P_a.eval 0 * P_b.eval 0 * P_ab.eval 0 - P_d.eval 0 = 0 := sq_eq_zero_iff.mp hev
    have h2 : P_ab.eval 0 = 2 - P_a.eval 0 - P_b.eval 0 := by
      have hs : P_a.eval 0 + P_b.eval 0 + P_ab.eval 0 - 2 = 0 := by
        simpa [σ, Polynomial.eval_sub, Polynomial.eval_add] using hσ0
      linear_combination hs
    rw [h2] at h1
    let Q_bad : MvPolynomial (Fin 3) F :=
      MvPolynomial.X 1 * MvPolynomial.X 2 * (2 - MvPolynomial.X 1 - MvPolynomial.X 2) -
        MvPolynomial.X 0
    have hQ_eval : MvPolynomial.aeval ![P_d.eval 0, P_a.eval 0, P_b.eval 0] Q_bad = 0 := by
      simp only [Q_bad, map_sub, map_mul, map_ofNat, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      exact h1
    have hQ_zero : Q_bad = 0 := (algebraicIndependent_iff.mp hpin) Q_bad hQ_eval
    have hQ_ev1 : MvPolynomial.eval ![(1 : F), 0, 0] Q_bad = 0 := by rw [hQ_zero, map_zero]
    simp only [Q_bad, map_sub, map_mul, map_ofNat, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hQ_ev1
    norm_num at hQ_ev1
  have h2σ_ne : (2 * σ : L[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : L)) h0
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_zero] at hev
    exact (mul_ne_zero h2_ne hσ0_ne) hev
  -- Step 2: Recover polynomial z₀ and constant signed commutator trace c = σ - z₀
  have hfricke' : (σ ^ 2 + P_a * P_b * P_ab - P_d) ^ 2 = (2 * σ) ^ 2 * (P_a * P_b * P_ab) := by
    have hf : (σ ^ 2 + P_a * P_b * P_ab - P_d) ^ 2 = 4 * σ ^ 2 * P_a * P_b * P_ab := hfricke
    linear_combination hf
  obtain ⟨z₀, hz₀_lin, hz₀_sq⟩ := exists_eq_mul_and_sq_eq_of_sq_eq_mul_sq h2σ_ne hfricke'
  let c : L[X] := σ - z₀
  have hc_sq : c ^ 2 = P_d := by
    dsimp [c]
    linear_combination hz₀_lin + hz₀_sq
  have hc_const : c.natDegree = 0 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    · have h2deg : (c ^ 2).natDegree = 2 * c.natDegree := by
        rw [sq, Polynomial.natDegree_mul hc0 hc0]; omega
      rw [hc_sq, hPd_const] at h2deg
      omega
  let c₀ : L := c.eval 0
  have hc_eq : c = C c₀ := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hc_const]
    congr 1
    exact Polynomial.coeff_zero_eq_eval_zero c
  have hc₀_sq : c₀ ^ 2 = P_d.eval 0 := by
    have := congrArg (Polynomial.eval (0 : L)) hc_sq
    simpa [c₀] using this
  -- Step 3: Set E = F(c₀) and (x, y, z) = (2 - P_a, 2 - P_b, 2 - P_ab)
  let E := IntermediateField.adjoin F ({c₀} : Set L)
  let cE : E := ⟨c₀, IntermediateField.subset_adjoin F ({c₀} : Set L) rfl⟩
  let x : L[X] := 2 - P_a
  let y : L[X] := 2 - P_b
  let z : L[X] := 2 - P_ab
  have hcubic : MarkoffCubicPt
      (C (algebraMap E L (4 - 2 * cE)))
      (C (algebraMap E L (4 - 2 * cE)))
      (C (algebraMap E L (4 - 2 * cE)))
      (C (algebraMap E L (8 * cE - 8 - cE ^ 2)))
      x y z := by
    unfold MarkoffCubicPt
    have hcE_val : (algebraMap E L (4 - 2 * cE)) = 4 - 2 * c₀ := rfl
    have hdE_val : (algebraMap E L (8 * cE - 8 - cE ^ 2)) = 8 * c₀ - 8 - c₀ ^ 2 := rfl
    rw [hcE_val, hdE_val]
    dsimp [x, y, z]
    have hz₀_eq : z₀ = P_a + P_b + P_ab - 2 - C c₀ := by
      have : C c₀ = P_a + P_b + P_ab - 2 - z₀ := hc_eq.symm
      linear_combination this
    have hrel : (P_a + P_b + P_ab - C c₀ - 2) ^ 2 - P_a * P_b * P_ab = 0 := by
      have hsq := hz₀_sq
      rw [hz₀_eq] at hsq
      linear_combination hsq
    simp only [C_sub, C_mul, C_pow, C_ofNat]
    linear_combination hrel
  -- Step 4: Prove 2 ≤ (matroid E L).eRk {x(0), y(0), z(0)} by comparing with (matroid F L).eRk
  have hrk : 2 ≤ (AlgebraicIndependent.matroid E L).eRk
      ({x.eval 0, y.eval 0, z.eval 0} : Set L) := by
    by_contra hlt
    push Not at hlt
    have hle1 : (AlgebraicIndependent.matroid E L).eRk
        ({x.eval 0, y.eval 0, z.eval 0} : Set L) ≤ 1 := Order.le_of_lt_add_one hlt
    let S₀ : Set L := {x.eval 0, y.eval 0, z.eval 0}
    obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid E L).exists_isBasis' S₀
    have hI_enc : I.encard ≤ 1 := by rw [hI.encard_eq_eRk]; exact hle1
    have hS₀_cl : S₀ ⊆ (AlgebraicIndependent.matroid E L).closure I := by
      have hb := hI.isBasis_inter_ground
      rw [AlgebraicIndependent.matroid_e, Set.inter_univ] at hb
      exact hb.subset_closure
    -- Show M_E.closure I ⊆ M_F.closure (insert c₀ I)
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have hcl_tower : (AlgebraicIndependent.matroid E L).closure I ⊆
        (AlgebraicIndependent.matroid F L).closure (insert c₀ I) := by
      rw [AlgebraicIndependent.matroid_closure_eq, AlgebraicIndependent.matroid_closure_eq]
      let R₀ := Algebra.adjoin F (insert c₀ I)
      let K_I := IntermediateField.adjoin F (insert c₀ I)
      have hsub_KI : ((Algebra.adjoin E I).restrictScalars F : Subalgebra F L) ≤
          K_I.toSubalgebra := by
        change ((Algebra.adjoin E I : Subalgebra E L) : Set L) ⊆ (K_I : Set L)
        have hE_le : E ≤ K_I :=
          IntermediateField.adjoin.mono F _ _
            (Set.singleton_subset_iff.mpr (Set.mem_insert c₀ I))
        have hAlg : Algebra.adjoin E I ≤
            { carrier := K_I
              mul_mem' := K_I.mul_mem
              one_mem' := K_I.one_mem
              add_mem' := K_I.add_mem
              zero_mem' := K_I.zero_mem
              algebraMap_mem' := fun e => hE_le e.2 } :=
          Algebra.adjoin_le (fun u hu =>
            IntermediateField.subset_adjoin F (insert c₀ I) (Set.mem_insert_of_mem c₀ hu))
        exact hAlg
      let f : (Algebra.adjoin E I).restrictScalars F →+* K_I :=
        (Subalgebra.inclusion hsub_KI).toRingHom
      have hf_inj : Function.Injective f := Subalgebra.inclusion_injective hsub_KI
      intro t ht
      rw [SetLike.mem_coe, mem_algebraicClosure] at ht ⊢
      have ht' : IsAlgebraic ((Algebra.adjoin E I).restrictScalars F) t := ht
      have h_KI : IsAlgebraic K_I t :=
        ht'.ringHom_of_comp_eq f (RingHom.id L) hf_inj (by ext u; rfl)
      exact h_KI.restrictScalars R₀
    -- Hence {P_d(0), P_a(0), P_b(0)} ⊆ M_F.closure (insert c₀ I)
    have hpin_sub : Set.range ![P_d.eval 0, P_a.eval 0, P_b.eval 0] ⊆
        (AlgebraicIndependent.matroid F L).closure (insert c₀ I) := by
      have hx_cl : x.eval 0 ∈ (AlgebraicIndependent.matroid F L).closure (insert c₀ I) :=
        hcl_tower (hS₀_cl (by simp [S₀]))
      have hy_cl : y.eval 0 ∈ (AlgebraicIndependent.matroid F L).closure (insert c₀ I) :=
        hcl_tower (hS₀_cl (by simp [S₀]))
      rw [AlgebraicIndependent.matroid_closure_eq] at hx_cl hy_cl ⊢
      rw [SetLike.mem_coe, mem_algebraicClosure] at hx_cl hy_cl
      let R₀ := Algebra.adjoin F (insert c₀ I)
      have hc₀_R₀ : c₀ ∈ R₀ := Algebra.subset_adjoin (Set.mem_insert c₀ I)
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_algebraicClosure]
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [← hc₀_sq]
        exact isAlgebraic_algebraMap (A := L) (⟨_, R₀.pow_mem hc₀_R₀ 2⟩ : R₀)
      · simp only [Fin.mk_one, Matrix.cons_val_one]
        have hPa_eq : P_a.eval 0 = algebraMap R₀ L 2 - x.eval 0 := by
          change P_a.eval 0 = (2 : L) - (2 - P_a).eval 0
          simp only [Polynomial.eval_sub, Polynomial.eval_ofNat]; ring
        rw [hPa_eq]
        exact (isAlgebraic_algebraMap (R := R₀) (A := L) 2).sub hx_cl
      · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        have hPb_eq : P_b.eval 0 = algebraMap R₀ L 2 - y.eval 0 := by
          change P_b.eval 0 = (2 : L) - (2 - P_b).eval 0
          simp only [Polynomial.eval_sub, Polynomial.eval_ofNat]; ring
        rw [hPb_eq]
        exact (isAlgebraic_algebraMap (R := R₀) (A := L) 2).sub hy_cl
    have hind_pin : (AlgebraicIndependent.matroid F L).Indep
        (Set.range ![P_d.eval 0, P_a.eval 0, P_b.eval 0]) := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact hpin.to_subtype_range
    have henc3 : (Set.range ![P_d.eval 0, P_a.eval 0, P_b.eval 0]).encard = 3 := by
      have hinj := hpin.injective
      have h01 : P_d.eval 0 ≠ P_a.eval 0 := fun h => by
        have := hinj (show ![P_d.eval 0, P_a.eval 0, P_b.eval 0] 0 =
          ![P_d.eval 0, P_a.eval 0, P_b.eval 0] 1 from h)
        revert this; decide
      have h02 : P_d.eval 0 ≠ P_b.eval 0 := fun h => by
        have := hinj (show ![P_d.eval 0, P_a.eval 0, P_b.eval 0] 0 =
          ![P_d.eval 0, P_a.eval 0, P_b.eval 0] 2 from h)
        revert this; decide
      have h12 : P_a.eval 0 ≠ P_b.eval 0 := fun h => by
        have := hinj (show ![P_d.eval 0, P_a.eval 0, P_b.eval 0] 1 =
          ![P_d.eval 0, P_a.eval 0, P_b.eval 0] 2 from h)
        revert this; decide
      have hnotMem : P_d.eval 0 ∉ ({P_a.eval 0, P_b.eval 0} : Set L) := by
        intro hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        exact hmem.elim h01 h02
      rw [range_triple_eq, Set.encard_insert_of_notMem hnotMem, Set.encard_pair h12]
      rfl
    generalize AlgebraicIndependent.matroid F L = MF at hpin_sub hind_pin
    have h3_le_2 : (3 : ℕ∞) ≤ 2 := by
      calc
        (3 : ℕ∞) = (Set.range ![P_d.eval 0, P_a.eval 0, P_b.eval 0]).encard := henc3.symm
        _ = MF.eRk (Set.range ![P_d.eval 0, P_a.eval 0, P_b.eval 0]) :=
          hind_pin.eRk_eq_encard.symm
        _ ≤ MF.eRk (MF.closure (insert c₀ I)) := MF.eRk_mono hpin_sub
        _ = MF.eRk (insert c₀ I) := MF.eRk_closure_eq _
        _ ≤ (insert c₀ I).encard := MF.eRk_le_encard _
        _ ≤ I.encard + 1 := Set.encard_insert_le _ _
        _ ≤ 1 + 1 := add_le_add_left hI_enc 1
        _ = 2 := rfl
    exact absurd h3_le_2 (by decide)
  obtain ⟨hx0, hy0, hz0⟩ := markoff_cubic_polynomial_curve_constant hcubic hrk
  have hPa0 : P_a.natDegree = 0 := by
    have hPa_eq : P_a = C 2 - x := by dsimp [x]; simp [C_ofNat]
    rw [hPa_eq]
    refine Nat.eq_zero_of_le_zero ((Polynomial.natDegree_sub_le _ _).trans ?_)
    simp [Polynomial.natDegree_C, hx0]
  have hPb0 : P_b.natDegree = 0 := by
    have hPb_eq : P_b = C 2 - y := by dsimp [y]; simp [C_ofNat]
    rw [hPb_eq]
    refine Nat.eq_zero_of_le_zero ((Polynomial.natDegree_sub_le _ _).trans ?_)
    simp [Polynomial.natDegree_C, hy0]
  have hPab0 : P_ab.natDegree = 0 := by
    have hPab_eq : P_ab = C 2 - z := by dsimp [z]; simp [C_ofNat]
    rw [hPab_eq]
    refine Nat.eq_zero_of_le_zero ((Polynomial.natDegree_sub_le _ _).trans ?_)
    simp [Polynomial.natDegree_C, hz0]
  exact ⟨hPa0, hPb0, hPd_const, hPab0⟩

/-- **Explicit Generic-Point Non-Vacuity Witness for Bar-`03` Sweep Rigidity**:
Over any characteristic-zero field `F`, `L := FractionRing (MvPolynomial (Fin 2) F)` admits an
explicit rational point `(P_a, P_b, P_d, P_ab)` satisfying the `PGL₂` squared-trace Fricke equation,
`P_d = P_a`, and `AlgebraicIndependent F ![P_a, P_b]`. -/
theorem exists_bar03_generic_pin_witness (F : Type*) [Field F] [CharZero F] :
    let L := FractionRing (MvPolynomial (Fin 2) F)
    ∃ P_a P_b P_d P_ab : L,
      (let σ := P_a + P_b + P_ab - 2
       (σ ^ 2 + P_a * P_b * P_ab - P_d) ^ 2 = 4 * σ ^ 2 * P_a * P_b * P_ab) ∧
      P_d = P_a ∧
      AlgebraicIndependent F ![P_a, P_b] := by
  intro L
  let ι := algebraMap (MvPolynomial (Fin 2) F) L
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
  let p : L := ι (MvPolynomial.X 0)
  let s : L := ι (MvPolynomial.X 1)
  have hden_poly_ne :
      (1 + (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ 2 -
        MvPolynomial.X 0 * MvPolynomial.X 1) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![(0 : F), 0]) h0
    simp at hev
  have hden_ne : (1 + s ^ 2 - p * s : L) ≠ 0 := by
    have heq : (1 + s ^ 2 - p * s : L) =
        ι (1 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1) := by
      simp [p, s]
    rw [heq]
    intro h0
    exact hden_poly_ne (hι_inj (h0.trans (map_zero ι).symm))
  let H : L := (2 - p) * (p + 1) / (1 + s ^ 2 - p * s)
  let v : L := s * H
  let P_a : L := p ^ 2
  let P_b : L := H
  let P_d : L := p ^ 2
  let P_ab : L := p + 2 - p ^ 2 - H + p * v
  refine ⟨P_a, P_b, P_d, P_ab, ?_, rfl, ?_⟩
  · dsimp [P_a, P_b, P_d, P_ab, v, H]
    field_simp [hden_ne]
    ring
  · -- Prove AlgebraicIndependent F ![P_a, P_b] via matroid rank = 2 inside L
    have htb_mv : IsTranscendenceBasis F
        (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) F) :=
      IsTranscendenceBasis.mvPolynomial (Fin 2) F
    have : Algebra.IsAlgebraic (MvPolynomial (Fin 2) F) L :=
      IsLocalization.isAlgebraic L (nonZeroDivisors (MvPolynomial (Fin 2) F))
    have htb_L : IsTranscendenceBasis F (ι ∘ MvPolynomial.X : Fin 2 → L) :=
      htb_mv.algebraMap_comp
    have hbase : (AlgebraicIndependent.matroid F L).IsBase
        (Set.range (ι ∘ MvPolynomial.X : Fin 2 → L)) := by
      rw [AlgebraicIndependent.matroid_isBase_iff]
      exact htb_L.to_subtype_range
    -- Show {p, s} ⊆ (matroid F L).closure {P_a, P_b}
    have hcl : Set.range (ι ∘ MvPolynomial.X : Fin 2 → L) ⊆
        (AlgebraicIndependent.matroid F L).closure ({P_a, P_b} : Set L) := by
      rw [AlgebraicIndependent.matroid_closure_eq]
      let A₀ := Algebra.adjoin F ({P_a, P_b} : Set L)
      have hPa_mem : P_a ∈ A₀ := Algebra.subset_adjoin (by simp)
      have hPb_mem : P_b ∈ A₀ := Algebra.subset_adjoin (by simp)
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_algebraicClosure]
      fin_cases i
      · change IsAlgebraic A₀ p
        let Qp : A₀[X] := X ^ 2 - C ⟨P_a, hPa_mem⟩
        have hQp_ne : Qp ≠ 0 := by
          intro h0
          have hc2 := congrArg (fun q : A₀[X] => q.coeff 2) h0
          simp [Qp, Polynomial.coeff_X_pow] at hc2
        refine ⟨Qp, hQp_ne, ?_⟩
        simp [Qp, P_a]
      · change IsAlgebraic A₀ s
        have hH_ne : H ≠ 0 := by
          dsimp [H]
          have hnum_poly_ne :
              ((2 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F) *
                (MvPolynomial.X 0 + 1)) ≠ 0 := by
            intro h0
            have hev := congrArg (MvPolynomial.eval ![(0 : F), 0]) h0
            simp at hev
          have hnum_ne : (2 - p) * (p + 1) ≠ 0 := by
            have heq : (2 - p) * (p + 1) =
                ι ((2 - MvPolynomial.X 0) * (MvPolynomial.X 0 + 1)) := by
              simp only [p, map_mul, map_sub, map_add, map_ofNat, map_one]
            rw [heq]
            intro h0
            exact hnum_poly_ne (hι_inj (h0.trans (map_zero ι).symm))
          exact div_ne_zero hnum_ne hden_ne
        let aH : A₀ := ⟨P_b, hPb_mem⟩
        let aPa : A₀ := ⟨P_a, hPa_mem⟩
        let Qs : A₀[X] :=
          (C aH * (1 + X ^ 2) + C aPa - 2) ^ 2 - C aPa * (1 + C aH * X) ^ 2
        have hQs_ne : Qs ≠ 0 := by
          intro h0
          have hc4 := congrArg (fun q : A₀[X] => (q.coeff 4 : L)) h0
          have hc4_val : (Qs.coeff 4 : L) = H ^ 2 := by
            have hring : Qs =
                C (aH ^ 2) * X ^ 4 +
                  C (-2 * aPa * aH) * X +
                  C ((2 * aH * (aH + aPa - 2)) - aPa * aH ^ 2) * X ^ 2 +
                  C ((aH + aPa - 2) ^ 2 - aPa) := by
              dsimp only [Qs]
              simp only [C_add, C_sub, C_mul, C_neg, C_pow, C_ofNat]
              ring
            rw [hring]
            simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
              Polynomial.coeff_X, Polynomial.coeff_C]
            simp [aH, P_b]
          rw [hc4_val, Polynomial.coeff_zero, ZeroMemClass.coe_zero] at hc4
          exact pow_ne_zero 2 hH_ne hc4
        refine ⟨Qs, hQs_ne, ?_⟩
        simp only [Qs, map_sub, map_pow, map_add, map_mul, map_one, map_ofNat,
          Polynomial.aeval_X, Polynomial.aeval_C]
        change (H * (1 + s ^ 2) + P_a - 2) ^ 2 - P_a * (1 + H * s) ^ 2 = 0
        have hrel : H * (1 + s ^ 2 - p * s) = (2 - p) * (p + 1) :=
          div_mul_cancel₀ _ hden_ne
        dsimp [P_a]
        linear_combination (H * (1 + s ^ 2) + p ^ 2 - 2 + p * (1 + H * s)) * hrel
    have hps_enc : (Set.range (ι ∘ MvPolynomial.X : Fin 2 → L)).encard = 2 := by
      have hne : p ≠ s := fun h => by
        have := htb_L.1.injective (show (ι ∘ MvPolynomial.X) 0 = (ι ∘ MvPolynomial.X) 1 from h)
        revert this; decide
      have hset : Set.range (ι ∘ MvPolynomial.X : Fin 2 → L) = {p, s} := by
        ext t
        simp only [Set.mem_range, Fin.exists_fin_two, Function.comp_apply,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        change (p = t ∨ s = t) ↔ (t = p ∨ t = s)
        tauto
      rw [hset, Set.encard_pair hne]
    have hpair_le2 : ({P_a, P_b} : Set L).encard ≤ 2 := by
      calc
        ({P_a, P_b} : Set L).encard ≤ ({P_b} : Set L).encard + 1 :=
          Set.encard_insert_le _ _
        _ = 1 + 1 := by rw [Set.encard_singleton]
        _ = 2 := rfl
    have hind_pair_and_enc :
        (AlgebraicIndependent.matroid F L).Indep ({P_a, P_b} : Set L) ∧
          ({P_a, P_b} : Set L).encard = 2 := by
      generalize AlgebraicIndependent.matroid F L = M at hbase hcl ⊢
      have heRank2 : M.eRank = 2 := by rw [← hbase.encard_eq_eRank, hps_enc]
      have heRk2 : M.eRk ({P_a, P_b} : Set L) = 2 := by
        apply le_antisymm
        · exact (M.eRk_le_encard _).trans hpair_le2
        · calc
            (2 : ℕ∞) = M.eRank := heRank2.symm
            _ = M.eRk (Set.range (ι ∘ MvPolynomial.X : Fin 2 → L)) := hbase.eRk_eq_eRank.symm
            _ ≤ M.eRk (M.closure ({P_a, P_b} : Set L)) := M.eRk_mono hcl
            _ = M.eRk ({P_a, P_b} : Set L) := M.eRk_closure_eq _
      obtain ⟨I, hI⟩ := M.exists_isBasis' ({P_a, P_b} : Set L)
      have hI_enc : I.encard = 2 := by rw [hI.encard_eq_eRk, heRk2]
      have hpair_enc : ({P_a, P_b} : Set L).encard = 2 :=
        le_antisymm hpair_le2 (hI_enc ▸ Set.encard_le_encard hI.subset)
      have hI_eq : I = {P_a, P_b} :=
        Set.Finite.eq_of_subset_of_encard_le'
          (Set.toFinite ({P_a, P_b} : Set L))
          hI.subset (by rw [hpair_enc, hI_enc])
      exact ⟨hI_eq ▸ hI.indep, hpair_enc⟩
    rcases hind_pair_and_enc with ⟨hind_pair, hpair_enc⟩
    have hPa_ne_Pb : P_a ≠ P_b := by
      intro heq
      rw [heq, Set.pair_eq_singleton, Set.encard_singleton] at hpair_enc
      exact absurd hpair_enc (by decide)
    have hinj_vec : Function.Injective ![P_a, P_b] := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hPa_ne_Pb
      · exact absurd hij.symm hPa_ne_Pb
      · rfl
    rw [AlgebraicIndependent.matroid_indep_iff] at hind_pair
    rw [← range_pair_eq P_a P_b] at hind_pair
    exact (algebraicIndependent_subtype_range hinj_vec).mp hind_pair

end MarkoffRigidity

/-! ## Section 4: OpenAI Knot-Bar Quartic Invariants and Coprimality Modulo `101` -/

section KnotBarQuartic

instance fact_prime_101 : Fact (Nat.Prime 101) := ⟨by decide⟩

/-- First knot-bar conic center coordinate `x₀ = 2 / (h (4 - (q + q⁻¹)²))` (`X-param.tex` §3.3). -/
noncomputable def knotBarX0 {K : Type*} [Field K] (q h : K) : K :=
  2 * (h * (4 - (q + q⁻¹) ^ 2))⁻¹

/-- First knot-bar conic center coordinate `y₀ = (q + q⁻¹) x₀ / 2` (`X-param.tex` §3.3). -/
noncomputable def knotBarY0 {K : Type*} [Field K] (q h : K) : K :=
  (q + q⁻¹) * knotBarX0 q h * 2⁻¹

/-- First knot-bar conic scale `b = (x₀ - 2)/h - (x₀² + y₀² + c² - c x₀ y₀ - 4)` (`X-param.tex`). -/
noncomputable def knotBarB {K : Type*} [Field K] (q h : K) : K :=
  let c := q + q⁻¹
  let x₀ := knotBarX0 q h
  let y₀ := knotBarY0 q h
  (x₀ - 2) * h⁻¹ - (x₀ ^ 2 + y₀ ^ 2 + c ^ 2 - c * x₀ * y₀ - 4)

/-- Cleared polynomial `T · x(T) ∈ K[X]` on the first knot-bar conic (`X-param.tex` §3.3). -/
noncomputable def knotBarXT {K : Type*} [Field K] (q h : K) : K[X] :=
  let dq_inv := (q - q⁻¹)⁻¹
  C (q * dq_inv * knotBarB q h) + C (knotBarX0 q h) * X + C (-q⁻¹ * dq_inv) * X ^ 2

/-- Cleared polynomial `T · y(T) ∈ K[X]` on the first knot-bar conic (`X-param.tex` §3.3). -/
noncomputable def knotBarYT {K : Type*} [Field K] (q h : K) : K[X] :=
  let dq_inv := (q - q⁻¹)⁻¹
  C (dq_inv * knotBarB q h) + C (knotBarY0 q h) * X + C (-dq_inv) * X ^ 2

/-- Cleared second-conic scale `T · B(T) ∈ K[X]` (`B = (y - 2)/H' - C² + 4`, `X-param.tex` §3.3). -/
noncomputable def knotBarBT {K : Type*} [Field K] (q Q h Hp : K) : K[X] :=
  C Hp⁻¹ * (knotBarYT q h - 2 * X) - C ((Q + Q⁻¹) ^ 2 - 4) * X

/-- Cleared discriminant factor `T² · A(T) = (T x(T))² - 4 T² ∈ K[X]` (`A = x² - 4`). -/
noncomputable def knotBarAT {K : Type*} [Field K] (q h : K) : K[X] :=
  (knotBarXT q h) ^ 2 - 4 * X ^ 2

/-- Cleared degree-`≤ 12` binary quartic invariant `i(T) = T⁶ I(T)` of the knot-bar conic
double-cover fibration `(U Z)² = F(U)` over `ℙ¹_T`, defined directly from the conic parameters
`(q, Q, h, H')` of `X-param.tex` Section 3.3 (Proposition 3.2). -/
noncomputable def knotBarQuarticI {K : Type*} [Field K] (q Q h Hp : K) : K[X] :=
  let dQ_inv := (Q - Q⁻¹)⁻¹
  let α := -Q⁻¹ * dQ_inv
  let β := Q * dQ_inv
  let γ := -dQ_inv
  let ε := dQ_inv
  let A_T := knotBarAT q h
  let B_T := knotBarBT q Q h Hp
  let a_T : K[X] := C (α ^ 2) * A_T
  let a₃ : K := 4 * γ
  let c₁_T : K[X] := C (2 * α * β) * (A_T * B_T) - 4 * X * A_T - 8 * X ^ 3
  let d_T : K[X] := C (4 * ε) * B_T
  let e_T : K[X] := C (β ^ 2) * (A_T * B_T ^ 2)
  12 * a_T * e_T - C (3 * a₃) * (X ^ 5 * d_T) + c₁_T ^ 2

/-- Cleared degree-`≤ 18` binary quartic invariant `j₄(T) = T⁹ J₄(T)` of the knot-bar conic
double-cover fibration `(U Z)² = F(U)` over `ℙ¹_T`, defined directly from `(q, Q, h, H')`
(`X-param.tex` Section 3.3, Proposition 3.2). -/
noncomputable def knotBarQuarticJ4 {K : Type*} [Field K] (q Q h Hp : K) : K[X] :=
  let dQ_inv := (Q - Q⁻¹)⁻¹
  let α := -Q⁻¹ * dQ_inv
  let β := Q * dQ_inv
  let γ := -dQ_inv
  let ε := dQ_inv
  let A_T := knotBarAT q h
  let B_T := knotBarBT q Q h Hp
  let a_T : K[X] := C (α ^ 2) * A_T
  let a₃ : K := 4 * γ
  let c₁_T : K[X] := C (2 * α * β) * (A_T * B_T) - 4 * X * A_T - 8 * X ^ 3
  let d_T : K[X] := C (4 * ε) * B_T
  let e_T : K[X] := C (β ^ 2) * (A_T * B_T ^ 2)
  72 * a_T * c₁_T * e_T + C (9 * a₃) * (X ^ 5 * c₁_T * d_T) -
    27 * X ^ 5 * a_T * d_T ^ 2 - C (27 * a₃ ^ 2) * (X ^ 5 * e_T) - 2 * c₁_T ^ 3

/-- Explicit degree-`12` reduction modulo `101` of `i(T)` at `(q, Q, h, H') = (2, 3, 1, 2)`
(`(85, 12, 91, 90, 95, 24, 23, 10, 48, 63, 72, 8, 22)` in descending powers of `T`). -/
noncomputable def knotBarSpecIMod101 : (ZMod 101)[X] :=
  22 + 8 * X + 72 * X ^ 2 + 63 * X ^ 3 + 48 * X ^ 4 + 10 * X ^ 5 + 23 * X ^ 6 +
    24 * X ^ 7 + 95 * X ^ 8 + 90 * X ^ 9 + 91 * X ^ 10 + 12 * X ^ 11 + 85 * X ^ 12

/-- Explicit degree-`18` reduction modulo `101` of `j₄(T)` at `(q, Q, h, H') = (2, 3, 1, 2)`
(`(33, 26, 59, 82, 57, 1, 45, 98, 16, 62, 96, 56, 65, 97, 57, 61, 0, 42, 77)` descending). -/
noncomputable def knotBarSpecJ4Mod101 : (ZMod 101)[X] :=
  77 + 42 * X + 61 * X ^ 3 + 57 * X ^ 4 + 97 * X ^ 5 + 65 * X ^ 6 + 56 * X ^ 7 +
    96 * X ^ 8 + 62 * X ^ 9 + 16 * X ^ 10 + 98 * X ^ 11 + 45 * X ^ 12 + X ^ 13 +
    57 * X ^ 14 + 82 * X ^ 15 + 59 * X ^ 16 + 26 * X ^ 17 + 33 * X ^ 18

private theorem poly_101_eq_zero : (101 : (ZMod 101)[X]) = 0 := by
  rw [← map_ofNat C 101]
  have h0 : (101 : ZMod 101) = 0 := rfl
  rw [h0, map_zero]

private theorem zmod101_inv_two : (2 : ZMod 101)⁻¹ = 51 :=
  inv_eq_of_mul_eq_one_right (by decide)

private theorem zmod101_inv_three : (3 : ZMod 101)⁻¹ = 34 :=
  inv_eq_of_mul_eq_one_right (by decide)

private theorem zmod101_inv_23 : (23 : ZMod 101)⁻¹ = 22 :=
  inv_eq_of_mul_eq_one_right (by decide)

private theorem zmod101_inv_dq : ((2 : ZMod 101) - 51)⁻¹ = 68 :=
  inv_eq_of_mul_eq_one_right (by decide)

private theorem zmod101_inv_dQ : ((3 : ZMod 101) - 34)⁻¹ = 13 :=
  inv_eq_of_mul_eq_one_right (by decide)

/-- Both first-principles quartic invariants at `(q, Q, h, H') = (2, 3, 1, 2)` over `ZMod 101`
match the explicit polynomials of `X-param.tex` Proposition 3.2. -/
theorem knotBarQuartic_spec_eq_mod101 :
    knotBarQuarticI (2 : ZMod 101) 3 1 2 = knotBarSpecIMod101 ∧
      knotBarQuarticJ4 (2 : ZMod 101) 3 1 2 = knotBarSpecJ4Mod101 := by
  have h101 := poly_101_eq_zero
  have hx0 : knotBarX0 (2 : ZMod 101) 1 = 44 := by
    unfold knotBarX0
    rw [zmod101_inv_two]
    have hden : (1 : ZMod 101) * (4 - (2 + 51) ^ 2) = 23 := by decide
    rw [hden, zmod101_inv_23]
    decide
  have hy0 : knotBarY0 (2 : ZMod 101) 1 = 55 := by
    unfold knotBarY0
    rw [hx0, zmod101_inv_two]
    decide
  have hb : knotBarB (2 : ZMod 101) 1 = 43 := by
    unfold knotBarB
    dsimp only
    rw [hx0, hy0, zmod101_inv_two, inv_one]
    decide
  have hxT : knotBarXT (2 : ZMod 101) 1 = 91 + 44 * X + 67 * X ^ 2 := by
    unfold knotBarXT
    dsimp only
    rw [hx0, hb, zmod101_inv_two, zmod101_inv_dq]
    have c0 : ((2 : ZMod 101) * 68 * 43) = 91 := by decide
    have c2 : (-(51 : ZMod 101) * 68) = 67 := by decide
    rw [c0, c2]
    simp only [C_ofNat]
  have hyT : knotBarYT (2 : ZMod 101) 1 = 96 + 55 * X + 33 * X ^ 2 := by
    unfold knotBarYT
    dsimp only
    rw [hy0, hb, zmod101_inv_two, zmod101_inv_dq]
    have c0 : ((68 : ZMod 101) * 43) = 96 := by decide
    have c2 : (-68 : ZMod 101) = 33 := by decide
    rw [c0, c2]
    simp only [C_ofNat]
  have hBT : knotBarBT (2 : ZMod 101) 3 1 2 = 48 + 25 * X + 67 * X ^ 2 := by
    unfold knotBarBT
    rw [hyT, zmod101_inv_two, zmod101_inv_three]
    have cC : (((3 : ZMod 101) + 34) ^ 2 - 4) = 52 := by decide
    rw [cC]
    simp only [C_ofNat]
    apply sub_eq_zero.mp
    calc
      (51 : (ZMod 101)[X]) * ((96 + 55 * X + 33 * X ^ 2) - 2 * X) - 52 * X -
          (48 + 25 * X + 67 * X ^ 2) =
          101 * (48 + 26 * X + 16 * X ^ 2) := by ring
      _ = 0 := by rw [h101, zero_mul]
  have hAT : knotBarAT (2 : ZMod 101) 1 =
      100 + 29 * X + 87 * X ^ 2 + 38 * X ^ 3 + 45 * X ^ 4 := by
    unfold knotBarAT
    rw [hxT]
    apply sub_eq_zero.mp
    calc
      (91 + 44 * X + 67 * X ^ 2 : (ZMod 101)[X]) ^ 2 - 4 * X ^ 2 -
          (100 + 29 * X + 87 * X ^ 2 + 38 * X ^ 3 + 45 * X ^ 4) =
          101 * (81 + 79 * X + 139 * X ^ 2 + 58 * X ^ 3 + 44 * X ^ 4) := by ring
      _ = 0 := by rw [h101, zero_mul]
  let AT : (ZMod 101)[X] := 100 + 29 * X + 87 * X ^ 2 + 38 * X ^ 3 + 45 * X ^ 4
  let BT : (ZMod 101)[X] := 48 + 25 * X + 67 * X ^ 2
  let aT : (ZMod 101)[X] := 71 + 62 * X + 85 * X ^ 2 + 29 * X ^ 3 + 37 * X ^ 4
  let c1T : (ZMod 101)[X] :=
    64 + 33 * X + 71 * X ^ 2 + 37 * X ^ 3 + 83 * X ^ 4 + 9 * X ^ 5 + 20 * X ^ 6
  let dT : (ZMod 101)[X] := 72 + 88 * X + 50 * X ^ 2
  let eT : (ZMod 101)[X] :=
    13 + 70 * X + 23 * X ^ 2 + 67 * X ^ 3 + 46 * X ^ 4 + 89 * X ^ 5 +
      20 * X ^ 6 + 3 * X ^ 7 + 30 * X ^ 8
  have hα2 : ((-(34 : ZMod 101) * 13) ^ 2) = 30 := by decide
  have hβ2 : (((3 : ZMod 101) * 13) ^ 2) = 6 := by decide
  have h2αβ : (2 * (-(34 : ZMod 101) * 13) * (3 * 13)) = 66 := by decide
  have h3a3 : (3 * (4 * (-13 : ZMod 101))) = 46 := by decide
  have h9a3 : (9 * (4 * (-13 : ZMod 101))) = 37 := by decide
  have h27a3_2 : (27 * (4 * (-13 : ZMod 101)) ^ 2) = 86 := by decide
  have h4ε : (4 * (13 : ZMod 101)) = 52 := by decide
  have haT : (30 : (ZMod 101)[X]) * AT = aT := by
    apply sub_eq_zero.mp
    calc
      (30 : (ZMod 101)[X]) * AT - aT =
          101 * (29 + 8 * X + 25 * X ^ 2 + 11 * X ^ 3 + 13 * X ^ 4) := by
        dsimp [AT, aT]; ring
      _ = 0 := by rw [h101, zero_mul]
  have hc1T : (66 : (ZMod 101)[X]) * (AT * BT) - 4 * X * AT - 8 * X ^ 3 = c1T := by
    apply sub_eq_zero.mp
    calc
      (66 : (ZMod 101)[X]) * (AT * BT) - 4 * X * AT - 8 * X ^ 3 - c1T =
          101 * (3136 + 2539 * X + 7579 * X ^ 2 + 3879 * X ^ 3 +
            5839 * X ^ 4 + 2397 * X ^ 5 + 1970 * X ^ 6) := by
        dsimp [AT, BT, c1T]; ring
      _ = 0 := by rw [h101, zero_mul]
  have hdT : (52 : (ZMod 101)[X]) * BT = dT := by
    apply sub_eq_zero.mp
    calc
      (52 : (ZMod 101)[X]) * BT - dT = 101 * (24 + 12 * X + 34 * X ^ 2) := by
        dsimp [BT, dT]; ring
      _ = 0 := by rw [h101, zero_mul]
  have heT : (6 : (ZMod 101)[X]) * (AT * BT ^ 2) = eT := by
    apply sub_eq_zero.mp
    calc
      (6 : (ZMod 101)[X]) * (AT * BT ^ 2) - eT =
          101 * (13687 + 18226 * X + 57965 * X ^ 2 + 49663 * X ^ 3 +
            80488 * X ^ 4 + 47393 * X ^ 5 + 49628 * X ^ 6 +
            19089 * X ^ 7 + 12000 * X ^ 8) := by
        dsimp [AT, BT, eT]; ring
      _ = 0 := by rw [h101, zero_mul]
  constructor
  · unfold knotBarQuarticI
    dsimp only
    rw [hAT, hBT, zmod101_inv_three, zmod101_inv_dQ, hα2, hβ2, h2αβ, h3a3, h4ε]
    simp only [C_ofNat]
    change 12 * ((30 : (ZMod 101)[X]) * AT) * ((6 : (ZMod 101)[X]) * (AT * BT ^ 2)) -
      46 * (X ^ 5 * ((52 : (ZMod 101)[X]) * BT)) +
      ((66 : (ZMod 101)[X]) * (AT * BT) - 4 * X * AT - 8 * X ^ 3) ^ 2 =
      knotBarSpecIMod101
    rw [haT, heT, hdT, hc1T]
    apply sub_eq_zero.mp
    calc
      12 * aT * eT - 46 * (X ^ 5 * dT) + c1T ^ 2 - knotBarSpecIMod101 =
          101 * (150 + 728 * X + 941 * X ^ 2 + 1579 * X ^ 3 + 1591 * X ^ 4 +
            2238 * X ^ 5 + 1742 * X ^ 6 + 1588 * X ^ 7 + 1088 * X ^ 8 +
            740 * X ^ 9 + 434 * X ^ 10 + 120 * X ^ 11 + 135 * X ^ 12) := by
        dsimp [aT, eT, dT, c1T, knotBarSpecIMod101]; ring
      _ = 0 := by rw [h101, zero_mul]
  · unfold knotBarQuarticJ4
    dsimp only
    rw [hAT, hBT, zmod101_inv_three, zmod101_inv_dQ, hα2, hβ2, h2αβ, h9a3, h27a3_2, h4ε]
    simp only [C_ofNat]
    change 72 * ((30 : (ZMod 101)[X]) * AT) *
        ((66 : (ZMod 101)[X]) * (AT * BT) - 4 * X * AT - 8 * X ^ 3) *
        ((6 : (ZMod 101)[X]) * (AT * BT ^ 2)) +
      37 * (X ^ 5 * ((66 : (ZMod 101)[X]) * (AT * BT) - 4 * X * AT - 8 * X ^ 3) *
        ((52 : (ZMod 101)[X]) * BT)) -
      27 * X ^ 5 * ((30 : (ZMod 101)[X]) * AT) * ((52 : (ZMod 101)[X]) * BT) ^ 2 -
      86 * (X ^ 5 * ((6 : (ZMod 101)[X]) * (AT * BT ^ 2))) -
      2 * ((66 : (ZMod 101)[X]) * (AT * BT) - 4 * X * AT - 8 * X ^ 3) ^ 3 =
      knotBarSpecJ4Mod101
    rw [haT, heT, hdT, hc1T]
    apply sub_eq_zero.mp
    calc
      72 * aT * c1T * eT + 37 * (X ^ 5 * c1T * dT) -
        27 * X ^ 5 * aT * dT ^ 2 - 86 * (X ^ 5 * eT) - 2 * c1T ^ 3 -
        knotBarSpecJ4Mod101 =
          101 * (36919 + 277206 * X + 484104 * X ^ 2 + 1026421 * X ^ 3 +
            1348545 * X ^ 4 + 2122017 * X ^ 5 + 2045851 * X ^ 6 +
            2327008 * X ^ 7 + 1908396 * X ^ 8 + 2065570 * X ^ 9 +
            1603888 * X ^ 10 + 1444298 * X ^ 11 + 1032023 * X ^ 12 +
            717471 * X ^ 13 + 427545 * X ^ 14 + 191692 * X ^ 15 +
            118049 * X ^ 16 + 20894 * X ^ 17 + 15667 * X ^ 18) := by
        dsimp [aT, eT, dT, c1T, knotBarSpecJ4Mod101]; ring
      _ = 0 := by rw [h101, zero_mul]

/-- **Knot-Bar Quartic Invariant Degree, Coprimality, and Discriminant Theorem
(`X-param.tex`, Proposition 3.2)**:
At the specialization `(q, Q, h, H') = (2, 3, 1, 2)` over `GF(101) = ZMod 101`, the cleared binary
quartic invariants `i(T)` and `j₄(T)` satisfy:
1. `i(T).natDegree = 12` (attaining the `≤ 12` bound),
2. `j₄(T).natDegree = 18` (attaining the `≤ 18` bound),
3. `IsCoprime i(T) j₄(T)` in `(ZMod 101)[X]`, and
4. `4 * i(T) ^ 3 - j₄(T) ^ 2 ≠ 0` (generic fibre is a smooth genus-1 curve with degree-`36`
   `j`-invariant). -/
theorem knot_bar_quartic_invariants_coprime_mod101 :
    let i_poly := knotBarQuarticI (2 : ZMod 101) 3 1 2
    let j4_poly := knotBarQuarticJ4 (2 : ZMod 101) 3 1 2
    i_poly.natDegree = 12 ∧
      j4_poly.natDegree = 18 ∧
      IsCoprime i_poly j4_poly ∧
      4 * i_poly ^ 3 - j4_poly ^ 2 ≠ 0 := by
  obtain ⟨hi_eq, hj4_eq⟩ := knotBarQuartic_spec_eq_mod101
  dsimp only
  rw [hi_eq, hj4_eq]
  have hdeg_i : knotBarSpecIMod101.natDegree = 12 := by
    apply le_antisymm
    · unfold knotBarSpecIMod101
      compute_degree!
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      have hc12 : knotBarSpecIMod101.coeff 12 = (85 : ZMod 101) := by
        simp [knotBarSpecIMod101, Polynomial.coeff_X_pow, Polynomial.coeff_X]
      rw [hc12]
      decide
  have hdeg_j4 : knotBarSpecJ4Mod101.natDegree = 18 := by
    apply le_antisymm
    · unfold knotBarSpecJ4Mod101
      compute_degree!
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      have hc18 : knotBarSpecJ4Mod101.coeff 18 = (33 : ZMod 101) := by
        simp [knotBarSpecJ4Mod101, Polynomial.coeff_X_pow, Polynomial.coeff_X]
      rw [hc18]
      decide
  have hcop : IsCoprime knotBarSpecIMod101 knotBarSpecJ4Mod101 := by
    let u : (ZMod 101)[X] :=
      6 + 83 * X + 45 * X ^ 2 + 50 * X ^ 3 + 59 * X ^ 4 + 56 * X ^ 5 + 62 * X ^ 6 +
        50 * X ^ 7 + 18 * X ^ 8 + 15 * X ^ 9 + 84 * X ^ 10 + 83 * X ^ 11 +
        69 * X ^ 12 + 88 * X ^ 13 + 88 * X ^ 14 + 2 * X ^ 15 + 63 * X ^ 17
    let v : (ZMod 101)[X] :=
      77 + 95 * X + 68 * X ^ 2 + 89 * X ^ 3 + 52 * X ^ 4 + 50 * X ^ 5 + 71 * X ^ 6 +
        31 * X ^ 7 + 89 * X ^ 8 + 36 * X ^ 9 + 39 * X ^ 10 + 3 * X ^ 11
    refine ⟨u, v, ?_⟩
    have h101 := poly_101_eq_zero
    apply sub_eq_zero.mp
    calc
      u * knotBarSpecIMod101 + v * knotBarSpecJ4Mod101 - 1 =
          101 * (60 + 123 * X + 112 * X ^ 2 + 220 * X ^ 3 + 281 * X ^ 4 + 349 * X ^ 5 +
            430 * X ^ 6 + 445 * X ^ 7 + 551 * X ^ 8 + 635 * X ^ 9 + 615 * X ^ 10 +
            701 * X ^ 11 + 705 * X ^ 12 + 788 * X ^ 13 + 790 * X ^ 14 + 770 * X ^ 15 +
            751 * X ^ 16 + 677 * X ^ 17 + 587 * X ^ 18 + 606 * X ^ 19 + 551 * X ^ 20 +
            495 * X ^ 21 + 478 * X ^ 22 + 399 * X ^ 23 + 299 * X ^ 24 + 233 * X ^ 25 +
            194 * X ^ 26 + 82 * X ^ 27 + 21 * X ^ 28 + 54 * X ^ 29) := by
        dsimp [u, v, knotBarSpecIMod101, knotBarSpecJ4Mod101]; ring
      _ = 0 := by rw [h101, zero_mul]
  have hdisc : 4 * knotBarSpecIMod101 ^ 3 - knotBarSpecJ4Mod101 ^ 2 ≠ 0 := by
    intro h0
    have hdvd : knotBarSpecIMod101 ∣ knotBarSpecJ4Mod101 ^ 2 :=
      ⟨4 * knotBarSpecIMod101 ^ 2, by linear_combination -h0⟩
    have hunit : IsUnit knotBarSpecIMod101 :=
      (hcop.pow_right).isUnit_of_dvd' dvd_rfl hdvd
    have hdeg0 : knotBarSpecIMod101.natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [hdeg_i] at hdeg0
    exact absurd hdeg0 (by decide)
  exact ⟨hdeg_i, hdeg_j4, hcop, hdisc⟩

end KnotBarQuartic

end TruthMines.SmoothPoincare4D
