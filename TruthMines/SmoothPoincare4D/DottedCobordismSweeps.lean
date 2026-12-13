/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication
import TruthMines.SmoothPoincare4D.FrickeMatchingRigidity
import TruthMines.SmoothPoincare4D.GlobalMatchingElimination

/-!
# Dotted `gl₂` Cobordism Relations, Sweep Trace Algebra, Total Residues, and Laurent Pole Rescaling

Formalizes Pillar V of the `TruthMines.SmoothPoincare4D` verification and gap-audit campaign on the
categorified `gl₂` skein lasagna sweep machinery underlying both December 2026 manuscripts
(OpenAI's `F-sweep.tex` Section 4 and `F-local.tex` Section 1, December 4, 2026; Qiuyu Ren's
*Exotic four-spheres via Khovanov's skein lasagna theory*, Section 8, December 10, 2026):

1. **Deformed Dotted `gl₂` Frobenius Algebra, Neck-Cutting, and 3-Strand Crossing Alternator**:
   * Models the universal Bar-Natan / Lee dotted circle Frobenius algebra `R[X] / (X² - h X - t)` on
     `QuadExt R h t` (`QuadExt.gen` = dot operator `X`), proving the sphere evaluation rules
     `eval(S²) = 0`, `eval(S²•) = 1`, `eval(S²••) = h`, `eval(S²•••) = h² + t`, the Bar-Natan
     dotted cylinder neck-cutting decomposition `dotted_neck_cutting_identity`, the genus-1 torus
     evaluation `eval(T²) = 2`, `eval(T²•) = h`, `eval(T²••) = h² + 2 t`, and the Frobenius handle
     discriminant `handleElement² = h² + 4 t`.
   * Proves in an arbitrary (non-commutative) ring `E` that any two Temperley–Lieb turnback
     operators `e₁, e₂ ∈ E` (`eᵢ² = 2 eᵢ`, `e₁ e₂ e₁ = e₁`, `e₂ e₁ e₂ = e₂`) yield involutive braid
     crossings `sᵢ = 1 - eᵢ` (`sᵢ² = 1`, `s₁ s₂ s₁ = s₂ s₁ s₂`) whose 6-term `S₃` Young
     antisymmetrizer vanishes identically:
     `1 - s₁ - s₂ - s₁ s₂ s₁ + s₁ s₂ + s₂ s₁ = 0` (`tl3_six_term_crossing_alternator_eq_zero`).

2. **From the 6-Term Sweep Trace Algebra to Cyclic Invariance, Multiplicative Determinants, and
   `PGL₂` Fricke Eq. (9)**:
   * Defines `SweepTraceAlgebra G A` over an arbitrary group `G` and commutative ring `A` with `2`
     invertible (`T(1) = 2` and the 6-term trace law of `F-sweep.tex` Theorem `eval:sweeps`), and
     proves that cyclic invariance `T(u v) = T(v u)` follows **algebraically** from the left-unit
     specialization `u = 1` of the 6-term law (`trace_comm_of_six_term`), contrasting this with the
     right-unit specialization `w = 1` which collapses identically to `0 = 0`
     (`six_term_at_right_one_vanishes`).
   * Proves the intrinsic sweep determinant `d(b) := (T(b)² - T(b²)) / 2` satisfies `d(1) = 1`,
     `T(a b²) = T(b) T(a b) - d(b) T(a)`, `T(x b) = T(x) T(b) - d(b) T(x b⁻¹)`,
     `d(b) T(b⁻¹) = T(b)`, **exact multiplicativity `d(a b) = d(a) d(b)`** (`det_mul`, hence
     `d(b) d(b⁻¹) = 1`), and proves **without any matrix representation or field division** that
     the paired sweep operator `P(g) := T(g) T(g⁻¹) = d(g⁻¹) T(g)²` satisfies the `PGL₂` Fricke
     matching equation `FrickeEq9 (P a) (P b) (P [a, b]) (P (a b))` (`paired_commutator_frickeEq9`).

3. **Monic Total Residue Calculus and Hankel Moment Principal-Part Uniqueness**:
   * Defines the algebraic total residue `totalResidue D a F := (F %ₘ D^a).coeff (a · deg D - 1)`
     for any monic denominator `D ∈ R[X]` of positive degree (`F-sweep.tex`
     Lemma `eval:residue-pairing`).
   * Proves additivity, vanishing on regular multiples of `D^a`, **clearing-exponent invariance**
     `totalResidue D (a + k) (D^k · F) = totalResidue D a F` (`totalResidue_pow_add_mul_eq`), and
     **triangular Hankel moment uniqueness** (`principal_part_eq_of_totalResidue_mul_pow_eq`): over
     any commutative ring `R`, the principal part `F %ₘ D^a` is uniquely determined by the finite
     moment window `totalResidue D a (X^k · F)` for `0 ≤ k < a · deg D`.

4. **`HahnSeries ℤ` Newton-Slope Pole Rescaling and Two-Stage Global Laurent Pole Elimination**:
   * Formalizes coefficient pushforward `hahnMapRingHom : R⟦ℤ⟧ →+* S⟦ℤ⟧`, unit parameter rescaling
     `rescaleLaurentRingHom ϖ : K⟦ℤ⟧ →+* K⟦ℤ⟧` (`u ↦ ϖ s`), rational Newton-slope selection
     `exists_newton_slope_minimizer`, and the injective inverse-polynomial embedding
     `invPolyToLaurent : R[X] →+* R⟦ℤ⟧` (`X ↦ s⁻¹`) together with its exact characterization of
     all formal Laurent series with vanishing positive-order tail (`exists_unique_invPoly_of_no_pos`).
   * Combines these with Pillar IV's `global_four_polygon_sweep_family_constant` to prove the
     end-to-end two-stage Laurent pole-elimination theorem
     `global_four_polygon_rescaled_laurent_no_poles` (Ren Lemma 8.6): after Newton-slope rescaling
     into a valuation ring `(𝒪, π : 𝒪 →+* L)` whose constant-term reduction evaluates to an
     `F`-algebraically independent global 4-polygon pin, every negative-order pole coefficient of
     all four polygon sweeps and both paired bar products reduces to `0` in `L`.
-/

open scoped Polynomial

noncomputable section

namespace TruthMines.SmoothPoincare4D

/-! ## Section 1: Deformed Dotted `gl₂` Frobenius Algebra, Neck-Cutting, and 3-Strand Alternator -/

section DottedCobordismAlgebra

/-- Sphere evaluation counit `ε : R[X] / (X² - h X - t) →ₗ[R] R` in the universal deformed
Bar-Natan / Lee dotted Frobenius algebra `QuadExt R h t` (`ε(1) = 0`, `ε(X) = 1`). -/
def sphereEval {R : Type*} [CommRing R] {h t : R} : QuadExt R h t →ₗ[R] R where
  toFun x := x.im
  map_add' _ _ := rfl
  map_smul' _ _ := by simp

@[simp]
theorem sphereEval_apply {R : Type*} [CommRing R] {h t : R} (x : QuadExt R h t) :
    sphereEval x = x.im :=
  rfl

/-- Undotted 2-sphere relation: `eval(S²) = 0`. -/
theorem undotted_sphere_eval_eq_zero {R : Type*} [CommRing R] (h t : R) :
    sphereEval (1 : QuadExt R h t) = 0 :=
  rfl

/-- Single-dotted 2-sphere relation: `eval(S²•) = 1`. -/
theorem single_dotted_sphere_eval_eq_one {R : Type*} [CommRing R] (h t : R) :
    sphereEval (QuadExt.gen : QuadExt R h t) = 1 :=
  rfl

/-- Double-dotted 2-sphere relation: `eval(S²••) = h` (vanishing in pure Khovanov `h = 0`). -/
theorem double_dotted_sphere_eval_eq_h {R : Type*} [CommRing R] (h t : R) :
    sphereEval ((QuadExt.gen : QuadExt R h t) ^ 2) = h := by
  simp [sq]

/-- Triple-dotted 2-sphere relation: `eval(S²•••) = h² + t` (`= 1` in Lee theory `h = 0, t = 1`). -/
theorem triple_dotted_sphere_eval_eq {R : Type*} [CommRing R] (h t : R) :
    sphereEval ((QuadExt.gen : QuadExt R h t) ^ 3) = h ^ 2 + t := by
  simp only [pow_succ, pow_zero, one_mul, sphereEval_apply, QuadExt.mul_re, QuadExt.mul_im,
    QuadExt.gen_re, QuadExt.gen_im]
  ring

/-- **Bar-Natan / Lee Dotted Cylinder Neck-Cutting Identity**:
every element `x ∈ R[X] / (X² - h X - t)` decomposes along the dual Frobenius basis
`{(1, X - h), (X, 1)}` as `x = ε(x · X) · 1 + ε(x) · (X - h)`. -/
theorem dotted_neck_cutting_identity {R : Type*} [CommRing R] {h t : R}
    (x : QuadExt R h t) :
    x = QuadExt.ofBase (sphereEval (x * QuadExt.gen)) * 1 +
      QuadExt.ofBase (sphereEval x) * (QuadExt.gen - QuadExt.ofBase h) := by
  ext
  · simp; ring
  · simp

/-- The genus-1 handle element `2 X - h ∈ R[X] / (X² - h X - t)` obtained by contracting the
neck-cutting coproduct `1 ⊗ (X - h) + X ⊗ 1` under multiplication. -/
def handleElement {R : Type*} [CommRing R] (h t : R) : QuadExt R h t :=
  2 * QuadExt.gen - QuadExt.ofBase h

/-- **Frobenius Handle Discriminant Identity**:
`(2 X - h)² = h² + 4 t` in `R[X] / (X² - h X - t)`, showing semisimplicity precisely when the
quadratic discriminant `h² + 4 t` is invertible (e.g. `4 t = 4` in Lee theory `h = 0, t = 1`). -/
theorem handleElement_sq_eq_discriminant {R : Type*} [CommRing R] (h t : R) :
    (handleElement h t) ^ 2 = QuadExt.ofBase (h ^ 2 + 4 * t) := by
  have h2 : (2 : QuadExt R h t) = QuadExt.ofBase 2 := (map_ofNat QuadExt.ofBase 2).symm
  unfold handleElement
  rw [h2, sq]
  ext
  · simp only [QuadExt.mul_re, QuadExt.mul_im, QuadExt.sub_re, QuadExt.sub_im,
      QuadExt.ofBase_re, QuadExt.ofBase_im, QuadExt.gen_re, QuadExt.gen_im]
    ring
  · simp only [QuadExt.mul_re, QuadExt.mul_im, QuadExt.sub_re, QuadExt.sub_im,
      QuadExt.ofBase_re, QuadExt.ofBase_im, QuadExt.gen_re, QuadExt.gen_im]
    ring

/-- Genus-1 torus evaluation `eval(T² with x) := ε(x · (2 X - h))` derived via neck-cutting. -/
def torusEval {R : Type*} [CommRing R] {h t : R} : QuadExt R h t →ₗ[R] R where
  toFun x := sphereEval (x * handleElement h t)
  map_add' x y := by simp [add_mul]
  map_smul' r x := by simp

/-- Undotted genus-1 torus relation: `eval(T²) = 2`. -/
theorem undotted_torus_eval_eq_two {R : Type*} [CommRing R] (h t : R) :
    torusEval (1 : QuadExt R h t) = 2 := by
  have h2 : (2 : QuadExt R h t) = QuadExt.ofBase 2 := (map_ofNat QuadExt.ofBase 2).symm
  change sphereEval ((1 : QuadExt R h t) * handleElement h t) = 2
  rw [one_mul, handleElement, h2]
  simp only [sphereEval_apply, QuadExt.sub_im, QuadExt.mul_im, QuadExt.ofBase_re,
    QuadExt.ofBase_im, QuadExt.gen_re, QuadExt.gen_im]
  ring

/-- Single-dotted genus-1 torus relation: `eval(T²•) = h` (`= 0` in pure Khovanov `h = 0`). -/
theorem single_dotted_torus_eval_eq_h {R : Type*} [CommRing R] (h t : R) :
    torusEval (QuadExt.gen : QuadExt R h t) = h := by
  have h2 : (2 : QuadExt R h t) = QuadExt.ofBase 2 := (map_ofNat QuadExt.ofBase 2).symm
  simp only [torusEval, LinearMap.coe_mk, AddHom.coe_mk, handleElement, h2, sphereEval_apply,
    QuadExt.mul_im, QuadExt.sub_re, QuadExt.sub_im, QuadExt.mul_re, QuadExt.ofBase_re,
    QuadExt.ofBase_im, QuadExt.gen_re, QuadExt.gen_im]
  ring

/-- Double-dotted genus-1 torus relation: `eval(T²••) = h² + 2 t` (`= 2` in Lee `h = 0, t = 1`). -/
theorem double_dotted_torus_eval_eq {R : Type*} [CommRing R] (h t : R) :
    torusEval ((QuadExt.gen : QuadExt R h t) ^ 2) = h ^ 2 + 2 * t := by
  have h2 : (2 : QuadExt R h t) = QuadExt.ofBase 2 := (map_ofNat QuadExt.ofBase 2).symm
  simp only [torusEval, LinearMap.coe_mk, AddHom.coe_mk, handleElement, h2, sq, sphereEval_apply,
    QuadExt.mul_re, QuadExt.mul_im, QuadExt.sub_re, QuadExt.sub_im, QuadExt.ofBase_re,
    QuadExt.ofBase_im, QuadExt.gen_re, QuadExt.gen_im]
  ring

/-- In any non-commutative ring `E`, a Temperley–Lieb turnback `e` with circle value `2`
(`e² = e + e`) gives an involutive bidegree-`(0, 0)` crossing `s = 1 - e` (`s² = 1`). -/
theorem tl_crossing_involution {E : Type*} [Ring E] {e : E} (he : e * e = e + e) :
    (1 - e) * (1 - e) = 1 := by
  calc
    (1 - e) * (1 - e) = 1 - e - e + e * e := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, sub_sub_eq_add_sub]
      abel
    _ = 1 - e - e + (e + e) := by rw [he]
    _ = 1 := by abel

/-- In any non-commutative ring `E`, Temperley–Lieb turnbacks `e₁, e₂` satisfying `eᵢ² = eᵢ + eᵢ`,
`e₁ e₂ e₁ = e₁`, and `e₂ e₁ e₂ = e₂` yield crossings `sᵢ = 1 - eᵢ` obeying the 3-strand braid
relation `s₁ s₂ s₁ = s₂ s₁ s₂` (both equal to `1 - e₁ - e₂ + e₁ e₂ + e₂ e₁`). -/
theorem tl3_braid_relation {E : Type*} [Ring E] {e₁ e₂ : E}
    (he₁ : e₁ * e₁ = e₁ + e₁) (he₂ : e₂ * e₂ = e₂ + e₂)
    (h121 : e₁ * e₂ * e₁ = e₁) (h212 : e₂ * e₁ * e₂ = e₂) :
    (1 - e₁) * (1 - e₂) * (1 - e₁) = (1 - e₂) * (1 - e₁) * (1 - e₂) := by
  have hl : (1 - e₁) * (1 - e₂) * (1 - e₁) = 1 - e₁ - e₂ + e₁ * e₂ + e₂ * e₁ := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    rw [he₁, h121]
    abel
  have hr : (1 - e₂) * (1 - e₁) * (1 - e₂) = 1 - e₁ - e₂ + e₁ * e₂ + e₂ * e₁ := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    rw [he₂, h212]
    abel
  exact hl.trans hr.symm

/-- **3-Strand `gl₂` Crossing Alternator Vanishing (`F-sweep.tex` Theorem `eval:sweeps`)**:
in any non-commutative ring `E`, the `S₃` Young antisymmetrizer built from Temperley–Lieb
crossings `s₁ = 1 - e₁` and `s₂ = 1 - e₂` vanishes identically:
`1 - s₁ - s₂ - s₁ s₂ s₁ + s₁ s₂ + s₂ s₁ = 0`. Closing three strands decorated by sweeps `(g, h, j)`
against this identity yields the 6-term `gl₂` sweep trace equation. -/
theorem tl3_six_term_crossing_alternator_eq_zero {E : Type*} [Ring E] {e₁ e₂ : E}
    (he₁ : e₁ * e₁ = e₁ + e₁) (h121 : e₁ * e₂ * e₁ = e₁) :
    let s₁ := 1 - e₁
    let s₂ := 1 - e₂
    1 - s₁ - s₂ - s₁ * s₂ * s₁ + s₁ * s₂ + s₂ * s₁ = 0 := by
  dsimp only
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  rw [he₁, h121]
  abel

end DottedCobordismAlgebra

/-! ## Section 2: From the 6-Term Sweep Trace Algebra to Multiplicative Determinants & Eq. (9) -/

section SweepTraceToFricke

/-- **Abstract `gl₂` Sweep Trace Algebra (`F-sweep.tex` Theorem `eval:sweeps`, `F-local.tex` §1.3)**:
a trace functional `T : G → A` on a group `G` valued in a commutative ring `A` with an inverse
`half` of `2`, satisfying `T(1) = 2` and the 6-term `gl₂` crossing-alternator trace identity
(from which cyclic invariance `T(u v) = T(v u)` is derived algebraically at `u = 1`). -/
structure SweepTraceAlgebra (G : Type*) [Group G] (A : Type*) [CommRing A] where
  T : G → A
  half : A
  two_mul_half : (2 : A) * half = 1
  trace_one : T 1 = 2
  six_term : ∀ u v w : G,
    T u * T v * T w - T u * T (v * w) - T v * T (w * u) - T w * T (u * v) +
      T (u * v * w) + T (u * w * v) = 0

/-- **Slot Asymmetry of Unit Specializations in the 6-Term Law**:
specializing the 6-term expression at the **right** slot `w = 1` with `T(1) = 2` collapses
identically to `0 = 0` for *any* function `T : G → A` with `T(1) = 2`. -/
theorem six_term_at_right_one_vanishes {G A : Type*} [Group G] [CommRing A]
    (T : G → A) (h1 : T 1 = 2) (u v : G) :
    T u * T v * T 1 - T u * T (v * 1) - T v * T (1 * u) - T 1 * T (u * v) +
      T (u * v * 1) + T (u * 1 * v) = 0 := by
  simp only [mul_one, one_mul, h1]
  ring

/-- **Algebraic Derivation of Cyclic Trace Invariance from the Left-Unit 6-Term Law**:
specializing the 6-term expression at the **left** slot `u = 1` with `T(1) = 2` yields
`T(u v) = T(v u)` over *any* commutative ring `A` (even without inverting `2`). -/
theorem trace_comm_of_six_term {G A : Type*} [Group G] [CommRing A]
    (T : G → A) (h1 : T 1 = 2)
    (h6 : ∀ u v w : G,
      T u * T v * T w - T u * T (v * w) - T v * T (w * u) - T w * T (u * v) +
        T (u * v * w) + T (u * w * v) = 0)
    (u v : G) :
    T (u * v) = T (v * u) := by
  have h := h6 1 v u
  simp only [one_mul, mul_one, h1] at h
  linear_combination h

namespace SweepTraceAlgebra

variable {G A : Type*} [Group G] [CommRing A] (S : SweepTraceAlgebra G A)

/-- Cyclic trace invariance `T(u v) = T(v u)`, proved as a theorem from `six_term` at `(1, v, u)`
and `trace_one`. -/
theorem trace_comm (u v : G) : S.T (u * v) = S.T (v * u) :=
  trace_comm_of_six_term S.T S.trace_one S.six_term u v

/-- Intrinsic sweep determinant `d(b) := (T(b)² - T(b²)) / 2` (`F-sweep.tex` Section 4.3). -/
def det (b : G) : A :=
  S.half * (S.T b ^ 2 - S.T (b * b))

/-- Paired sweep operator value `P(g) := T(g) · T(g⁻¹)` (`F-sweep.tex` Section 4.4 / Ren §8). -/
def paired (g : G) : A :=
  S.T g * S.T g⁻¹

theorem two_mul_det (b : G) : (2 : A) * S.det b = S.T b ^ 2 - S.T (b * b) := by
  unfold det
  rw [← mul_assoc, S.two_mul_half, one_mul]

theorem eq_of_two_mul_eq (S : SweepTraceAlgebra G A) {x y : A}
    (h : (2 : A) * x = (2 : A) * y) : x = y := by
  calc
    x = ((2 : A) * S.half) * x := by rw [S.two_mul_half, one_mul]
    _ = S.half * ((2 : A) * x) := by ring
    _ = S.half * ((2 : A) * y) := by rw [h]
    _ = ((2 : A) * S.half) * y := by ring
    _ = y := by rw [S.two_mul_half, one_mul]

theorem det_one : S.det 1 = 1 := by
  apply S.eq_of_two_mul_eq
  rw [S.two_mul_det, mul_one, S.trace_one]
  ring

/-- Cayley–Hamilton trace shift `T(a b²) = T(b) T(a b) - d(b) T(a)`. -/
theorem trace_mul_sq (a b : G) :
    S.T (a * (b * b)) = S.T b * S.T (a * b) - S.det b * S.T a := by
  apply S.eq_of_two_mul_eq
  have h6 := S.six_term a b b
  rw [S.trace_comm b a, mul_assoc a b b] at h6
  have hd := S.two_mul_det b
  linear_combination h6 + S.T a * hd

/-- Fundamental `GL₂`-type trace identity `T(x b) = T(x) T(b) - d(b) T(x b⁻¹)`. -/
theorem trace_fundamental (x b : G) :
    S.T (x * b) = S.T x * S.T b - S.det b * S.T (x * b⁻¹) := by
  have h := S.trace_mul_sq (x * b⁻¹) b
  have hg1 : x * b⁻¹ * (b * b) = x * b := by group
  have hg2 : x * b⁻¹ * b = x := by group
  rw [hg1, hg2] at h
  linear_combination h

/-- Inverse-trace duality `d(b) · T(b⁻¹) = T(b)`. -/
theorem det_mul_trace_inv (b : G) : S.det b * S.T b⁻¹ = S.T b := by
  have h := S.trace_fundamental 1 b
  rw [one_mul, one_mul, S.trace_one] at h
  linear_combination h

/-- **Exact Multiplicativity of the Sweep Determinant (`F-sweep.tex` Section 4.3)**:
`d(a b) = d(a) · d(b)` for all `a, b ∈ G`, proved purely from the 6-term trace law at `(a, b, a b)`
and `trace_mul_sq`. -/
theorem det_mul (a b : G) : S.det (a * b) = S.det a * S.det b := by
  apply S.eq_of_two_mul_eq
  have h6 := S.six_term a b (a * b)
  have ht2 : S.T (b * (a * b)) = S.T b * S.T (a * b) - S.det b * S.T a := by
    rw [S.trace_comm b (a * b), mul_assoc a b b]
    exact S.trace_mul_sq a b
  have ht3 : S.T (a * b * a) = S.T a * S.T (a * b) - S.det a * S.T b := by
    rw [S.trace_comm (a * b) a, ← mul_assoc a a b, S.trace_comm (a * a) b, S.trace_mul_sq b a,
      S.trace_comm b a]
  have ht5 : S.T (a * b * (a * b)) = S.T (a * b) ^ 2 - 2 * S.det (a * b) := by
    have hd := S.two_mul_det (a * b)
    linear_combination hd
  have ht6 : S.T (a * (a * b) * b) =
      S.T b * (S.T a * S.T (a * b) - S.det a * S.T b) -
        S.det b * (S.T a ^ 2 - 2 * S.det a) := by
    have hg : a * (a * b) * b = (a * a) * (b * b) := by group
    rw [hg, S.trace_mul_sq (a * a) b]
    have haab : S.T (a * a * b) = S.T a * S.T (a * b) - S.det a * S.T b := by
      rw [S.trace_comm (a * a) b, S.trace_mul_sq b a, S.trace_comm b a]
    have haa : S.T (a * a) = S.T a ^ 2 - 2 * S.det a := by
      have hd := S.two_mul_det a
      linear_combination hd
    rw [haab, haa]
  rw [ht2, ht3, ht5, ht6] at h6
  linear_combination -h6

theorem det_mul_inv (b : G) : S.det b * S.det b⁻¹ = 1 := by
  rw [← S.det_mul, mul_inv_cancel, S.det_one]

theorem trace_inv_eq (b : G) : S.T b⁻¹ = S.det b⁻¹ * S.T b := by
  calc
    S.T b⁻¹ = (S.det b⁻¹ * S.det b) * S.T b⁻¹ := by
      rw [mul_comm (S.det b⁻¹), S.det_mul_inv, one_mul]
    _ = S.det b⁻¹ * (S.det b * S.T b⁻¹) := by ring
    _ = S.det b⁻¹ * S.T b := by rw [S.det_mul_trace_inv]

theorem paired_eq_det_inv_mul_sq (g : G) : S.paired g = S.det g⁻¹ * S.T g ^ 2 := by
  unfold paired
  rw [S.trace_inv_eq]
  ring

theorem paired_inv (g : G) : S.paired g⁻¹ = S.paired g := by
  unfold paired
  rw [inv_inv, mul_comm]

/-- Explicit commutator trace formula in any `SweepTraceAlgebra`:
`T(a b a⁻¹ b⁻¹) = P(a) + P(b) + P(a b) - d(a⁻¹) d(b⁻¹) T(a) T(b) T(a b) - 2`. -/
theorem trace_commutator_eq (a b : G) :
    S.T (a * b * a⁻¹ * b⁻¹) =
      S.paired a + S.paired b + S.paired (a * b) -
        S.det a⁻¹ * S.det b⁻¹ * S.T a * S.T b * S.T (a * b) - 2 := by
  have hstep1 := S.trace_fundamental (a * b * a⁻¹) b⁻¹
  rw [inv_inv] at hstep1
  have haba_inv : S.T (a * b * a⁻¹) = S.T b := by
    rw [S.trace_comm (a * b) a⁻¹]
    have hg : a⁻¹ * (a * b) = b := by group
    rw [hg]
  have habab : S.T (a * b * a⁻¹ * b) =
      S.det a⁻¹ * S.T a * S.T b * S.T (a * b) -
        S.det a⁻¹ * S.det b * S.T a ^ 2 -
        S.det a⁻¹ * S.T (a * b) ^ 2 + 2 * S.det b := by
    rw [S.trace_comm (a * b * a⁻¹) b]
    have hg1 : b * (a * b * a⁻¹) = (b * a * b) * a⁻¹ := by group
    rw [hg1, S.trace_fundamental (b * a * b) a⁻¹, inv_inv]
    have hbab : S.T (b * a * b) = S.T b * S.T (a * b) - S.det b * S.T a := by
      rw [mul_assoc b a b, S.trace_comm b (a * b), mul_assoc a b b]
      exact S.trace_mul_sq a b
    have hbaba : S.T (b * a * b * a) = S.T (a * b) ^ 2 - 2 * S.det a * S.det b := by
      have hg2 : b * a * b * a = b * (a * b * a) := by group
      rw [hg2, S.trace_comm b (a * b * a)]
      have hg3 : a * b * a * b = (a * b) * (a * b) := by group
      rw [hg3]
      have hd := S.two_mul_det (a * b)
      rw [S.det_mul a b] at hd
      linear_combination hd
    rw [hbab, hbaba, S.trace_inv_eq a]
    have hda : S.det a⁻¹ * S.det a = 1 := by
      rw [mul_comm, S.det_mul_inv]
    linear_combination 2 * S.det b * hda
  have hPa := S.paired_eq_det_inv_mul_sq a
  have hPb := S.paired_eq_det_inv_mul_sq b
  have hPab : S.paired (a * b) = S.det a⁻¹ * S.det b⁻¹ * S.T (a * b) ^ 2 := by
    rw [S.paired_eq_det_inv_mul_sq (a * b), mul_inv_rev, S.det_mul, mul_comm (S.det b⁻¹)]
  have hdb : S.det b⁻¹ * S.det b = 1 := by
    rw [mul_comm, S.det_mul_inv]
  rw [haba_inv, S.trace_inv_eq b, habab] at hstep1
  linear_combination hstep1 - hPa - hPb - hPab + (S.det a⁻¹ * S.T a ^ 2 - 2) * hdb

/-- **Universal Paired-Sweep `PGL₂` Fricke Theorem (`F-sweep.tex` §4.4, `F-local.tex` §1.3,
Ren Eq. (9))**:
in *every* `SweepTraceAlgebra G A` (over any group `G` and any commutative ring `A` with `2`
invertible, with zero matrix or field hypotheses), the paired sweep operators
`P(g) = T(g) · T(g⁻¹)` satisfy the `PGL₂` squared-trace Fricke relation
`FrickeEq9 (P a) (P b) (P [a, b]) (P (a b))`. -/
theorem paired_commutator_frickeEq9 (a b : G) :
    FrickeEq9 (S.paired a) (S.paired b) (S.paired (a * b * a⁻¹ * b⁻¹)) (S.paired (a * b)) := by
  have hdet_comm : S.det (a * b * a⁻¹ * b⁻¹)⁻¹ = 1 := by
    have h1 : S.det (a * b * a⁻¹ * b⁻¹) = 1 := by
      rw [S.det_mul, S.det_mul, S.det_mul]
      have ha : S.det a * S.det a⁻¹ = 1 := S.det_mul_inv a
      have hb : S.det b * S.det b⁻¹ = 1 := S.det_mul_inv b
      calc
        S.det a * S.det b * S.det a⁻¹ * S.det b⁻¹ =
            (S.det a * S.det a⁻¹) * (S.det b * S.det b⁻¹) := by ring
        _ = 1 := by rw [ha, hb, one_mul]
    have hinv := S.det_mul_inv (a * b * a⁻¹ * b⁻¹)
    rw [h1, one_mul] at hinv
    exact hinv
  have hPd : S.paired (a * b * a⁻¹ * b⁻¹) = S.T (a * b * a⁻¹ * b⁻¹) ^ 2 := by
    rw [S.paired_eq_det_inv_mul_sq, hdet_comm, one_mul]
  have hPa := S.paired_eq_det_inv_mul_sq a
  have hPb := S.paired_eq_det_inv_mul_sq b
  have hPab : S.paired (a * b) = S.det a⁻¹ * S.det b⁻¹ * S.T (a * b) ^ 2 := by
    rw [S.paired_eq_det_inv_mul_sq (a * b), mul_inv_rev, S.det_mul, mul_comm (S.det b⁻¹)]
  let z : A := S.det a⁻¹ * S.det b⁻¹ * S.T a * S.T b * S.T (a * b)
  have hz2 : z ^ 2 = S.paired a * S.paired b * S.paired (a * b) := by
    dsimp only [z]
    rw [hPa, hPb, hPab]
    ring
  have htc : S.T (a * b * a⁻¹ * b⁻¹) =
      (S.paired a + S.paired b + S.paired (a * b) - 2) - z := by
    dsimp only [z]
    linear_combination S.trace_commutator_eq a b
  unfold FrickeEq9
  dsimp only
  have hpoly :
      ((S.paired a + S.paired b + S.paired (a * b) - 2) ^ 2 + z ^ 2 -
        (S.paired a + S.paired b + S.paired (a * b) - 2 - z) ^ 2) ^ 2 =
      4 * (S.paired a + S.paired b + S.paired (a * b) - 2) ^ 2 * z ^ 2 := by
    ring
  rw [hPd, htc, ← hz2, hpoly, hz2]
  ring

end SweepTraceAlgebra

end SweepTraceToFricke

/-! ## Section 3: Monic Total Residue Calculus & Hankel Principal-Part Uniqueness -/

section TotalResiduePrincipalPart

/-- **Algebraic Total Residue Functional (`F-sweep.tex` Lemma `eval:residue-pairing`)**:
for a monic denominator `D ∈ R[X]` and exponent `a : ℕ`, the total residue of `F / D^a` is the
coefficient of degree `a · deg(D) - 1` in the monic remainder `F %ₘ D^a`. -/
def totalResidue {R : Type*} [CommRing R] (D : R[X]) (a : ℕ) (F : R[X]) : R :=
  (F %ₘ (D ^ a)).coeff (a * D.natDegree - 1)

private theorem degree_monic_pow {R : Type*} [CommRing R] [Nontrivial R]
    {D : R[X]} (hD : D.Monic) :
    ∀ a : ℕ, (D ^ a).degree = ((a * D.natDegree : ℕ) : WithBot ℕ)
  | 0 => by simp
  | a + 1 => by
      have ha_monic : (D ^ a).Monic := hD.pow a
      have hlc : D.leadingCoeff * (D ^ a).leadingCoeff ≠ 0 := by
        rw [hD.leadingCoeff, ha_monic.leadingCoeff, one_mul]
        exact one_ne_zero
      rw [pow_succ', Polynomial.degree_mul' hlc, degree_monic_pow hD a,
        Polynomial.degree_eq_natDegree hD.ne_zero, ← Nat.cast_add]
      congr 1
      ring

private theorem add_modByMonic_eq {R : Type*} [CommRing R] (p q : R[X]) {g : R[X]}
    (hg : g.Monic) :
    (p + q) %ₘ g = p %ₘ g + q %ₘ g := by
  nontriviality R
  exact (Polynomial.div_modByMonic_unique (p /ₘ g + q /ₘ g) (p %ₘ g + q %ₘ g) hg
    ⟨by linear_combination Polynomial.modByMonic_add_div p g + Polynomial.modByMonic_add_div q g,
      (Polynomial.degree_add_le _ _).trans_lt
        (max_lt (Polynomial.degree_modByMonic_lt p hg)
          (Polynomial.degree_modByMonic_lt q hg))⟩).2

private theorem sub_modByMonic_eq {R : Type*} [CommRing R] (p q : R[X]) {g : R[X]}
    (hg : g.Monic) :
    (p - q) %ₘ g = p %ₘ g - q %ₘ g := by
  nontriviality R
  exact (Polynomial.div_modByMonic_unique (p /ₘ g - q /ₘ g) (p %ₘ g - q %ₘ g) hg
    ⟨by linear_combination Polynomial.modByMonic_add_div p g - Polynomial.modByMonic_add_div q g,
      (Polynomial.degree_sub_le _ _).trans_lt
        (max_lt (Polynomial.degree_modByMonic_lt p hg)
          (Polynomial.degree_modByMonic_lt q hg))⟩).2

private theorem mul_modByMonic_eq {R : Type*} [CommRing R] (r p : R[X]) {g : R[X]}
    (hg : g.Monic) :
    (r * p) %ₘ g = (r * (p %ₘ g)) %ₘ g := by
  have hdvd : g ∣ (r * (p %ₘ g) - r * p) := by
    have h1 : r * (p %ₘ g) - r * p = r * (p %ₘ g - p) := by ring
    rw [h1]
    exact dvd_mul_of_dvd_right (Polynomial.dvd_modByMonic_sub p g) r
  have hzero : (r * (p %ₘ g) - r * p) %ₘ g = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hg).mpr hdvd
  rw [sub_modByMonic_eq _ _ hg] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- Additivity of the total residue functional. -/
theorem totalResidue_add {R : Type*} [CommRing R] {D : R[X]} (hD : D.Monic)
    (a : ℕ) (F₁ F₂ : R[X]) :
    totalResidue D a (F₁ + F₂) = totalResidue D a F₁ + totalResidue D a F₂ := by
  unfold totalResidue
  rw [add_modByMonic_eq F₁ F₂ (hD.pow a), Polynomial.coeff_add]

/-- Any regular polynomial multiple `D^a ∣ F` has zero total residue. -/
theorem totalResidue_eq_zero_of_dvd {R : Type*} [CommRing R] {D : R[X]} (hD : D.Monic)
    (a : ℕ) {F : R[X]} (hdvd : D ^ a ∣ F) :
    totalResidue D a F = 0 := by
  unfold totalResidue
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hD.pow a)).mpr hdvd, Polynomial.coeff_zero]

/-- **Clearing-Exponent Invariance (Single Step, `F-sweep.tex` Lemma `eval:residue-pairing`)**:
multiplying both numerator and denominator of `F / D^a` by `D` (`a ≥ 1`, `deg D ≥ 1`) preserves
`totalResidue`: `totalResidue D (a + 1) (D * F) = totalResidue D a F`. -/
theorem totalResidue_succ_mul_eq {R : Type*} [CommRing R] {D : R[X]}
    (hD : D.Monic) (hdeg : 0 < D.natDegree) {a : ℕ} (ha : 0 < a) (F : R[X]) :
    totalResidue D (a + 1) (D * F) = totalResidue D a F := by
  nontriviality R
  let p := F %ₘ (D ^ a)
  have hp_lt : p.degree < (D ^ a).degree := Polynomial.degree_modByMonic_lt F (hD.pow a)
  have hmod : (D * F) %ₘ (D ^ (a + 1)) = D * p := by
    refine (Polynomial.div_modByMonic_unique (F /ₘ (D ^ a)) (D * p) (hD.pow (a + 1))
      ⟨?_, ?_⟩).2
    · rw [pow_succ', mul_assoc, ← mul_add, Polynomial.modByMonic_add_div]
    · by_cases hp0 : p = 0
      · rw [hp0, mul_zero, Polynomial.degree_zero, degree_monic_pow hD (a + 1)]
        exact WithBot.bot_lt_coe _
      · have hlc : D.leadingCoeff * p.leadingCoeff ≠ 0 := by
          rw [hD.leadingCoeff, one_mul]
          exact Polynomial.leadingCoeff_ne_zero.mpr hp0
        rw [Polynomial.degree_mul' hlc, Polynomial.degree_eq_natDegree hD.ne_zero,
          Polynomial.degree_eq_natDegree hp0, degree_monic_pow hD (a + 1), ← Nat.cast_add,
          Nat.cast_lt]
        rw [Polynomial.degree_eq_natDegree hp0, degree_monic_pow hD a,
          Nat.cast_lt] at hp_lt
        have hsucc : (a + 1) * D.natDegree = D.natDegree + a * D.natDegree := by ring
        omega
  unfold totalResidue
  change ((D * F) %ₘ (D ^ (a + 1))).coeff ((a + 1) * D.natDegree - 1) =
    p.coeff (a * D.natDegree - 1)
  rw [hmod, Polynomial.coeff_mul]
  have had : 1 ≤ a * D.natDegree := Nat.mul_pos ha hdeg
  have hsucc : (a + 1) * D.natDegree = D.natDegree + a * D.natDegree := by ring
  rw [Finset.sum_eq_single (D.natDegree, a * D.natDegree - 1)]
  · rw [Polynomial.coeff_natDegree, hD.leadingCoeff, one_mul]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_cases hi : D.natDegree < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    · have hilt : i < D.natDegree := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hi) with hlt | rfl
        · exact hlt
        · exfalso
          apply hne
          ext
          · rfl
          · omega
      have hj : a * D.natDegree ≤ j := by omega
      have hpj : p.coeff j = 0 := by
        apply Polynomial.coeff_eq_zero_of_degree_lt
        calc
          p.degree < (D ^ a).degree := hp_lt
          _ = ((a * D.natDegree : ℕ) : WithBot ℕ) := degree_monic_pow hD a
          _ ≤ (j : WithBot ℕ) := Nat.cast_le.mpr hj
      rw [hpj, mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega

/-- **Clearing-Exponent Invariance (Arbitrary Power `D^k`)**:
`totalResidue D (a + k) (D^k * F) = totalResidue D a F` for every `k : ℕ` (`a ≥ 1`, `deg D ≥ 1`),
confirming well-definedness on localized fractions `[F / D^a]`. -/
theorem totalResidue_pow_add_mul_eq {R : Type*} [CommRing R] {D : R[X]}
    (hD : D.Monic) (hdeg : 0 < D.natDegree) {a : ℕ} (ha : 0 < a) :
    ∀ (k : ℕ) (F : R[X]), totalResidue D (a + k) (D ^ k * F) = totalResidue D a F
  | 0, F => by simp
  | k + 1, F => by
      rw [pow_succ', mul_assoc, ← Nat.add_assoc,
        totalResidue_succ_mul_eq hD hdeg (Nat.add_pos_left ha k) (D ^ k * F),
        totalResidue_pow_add_mul_eq hD hdeg ha k F]

private theorem coeff_X_pow_mul_add {R : Type*} [CommRing R] (p : R[X]) :
    ∀ k r : ℕ, (Polynomial.X ^ k * p).coeff (k + r) = p.coeff r
  | 0, r => by simp
  | k + 1, r => by
      rw [pow_succ', mul_assoc, Nat.succ_add, Polynomial.coeff_X_mul,
        coeff_X_pow_mul_add p k r]

private theorem coeff_X_pow_mul_of_lt {R : Type*} [CommRing R] (p : R[X]) :
    ∀ {k j : ℕ}, j < k → (Polynomial.X ^ k * p).coeff j = 0
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ + 1, 0, _ => by rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
  | k + 1, j + 1, hj => by
      rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul]
      exact coeff_X_pow_mul_of_lt p (Nat.lt_of_succ_lt_succ hj)

/-- **Hankel Moment Vanishing Theorem for Remainder Numerators**:
if `p ∈ R[X]` has `deg(p) < deg(D^a)` and `totalResidue D a (X^k · p) = 0` for all
`0 ≤ k < a · deg(D)`, then `p = 0`. -/
theorem remainder_eq_zero_of_totalResidue_mul_pow_eq_zero {R : Type*} [CommRing R]
    {D : R[X]} (hD : D.Monic) {a : ℕ} {p : R[X]}
    (hrem : p %ₘ (D ^ a) = p)
    (hmom : ∀ k : ℕ, k < a * D.natDegree → totalResidue D a (Polynomial.X ^ k * p) = 0) :
    p = 0 := by
  nontriviality R
  let N := a * D.natDegree
  have hp_deg : p.degree < ((N : ℕ) : WithBot ℕ) := by
    rw [← degree_monic_pow hD a, ← hrem]
    exact Polynomial.degree_modByMonic_lt p (hD.pow a)
  have hhigh : ∀ m : ℕ, N ≤ m → p.coeff m = 0 := by
    intro m hm
    exact Polynomial.coeff_eq_zero_of_degree_lt
      (hp_deg.trans_le (WithBot.coe_le_coe.mpr hm))
  have hstep : ∀ k : ℕ, k ≤ N → ∀ m : ℕ, N - k ≤ m → p.coeff m = 0 := by
    intro k
    induction k with
    | zero =>
        intro _ m hm
        exact hhigh m (by simpa using hm)
    | succ k ih =>
        intro hk1 m hm
        have hk : k < N := Nat.lt_of_succ_le hk1
        by_cases hmk : N - k ≤ m
        · exact ih (Nat.le_of_succ_le hk1) m hmk
        · have hm_eq : m = N - 1 - k := by omega
          have hQ_deg : (Polynomial.X ^ k * p).degree < (D ^ a).degree := by
            rw [degree_monic_pow hD a,
              Polynomial.degree_lt_iff_coeff_zero (Polynomial.X ^ k * p) N]
            intro j hj
            have hjk : k ≤ j := le_trans (Nat.le_of_lt hk) hj
            have hj_split : j = k + (j - k) := (Nat.add_sub_of_le hjk).symm
            rw [hj_split, coeff_X_pow_mul_add p k (j - k)]
            exact ih (Nat.le_of_succ_le hk1) (j - k) (by omega)
          have hQ_mod : (Polynomial.X ^ k * p) %ₘ (D ^ a) = Polynomial.X ^ k * p :=
            (Polynomial.modByMonic_eq_self_iff (hD.pow a)).mpr hQ_deg
          have hres := hmom k hk
          unfold totalResidue at hres
          change ((Polynomial.X ^ k * p) %ₘ (D ^ a)).coeff (N - 1) = 0 at hres
          rw [hQ_mod] at hres
          have hN_split : N - 1 = k + (N - 1 - k) := by omega
          rw [hN_split, coeff_X_pow_mul_add p k (N - 1 - k)] at hres
          rwa [hm_eq]
  ext m
  rw [Polynomial.coeff_zero]
  exact hstep N le_rfl m (by simp)

/-- **Principal-Part Uniqueness from Finite Total-Residue Moments
(`F-sweep.tex` Lemma `eval:residue-pairing`)**:
over *any* commutative ring `R`, two numerators `F₁, F₂ ∈ R[X]` determine the exact same principal
part `F₁ %ₘ D^a = F₂ %ₘ D^a` whenever `totalResidue D a (X^k · F₁) = totalResidue D a (X^k · F₂)`
for all `0 ≤ k < a · deg(D)`. -/
theorem principal_part_eq_of_totalResidue_mul_pow_eq {R : Type*} [CommRing R]
    {D : R[X]} (hD : D.Monic) {a : ℕ} {F₁ F₂ : R[X]}
    (hmom : ∀ k : ℕ, k < a * D.natDegree →
      totalResidue D a (Polynomial.X ^ k * F₁) = totalResidue D a (Polynomial.X ^ k * F₂)) :
    F₁ %ₘ (D ^ a) = F₂ %ₘ (D ^ a) := by
  nontriviality R
  let p := F₁ %ₘ (D ^ a) - F₂ %ₘ (D ^ a)
  have hp_rem : p %ₘ (D ^ a) = p := by
    apply (Polynomial.modByMonic_eq_self_iff (hD.pow a)).mpr
    exact (Polynomial.degree_sub_le _ _).trans_lt
      (max_lt (Polynomial.degree_modByMonic_lt F₁ (hD.pow a))
        (Polynomial.degree_modByMonic_lt F₂ (hD.pow a)))
  have hp_mom : ∀ k : ℕ, k < a * D.natDegree →
      totalResidue D a (Polynomial.X ^ k * p) = 0 := by
    intro k hk
    dsimp only [p]
    rw [mul_sub]
    unfold totalResidue
    rw [sub_modByMonic_eq _ _ (hD.pow a), ← mul_modByMonic_eq (Polynomial.X ^ k) F₁ (hD.pow a),
      ← mul_modByMonic_eq (Polynomial.X ^ k) F₂ (hD.pow a), Polynomial.coeff_sub]
    exact sub_eq_zero.mpr (hmom k hk)
  have hp0 : p = 0 := remainder_eq_zero_of_totalResidue_mul_pow_eq_zero hD hp_rem hp_mom
  exact sub_eq_zero.mp hp0

end TotalResiduePrincipalPart

/-! ## Section 4: `HahnSeries ℤ` Newton-Slope Rescaling & Global Laurent Pole Elimination -/

section LaurentPoleRescaling

/-- Ring homomorphism pushforward `FrickeEq9` preservation under any `φ : R →+* S`. -/
theorem FrickeEq9.map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {Pa Pb Pd Pab : R} (h : FrickeEq9 Pa Pb Pd Pab) :
    FrickeEq9 (φ Pa) (φ Pb) (φ Pd) (φ Pab) := by
  unfold FrickeEq9 at h ⊢
  dsimp only at h ⊢
  have hφ := congrArg φ h
  simpa only [map_pow, map_add, map_sub, map_mul, map_ofNat] using hφ

/-- Coefficientwise ring homomorphism `R⟦ℤ⟧ →+* S⟦ℤ⟧` induced by `f : R →+* S`. -/
def hahnMapRingHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    HahnSeries ℤ R →+* HahnSeries ℤ S where
  toFun x := x.map f
  map_zero' := by ext; simp
  map_one' := by
    change (HahnSeries.single (0 : ℤ) (1 : R)).map (f : ZeroHom R S) =
      HahnSeries.single (0 : ℤ) (1 : S)
    rw [HahnSeries.map_single]
    simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

@[simp]
theorem coeff_hahnMapRingHom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : HahnSeries ℤ R) (n : ℤ) :
    (hahnMapRingHom f x).coeff n = f (x.coeff n) :=
  rfl

/-- Parameter rescaling `u ↦ ϖ s` on formal Laurent series `K⟦ℤ⟧` (`∑ aₙ uⁿ ↦ ∑ (ϖⁿ aₙ) sⁿ`)
for any unit `ϖ ∈ Kˣ` (Ren Lemma 8.6). -/
def rescaleLaurent {K : Type*} [CommRing K] (ϖ : Kˣ) (x : HahnSeries ℤ K) :
    HahnSeries ℤ K where
  coeff n := (↑(ϖ ^ n) : K) * x.coeff n
  isPWO_support' := by
    refine x.isPWO_support.mono ?_
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro hx0
    apply hn
    rw [hx0, mul_zero]

@[simp]
theorem coeff_rescaleLaurent {K : Type*} [CommRing K] (ϖ : Kˣ) (x : HahnSeries ℤ K) (n : ℤ) :
    (rescaleLaurent ϖ x).coeff n = (↑(ϖ ^ n) : K) * x.coeff n :=
  rfl

@[simp]
theorem support_rescaleLaurent {K : Type*} [CommRing K] (ϖ : Kˣ) (x : HahnSeries ℤ K) :
    (rescaleLaurent ϖ x).support = x.support := by
  ext n
  simp [(ϖ ^ n).isUnit.mul_right_eq_zero]

/-- **Laurent Parameter-Rescaling Ring Homomorphism (`u ↦ ϖ s`)**:
rescaling the uniformizer by any unit `ϖ ∈ Kˣ` is a ring endomorphism of `K⟦ℤ⟧`, so it preserves
all `PGL₂` Fricke equations `FrickeEq9` on sweep Laurent series. -/
def rescaleLaurentRingHom {K : Type*} [CommRing K] (ϖ : Kˣ) :
    HahnSeries ℤ K →+* HahnSeries ℤ K where
  toFun := rescaleLaurent ϖ
  map_zero' := by ext n; simp
  map_one' := by
    ext n
    change (↑(ϖ ^ n) : K) * (HahnSeries.single (0 : ℤ) (1 : K)).coeff n =
      (HahnSeries.single (0 : ℤ) (1 : K)).coeff n
    by_cases hn : n = 0 <;> simp [hn]
  map_add' x y := by ext n; simp [mul_add]
  map_mul' x y := by
    ext n
    rw [coeff_rescaleLaurent, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr ?_ ?_
    · ext ⟨i, j⟩
      simp [Finset.mem_antidiagonal, support_rescaleLaurent]
    · rintro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij
      rcases hij with ⟨_, _, rfl⟩
      simp only [coeff_rescaleLaurent, zpow_add, Units.val_mul]
      ring

theorem rescaleLaurentRingHom_inv_left {K : Type*} [CommRing K] (ϖ : Kˣ) (x : HahnSeries ℤ K) :
    rescaleLaurentRingHom ϖ⁻¹ (rescaleLaurentRingHom ϖ x) = x := by
  ext n
  change (↑(ϖ⁻¹ ^ n) : K) * ((↑(ϖ ^ n) : K) * x.coeff n) = x.coeff n
  rw [← mul_assoc, ← Units.val_mul, inv_zpow, inv_mul_cancel, Units.val_one, one_mul]

/-- **Newton-Polygon Rational Slope Minimizer (Ren Lemma 8.6)**:
given any nonempty finite set `S` of negative-order pole indices `i ∈ S` with pole orders
`1 ≤ k i` and strictly positive valuations `0 < v i` at the global pin, the minimum rational slope
`β = min_{i ∈ S} v_i / k_i` satisfies:
1. `0 < β` (so every positive-order coefficient `m ≥ 1` with valuation `w ≥ 0` acquires strictly
   positive rescaled valuation `w + m · β > 0`, reducing to `0` in the residue field `L`),
2. `0 ≤ v_i - k_i · β` for all `i ∈ S` (every rescaled pole coefficient lands in the valuation
   ring `𝒪_v`), and
3. `v_{i₀} - k_{i₀} · β = 0` at the minimizing pole `i₀ ∈ S` (the minimizing rescaled pole
   coefficient is a unit in `𝒪_v`, hence nonzero in `L` at negative exponent `-k_{i₀} ≤ -1`). -/
theorem exists_newton_slope_minimizer {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (k : ι → ℕ) (v : ι → ℚ)
    (hk : ∀ i ∈ S, 1 ≤ k i) (hv : ∀ i ∈ S, 0 < v i) :
    ∃ (i₀ : ι) (β : ℚ),
      i₀ ∈ S ∧
      0 < β ∧
      (∀ i ∈ S, 0 ≤ v i - (k i : ℚ) * β) ∧
      v i₀ - (k i₀ : ℚ) * β = 0 ∧
      (∀ (m : ℕ) (w : ℚ), 1 ≤ m → 0 ≤ w → 0 < w + (m : ℚ) * β) := by
  obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (fun i => v i / (k i : ℚ)) hS
  let β : ℚ := v i₀ / (k i₀ : ℚ)
  have hk₀_pos : (0 : ℚ) < (k i₀ : ℚ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hk i₀ hi₀)
  have hβ_pos : 0 < β := div_pos (hv i₀ hi₀) hk₀_pos
  refine ⟨i₀, β, hi₀, hβ_pos, ?_, ?_, ?_⟩
  · intro i hi
    have hki_pos : (0 : ℚ) < (k i : ℚ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hk i hi)
    have hle : β ≤ v i / (k i : ℚ) := hmin i hi
    have hmul : (k i : ℚ) * β ≤ v i := (le_div_iff₀' hki_pos).mp hle
    linarith
  · dsimp only [β]
    rw [mul_div_cancel₀ _ (ne_of_gt hk₀_pos), sub_self]
  · intro m w hm hw
    have hm_pos : (0 : ℚ) < (m : ℚ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    nlinarith [mul_pos hm_pos hβ_pos]

/-- Injective inverse-polynomial ring homomorphism `R[X] →+* R⟦ℤ⟧` sending `X ↦ s⁻¹ = single (-1) 1`,
identifying `R[s⁻¹]` with the subring of Laurent series supported on non-positive powers. -/
def invPolyToLaurent {R : Type*} [CommRing R] : R[X] →+* HahnSeries ℤ R :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : R))

theorem invPolyToLaurent_monomial {R : Type*} [CommRing R] (k : ℕ) (r : R) :
    invPolyToLaurent (Polynomial.monomial k r) = HahnSeries.single (-(k : ℤ)) r := by
  change Polynomial.eval₂ HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : R))
      (Polynomial.monomial k r) = HahnSeries.single (-(k : ℤ)) r
  rw [Polynomial.eval₂_monomial, HahnSeries.C_apply, HahnSeries.single_pow, one_pow,
    HahnSeries.single_mul_single, zero_add, mul_one]
  have hnsmul : k • (-1 : ℤ) = -(k : ℤ) := by
    rw [nsmul_eq_mul]
    ring
  rw [hnsmul]

@[simp]
theorem coeff_invPolyToLaurent_neg_nat {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) :
    (invPolyToLaurent p).coeff (-(k : ℤ)) = p.coeff k := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p₁ p₂ h₁ h₂
    rw [map_add, HahnSeries.coeff_add, h₁, h₂, Polynomial.coeff_add]
  · intro n r
    rw [invPolyToLaurent_monomial, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hne : (-(k : ℤ)) ≠ (-(n : ℤ)) := by omega
      simp [hnk, hne]

theorem coeff_invPolyToLaurent_of_pos {R : Type*} [CommRing R] (p : R[X]) {m : ℤ} (hm : 0 < m) :
    (invPolyToLaurent p).coeff m = 0 := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p₁ p₂ h₁ h₂
    rw [map_add, HahnSeries.coeff_add, h₁, h₂, add_zero]
  · intro n r
    rw [invPolyToLaurent_monomial, HahnSeries.coeff_single_of_ne (by omega)]

theorem invPolyToLaurent_injective {R : Type*} [CommRing R] :
    Function.Injective (invPolyToLaurent (R := R)) := by
  intro p q hpq
  ext k
  rw [← coeff_invPolyToLaurent_neg_nat p k, ← coeff_invPolyToLaurent_neg_nat q k, hpq]

private theorem poly_eval_zero_eq_coeff_zero {R : Type*} [CommRing R] (q : R[X]) :
    q.eval 0 = q.coeff 0 := by
  refine Polynomial.induction_on' q ?_ ?_
  · intro q₁ q₂ h₁ h₂
    rw [Polynomial.eval_add, Polynomial.coeff_add, h₁, h₂]
  · intro n r
    rw [Polynomial.eval_monomial, Polynomial.coeff_monomial]
    cases n with
    | zero => simp
    | succ m => simp

/-- **Characterization of Non-Positive `HahnSeries ℤ` as Polynomials in `s⁻¹`**:
every formal Laurent series `f ∈ R⟦ℤ⟧` whose positive-exponent coefficients vanish
(`∀ m > 0, f.coeff m = 0`) automatically has bounded poles (by `IsPWO` on `ℤ`) and is the unique
image `invPolyToLaurent p` of a polynomial `p ∈ R[X]` satisfying `p.eval 0 = f.coeff 0`. -/
theorem exists_invPoly_of_no_pos_coeff {R : Type*} [CommRing R] (f : HahnSeries ℤ R)
    (hpos : ∀ m : ℤ, 0 < m → f.coeff m = 0) :
    ∃ p : R[X], invPolyToLaurent p = f ∧ p.eval 0 = f.coeff 0 := by
  let N : ℕ := f.order.natAbs
  let p : R[X] := ∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (f.coeff (-(k : ℤ)))
  have hp_coeff : ∀ k : ℕ, p.coeff k = f.coeff (-(k : ℤ)) := by
    intro k
    dsimp only [p]
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < N + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Polynomial.coeff_monomial, hjk]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    · have hsum0 : ∑ j ∈ Finset.range (N + 1),
          (Polynomial.monomial j (f.coeff (-(j : ℤ)))).coeff k = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        have hjk : j ≠ k := by omega
        simp [Polynomial.coeff_monomial, hjk]
      rw [hsum0]
      symm
      by_contra hne
      have hord : f.order ≤ -(k : ℤ) := HahnSeries.order_le_of_coeff_ne_zero hne
      have hN_le : -(N : ℤ) ≤ f.order := by
        dsimp only [N]
        omega
      omega
  refine ⟨p, ?_, ?_⟩
  · ext m
    by_cases hm : 0 < m
    · rw [coeff_invPolyToLaurent_of_pos p hm, hpos m hm]
    · have hm_le : m ≤ 0 := le_of_not_gt hm
      let k : ℕ := (-m).toNat
      have hm_eq : m = -(k : ℤ) := by omega
      rw [hm_eq, coeff_invPolyToLaurent_neg_nat, hp_coeff k]
  · rw [poly_eval_zero_eq_coeff_zero, hp_coeff 0]
    simp

/-- **End-to-End Two-Stage Global Laurent Pole-Elimination Theorem (Ren Lemma 8.6)**:
let `𝒪` be a commutative valuation/integral subring equipped with a residue homomorphism
`π : 𝒪 →+* L` into a field extension `L / F` (`CharZero F`), and let
`fT₀, fT₁, fT₂, fT₃, fP03, fP12 ∈ 𝒪⟦ℤ⟧` be Newton-rescaled sweep Laurent series on the four
polygons and Bars `03, 12` such that:
1. Bar `03` and Bar `12` satisfy the `PGL₂` Fricke equation `FrickeEq9` in `𝒪⟦ℤ⟧`,
2. All positive-order coefficients reduce to `0` under `π` (`∀ m > 0, π(f.coeff m) = 0`, as forced
   by `exists_newton_slope_minimizer` whenever `β > 0`), and
3. The four constant-term reductions `(π(fT₀.coeff 0), ..., π(fT₃.coeff 0))` are algebraically
   independent over `F` (as guaranteed at the global pin of `exists_global_three_bar_pin_field`).
Then **every negative-order pole coefficient `-(k : ℤ)` (`1 ≤ k`) of all six rescaled Laurent
series reduces to `0` in `L`**, contradicting the existence of any nonzero rescaled pole at the
Newton-slope minimizer. -/
theorem global_four_polygon_rescaled_laurent_no_poles
    {F 𝒪 L : Type*} [Field F] [CharZero F] [CommRing 𝒪] [Field L] [Algebra F L]
    (π : 𝒪 →+* L)
    {fT₀ fT₁ fT₂ fT₃ fP03 fP12 : HahnSeries ℤ 𝒪}
    (hbar03 : FrickeEq9 fT₀ fT₁ fT₀ fP03)
    (hbar12 : FrickeEq9 fT₂ fT₃ fT₁ fP12)
    (hpos : ∀ m : ℤ, 0 < m →
      π (fT₀.coeff m) = 0 ∧ π (fT₁.coeff m) = 0 ∧ π (fT₂.coeff m) = 0 ∧
        π (fT₃.coeff m) = 0 ∧ π (fP03.coeff m) = 0 ∧ π (fP12.coeff m) = 0)
    (hind4 : AlgebraicIndependent F
      ![π (fT₀.coeff 0), π (fT₁.coeff 0), π (fT₂.coeff 0), π (fT₃.coeff 0)]) :
    ∀ k : ℕ, 1 ≤ k →
      π (fT₀.coeff (-(k : ℤ))) = 0 ∧
      π (fT₁.coeff (-(k : ℤ))) = 0 ∧
      π (fT₂.coeff (-(k : ℤ))) = 0 ∧
      π (fT₃.coeff (-(k : ℤ))) = 0 ∧
      π (fP03.coeff (-(k : ℤ))) = 0 ∧
      π (fP12.coeff (-(k : ℤ))) = 0 := by
  obtain ⟨T₀, hT₀, hev0⟩ :=
    exists_invPoly_of_no_pos_coeff (hahnMapRingHom π fT₀) (fun m hm => (hpos m hm).1)
  obtain ⟨T₁, hT₁, hev1⟩ :=
    exists_invPoly_of_no_pos_coeff (hahnMapRingHom π fT₁) (fun m hm => (hpos m hm).2.1)
  obtain ⟨T₂, hT₂, hev2⟩ :=
    exists_invPoly_of_no_pos_coeff (hahnMapRingHom π fT₂) (fun m hm => (hpos m hm).2.2.1)
  obtain ⟨T₃, hT₃, hev3⟩ :=
    exists_invPoly_of_no_pos_coeff (hahnMapRingHom π fT₃) (fun m hm => (hpos m hm).2.2.2.1)
  obtain ⟨P03, hP03, _⟩ :=
    exists_invPoly_of_no_pos_coeff (hahnMapRingHom π fP03) (fun m hm => (hpos m hm).2.2.2.2.1)
  obtain ⟨P12, hP12, _⟩ :=
    exists_invPoly_of_no_pos_coeff (hahnMapRingHom π fP12) (fun m hm => (hpos m hm).2.2.2.2.2)
  have pull_fricke : ∀ {A B D AB : L[X]},
      FrickeEq9 (invPolyToLaurent A) (invPolyToLaurent B)
        (invPolyToLaurent D) (invPolyToLaurent AB) →
      FrickeEq9 A B D AB := by
    intro A B D AB hf
    unfold FrickeEq9 at hf ⊢
    dsimp only at hf ⊢
    apply invPolyToLaurent_injective
    simpa only [map_pow, map_add, map_sub, map_mul, map_ofNat] using hf
  have hpoly03 : FrickeEq9 T₀ T₁ T₀ P03 := by
    apply pull_fricke
    rw [hT₀, hT₁, hP03]
    exact hbar03.map (hahnMapRingHom π)
  have hpoly12 : FrickeEq9 T₂ T₃ T₁ P12 := by
    apply pull_fricke
    rw [hT₂, hT₃, hT₁, hP12]
    exact hbar12.map (hahnMapRingHom π)
  have hind_poly : AlgebraicIndependent F ![T₀.eval 0, T₁.eval 0, T₂.eval 0, T₃.eval 0] := by
    have hvec : (![T₀.eval 0, T₁.eval 0, T₂.eval 0, T₃.eval 0] : Fin 4 → L) =
        ![π (fT₀.coeff 0), π (fT₁.coeff 0), π (fT₂.coeff 0), π (fT₃.coeff 0)] := by
      ext i
      fin_cases i
      · exact hev0
      · exact hev1
      · exact hev2
      · exact hev3
    rwa [hvec]
  obtain ⟨hd0, hd1, hd2, hd3, hd03, hd12⟩ :=
    global_four_polygon_sweep_family_constant hpoly03 hpoly12 hind_poly
  have coeff_zero_of_deg0 : ∀ {P : L[X]} {f : HahnSeries ℤ 𝒪} {k : ℕ},
      P.natDegree = 0 → invPolyToLaurent P = hahnMapRingHom π f → 1 ≤ k →
      π (f.coeff (-(k : ℤ))) = 0 := by
    intro P f k hdeg hPf hk
    have hc : π (f.coeff (-(k : ℤ))) = P.coeff k := by
      rw [← coeff_hahnMapRingHom, ← hPf, coeff_invPolyToLaurent_neg_nat]
    rw [hc]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  intro k hk
  exact ⟨coeff_zero_of_deg0 hd0 hT₀ hk,
    coeff_zero_of_deg0 hd1 hT₁ hk,
    coeff_zero_of_deg0 hd2 hT₂ hk,
    coeff_zero_of_deg0 hd3 hT₃ hk,
    coeff_zero_of_deg0 hd03 hP03 hk,
    coeff_zero_of_deg0 hd12 hP12 hk⟩

theorem hahnMapRingHom_injective {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (hahnMapRingHom f) := by
  intro x y hxy
  ext n
  exact hf (congrArg (fun s => s.coeff n) hxy)

/-- Rational valuation-rescaling bridge `(K, 𝒪, L)` for formal Laurent series `K⟦ℤ⟧`:
`𝒪` embeds injectively into `K` via `ι`, projects to the residue field `L` via `π`, and for every
positive rational slope `β > 0` admits a ramified uniformizer `unif β hβ ∈ Kˣ` shifting nonzero
coefficients `x ∈ K` of valuation `val x` into `𝒪` whenever `0 ≤ val x + n · β` (into `ker π`
when `0 < val x + n · β`, and into `𝒪 \ ker π` when `val x + n · β = 0`). -/
structure ValuedLaurentBridge (K 𝒪 L : Type*) [CommRing K] [CommRing 𝒪] [Field L] where
  ι : 𝒪 →+* K
  ι_injective : Function.Injective ι
  π : 𝒪 →+* L
  val : K → ℚ
  unif : ∀ (β : ℚ), 0 < β → Kˣ
  rescale_mem :
    ∀ {β : ℚ} (hβ : 0 < β) (n : ℤ) {x : K},
      x ≠ 0 → 0 ≤ val x + (n : ℚ) * β →
      ∃ r : 𝒪,
        ι r = (↑((unif β hβ) ^ n) : K) * x ∧
        (0 < val x + (n : ℚ) * β → π r = 0) ∧
        (val x + (n : ℚ) * β = 0 → π r ≠ 0)

/-- **Full Unrescaled Valued-Laurent Holomorphicity Theorem (Ren Lemma 8.6 End-to-End)**:
let `B : ValuedLaurentBridge K 𝒪 L` over an `F`-algebra residue field `L` (`CharZero F`), and let
`g : Fin 6 → HahnSeries ℤ K` (`(gT₀, gT₁, gT₂, gT₃, gP03, gP12)`) satisfy:
1. `FrickeEq9 (g 0) (g 1) (g 0) (g 4)` on Bar `03` and `FrickeEq9 (g 2) (g 3) (g 1) (g 5)` on
   Bar `12` in `K⟦ℤ⟧`,
2. Non-negative valuations `0 ≤ B.val ((g j).coeff m)` on nonzero coefficients of order `m ≥ 0`,
   with `m = 0` coefficients `B.ι (c₀ j)` whose residue reductions `(π(c₀ 0), ..., π(c₀ 3))` are
   algebraically independent over `F`, and
3. Strictly positive valuations `0 < B.val ((g j).coeff (-(k : ℤ)))` on every nonzero negative-order
   pole coefficient (`k ≥ 1`) at the pin.
Then **all six unrescaled Laurent series are strictly holomorphic in `K⟦ℤ⟧`**:
`∀ (j : Fin 6) (m : ℤ), m < 0 → (g j).coeff m = 0` in `K` itself. -/
theorem global_four_polygon_valued_laurent_no_poles
    {F K 𝒪 L : Type*} [Field F] [CharZero F] [CommRing K] [CommRing 𝒪] [Field L] [Algebra F L]
    (B : ValuedLaurentBridge K 𝒪 L)
    (g : Fin 6 → HahnSeries ℤ K)
    (c₀ : Fin 6 → 𝒪)
    (hbar03 : FrickeEq9 (g 0) (g 1) (g 0) (g 4))
    (hbar12 : FrickeEq9 (g 2) (g 3) (g 1) (g 5))
    (hc₀ : ∀ j : Fin 6, B.ι (c₀ j) = (g j).coeff 0)
    (hnonneg : ∀ (j : Fin 6) (m : ℤ), 0 ≤ m → (g j).coeff m ≠ 0 → 0 ≤ B.val ((g j).coeff m))
    (hpole_pos : ∀ (j : Fin 6) (k : ℕ), 1 ≤ k →
      (g j).coeff (-(k : ℤ)) ≠ 0 → 0 < B.val ((g j).coeff (-(k : ℤ))))
    (hind4 : AlgebraicIndependent F
      ![B.π (c₀ 0), B.π (c₀ 1), B.π (c₀ 2), B.π (c₀ 3)]) :
    ∀ (j : Fin 6) (m : ℤ), m < 0 → (g j).coeff m = 0 := by
  classical
  intro j₀ m₀ hm₀
  by_contra hne₀
  let kMax : ℕ := ∑ j : Fin 6, (g j).order.natAbs
  have hk_bound : ∀ (j : Fin 6) (k : ℕ), (g j).coeff (-(k : ℤ)) ≠ 0 → k ≤ kMax := by
    intro j k hne
    have hord : (g j).order ≤ -(k : ℤ) := HahnSeries.order_le_of_coeff_ne_zero hne
    have hj_le : (g j).order.natAbs ≤ kMax :=
      Finset.single_le_sum (f := fun i : Fin 6 => (g i).order.natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  let S : Finset (Fin 6 × ℕ) :=
    (Finset.univ ×ˢ Finset.range (kMax + 1)).filter
      (fun p => 1 ≤ p.2 ∧ (g p.1).coeff (-(p.2 : ℤ)) ≠ 0)
  let k₀ : ℕ := (-m₀).toNat
  have hk₀_ge : 1 ≤ k₀ := by omega
  have hm₀_eq : (-(k₀ : ℤ)) = m₀ := by omega
  have hk₀_ne : (g j₀).coeff (-(k₀ : ℤ)) ≠ 0 := by rwa [hm₀_eq]
  have hmem₀ : (j₀, k₀) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, hk₀_ge, hk₀_ne⟩
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hk_bound j₀ k₀ hk₀_ne)
  obtain ⟨pMin, β, hpMin, hβ, hslopes, hmin_zero, hpos_shift⟩ :=
    exists_newton_slope_minimizer S ⟨(j₀, k₀), hmem₀⟩
      (fun p => p.2)
      (fun p => B.val ((g p.1).coeff (-(p.2 : ℤ))))
      (fun p hp => (Finset.mem_filter.mp hp).2.1)
      (fun p hp => hpole_pos p.1 p.2 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2)
  let ϖ : Kˣ := B.unif β hβ
  have hmem_all : ∀ (j : Fin 6) (n : ℤ),
      ∃ r : 𝒪, B.ι r = (rescaleLaurentRingHom ϖ (g j)).coeff n ∧
        (0 < n → B.π r = 0) ∧
        (n = 0 → r = c₀ j) ∧
        (j = pMin.1 ∧ n = -(pMin.2 : ℤ) → B.π r ≠ 0) := by
    intro j n
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨c₀ j, ?_, fun h => absurd h (lt_irrefl 0), fun _ => rfl, ?_⟩
      · change B.ι (c₀ j) = (↑(ϖ ^ (0 : ℤ)) : K) * (g j).coeff 0
        rw [zpow_zero, Units.val_one, one_mul, hc₀ j]
      · rintro ⟨_, h0eq⟩
        have hp1 : 1 ≤ pMin.2 := (Finset.mem_filter.mp hpMin).2.1
        omega
    · by_cases hx0 : (g j).coeff n = 0
      · refine ⟨0, ?_, fun _ => map_zero B.π, fun h => absurd h hn0, ?_⟩
        · change B.ι 0 = (↑(ϖ ^ n) : K) * (g j).coeff n
          rw [map_zero, hx0, mul_zero]
        · rintro ⟨rfl, rfl⟩
          exact absurd hx0 (Finset.mem_filter.mp hpMin).2.2
      · by_cases hnpos : 0 < n
        · let mNat : ℕ := n.toNat
          have hmNat_ge : 1 ≤ mNat := by omega
          have hmNat_eq : (mNat : ℚ) = (n : ℚ) := by
            have : (mNat : ℤ) = n := by omega
            exact_mod_cast this
          have hval_pos : 0 < B.val ((g j).coeff n) + (n : ℚ) * β := by
            rw [← hmNat_eq]
            exact hpos_shift mNat (B.val ((g j).coeff n)) hmNat_ge
              (hnonneg j n (le_of_lt hnpos) hx0)
          obtain ⟨r, hr, hr_pos, _⟩ := B.rescale_mem hβ n hx0 (le_of_lt hval_pos)
          refine ⟨r, hr, fun _ => hr_pos hval_pos, fun h => absurd h hn0, ?_⟩
          rintro ⟨_, hneq⟩
          omega
        · have hnneg : n < 0 := lt_of_le_of_ne (le_of_not_gt hnpos) hn0
          let k : ℕ := (-n).toNat
          have hk_ge : 1 ≤ k := by omega
          have hn_eq : n = -(k : ℤ) := by omega
          have hjk_mem : (j, k) ∈ S := by
            have hx_neg : (g j).coeff (-(k : ℤ)) ≠ 0 := by rwa [← hn_eq]
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, hk_ge, hx_neg⟩
            rw [Finset.mem_range]
            exact Nat.lt_succ_of_le (hk_bound j k hx_neg)
          have hval_nonneg : 0 ≤ B.val ((g j).coeff n) + (n : ℚ) * β := by
            have hs := hslopes (j, k) hjk_mem
            dsimp only at hs
            rw [hn_eq]
            push_cast
            linarith
          obtain ⟨r, hr, _, hr_unit⟩ := B.rescale_mem hβ n hx0 hval_nonneg
          refine ⟨r, hr, fun h => absurd h hnpos, fun h => absurd h hn0, ?_⟩
          rintro ⟨rfl, hneq⟩
          apply hr_unit
          rw [hneq]
          push_cast
          linarith [hmin_zero]
  let f : Fin 6 → HahnSeries ℤ 𝒪 := fun j =>
    { coeff := fun n => Classical.choose (hmem_all j n)
      isPWO_support' := (rescaleLaurentRingHom ϖ (g j)).isPWO_support.mono (fun n hn => by
        simp only [Function.mem_support, ne_eq] at hn ⊢
        intro hzero
        have hspec := (Classical.choose_spec (hmem_all j n)).1
        exact hn (B.ι_injective ((hspec.trans hzero).trans (map_zero B.ι).symm))) }
  have hf_map : ∀ j : Fin 6, hahnMapRingHom B.ι (f j) = rescaleLaurentRingHom ϖ (g j) := by
    intro j
    ext n
    exact (Classical.choose_spec (hmem_all j n)).1
  have pull_ι : ∀ {x y z w : HahnSeries ℤ 𝒪},
      FrickeEq9 (hahnMapRingHom B.ι x) (hahnMapRingHom B.ι y)
        (hahnMapRingHom B.ι z) (hahnMapRingHom B.ι w) →
      FrickeEq9 x y z w := by
    intro x y z w hf
    unfold FrickeEq9 at hf ⊢
    dsimp only at hf ⊢
    apply hahnMapRingHom_injective B.ι_injective
    simpa only [map_pow, map_add, map_sub, map_mul, map_ofNat] using hf
  have hf_bar03 : FrickeEq9 (f 0) (f 1) (f 0) (f 4) := by
    apply pull_ι
    rw [hf_map 0, hf_map 1, hf_map 4]
    exact hbar03.map (rescaleLaurentRingHom ϖ)
  have hf_bar12 : FrickeEq9 (f 2) (f 3) (f 1) (f 5) := by
    apply pull_ι
    rw [hf_map 2, hf_map 3, hf_map 1, hf_map 5]
    exact hbar12.map (rescaleLaurentRingHom ϖ)
  have hf_pos : ∀ m : ℤ, 0 < m →
      B.π ((f 0).coeff m) = 0 ∧ B.π ((f 1).coeff m) = 0 ∧ B.π ((f 2).coeff m) = 0 ∧
        B.π ((f 3).coeff m) = 0 ∧ B.π ((f 4).coeff m) = 0 ∧ B.π ((f 5).coeff m) = 0 :=
    fun m hm =>
      ⟨(Classical.choose_spec (hmem_all 0 m)).2.1 hm,
       (Classical.choose_spec (hmem_all 1 m)).2.1 hm,
       (Classical.choose_spec (hmem_all 2 m)).2.1 hm,
       (Classical.choose_spec (hmem_all 3 m)).2.1 hm,
       (Classical.choose_spec (hmem_all 4 m)).2.1 hm,
       (Classical.choose_spec (hmem_all 5 m)).2.1 hm⟩
  have hf_c0 : ∀ j : Fin 6, (f j).coeff 0 = c₀ j :=
    fun j => (Classical.choose_spec (hmem_all j 0)).2.2.1 rfl
  have hf_ind4 : AlgebraicIndependent F
      ![B.π ((f 0).coeff 0), B.π ((f 1).coeff 0),
        B.π ((f 2).coeff 0), B.π ((f 3).coeff 0)] := by
    simpa only [hf_c0 0, hf_c0 1, hf_c0 2, hf_c0 3] using hind4
  have hno_poles :=
    global_four_polygon_rescaled_laurent_no_poles B.π hf_bar03 hf_bar12 hf_pos hf_ind4
      pMin.2 (Finset.mem_filter.mp hpMin).2.1
  have hmin_ne : B.π ((f pMin.1).coeff (-(pMin.2 : ℤ))) ≠ 0 :=
    (Classical.choose_spec (hmem_all pMin.1 (-(pMin.2 : ℤ)))).2.2.2 ⟨rfl, rfl⟩
  have hmin_zero_res : B.π ((f pMin.1).coeff (-(pMin.2 : ℤ))) = 0 := by
    rcases pMin with ⟨jMin, kMin⟩
    fin_cases jMin
    · exact hno_poles.1
    · exact hno_poles.2.1
    · exact hno_poles.2.2.1
    · exact hno_poles.2.2.2.1
    · exact hno_poles.2.2.2.2.1
    · exact hno_poles.2.2.2.2.2
  exact hmin_ne hmin_zero_res

/-- Monic Eisenstein-type root-extraction polynomial `X^q - π ∈ R[X]` adjoining a `q`-th root of a
uniformizer `π` to realize rational Newton slopes `p / q` over an ordinary `ℤ`-valued DVR. -/
def ramifiedPoly (R : Type*) [CommRing R] (π : R) (q : ℕ) : R[X] :=
  Polynomial.X ^ q - Polynomial.C π

theorem ramifiedPoly_monic_and_degree {R : Type*} [CommRing R] [Nontrivial R]
    (π : R) {q : ℕ} (hq : 1 ≤ q) :
    (ramifiedPoly R π q).Monic ∧
      (ramifiedPoly R π q).natDegree = q ∧
      (ramifiedPoly R π q).degree = (q : WithBot ℕ) := by
  have hcq : (ramifiedPoly R π q).coeff q = 1 := by
    unfold ramifiedPoly
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_of_ne_zero (by omega), sub_zero]
    simp
  have hgt : ∀ k : ℕ, q < k → (ramifiedPoly R π q).coeff k = 0 := by
    intro k hk
    have hne : k ≠ q := by omega
    unfold ramifiedPoly
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_of_ne_zero (by omega), sub_zero]
    simp [hne]
  have hle : (ramifiedPoly R π q).natDegree ≤ q :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt
  have hge : q ≤ (ramifiedPoly R π q).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcq]; exact one_ne_zero)
  have hnd : (ramifiedPoly R π q).natDegree = q := le_antisymm hle hge
  have hmon : (ramifiedPoly R π q).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, hcq]
  have hdeg : (ramifiedPoly R π q).degree = (q : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hnd]
  exact ⟨hmon, hnd, hdeg⟩

/-- Explicit rank-`q` ramified uniformizer extension `R[ϖ] / (ϖ^q - π)` over any commutative ring
`R`. -/
abbrev RamifiedUniformizerExt (R : Type*) [CommRing R] (π : R) (q : ℕ) : Type _ :=
  R[X] ⧸ Ideal.span ({ramifiedPoly R π q} : Set R[X])

/-- Base embedding `R →+* R[ϖ] / (ϖ^q - π)`. -/
def ramifiedOfBase (R : Type*) [CommRing R] (π : R) (q : ℕ) :
    R →+* RamifiedUniformizerExt R π q :=
  (Ideal.Quotient.mk _).comp Polynomial.C

/-- Extracted `q`-th root uniformizer `ϖ ∈ R[ϖ] / (ϖ^q - π)`. -/
def ramifiedVarpi (R : Type*) [CommRing R] (π : R) (q : ℕ) :
    RamifiedUniformizerExt R π q :=
  Ideal.Quotient.mk _ Polynomial.X

theorem ramifiedVarpi_pow_eq {R : Type*} [CommRing R] (π : R) (q : ℕ) :
    (ramifiedVarpi R π q) ^ q = ramifiedOfBase R π q π := by
  have hmem : ramifiedPoly R π q ∈ Ideal.span ({ramifiedPoly R π q} : Set R[X]) :=
    Ideal.subset_span (Set.mem_singleton _)
  have hzero : Ideal.Quotient.mk (Ideal.span ({ramifiedPoly R π q} : Set R[X]))
      (ramifiedPoly R π q) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  unfold ramifiedPoly at hzero
  rw [map_sub, map_pow] at hzero
  exact sub_eq_zero.mp hzero

/-- Strict injectivity of `R →+* R[ϖ] / (ϖ^q - π)` for every `q ≥ 1`. -/
theorem ramifiedOfBase_injective {R : Type*} [CommRing R] [Nontrivial R]
    (π : R) {q : ℕ} (hq : 1 ≤ q) :
    Function.Injective (ramifiedOfBase R π q) := by
  obtain ⟨hmon, _, hdeg⟩ := ramifiedPoly_monic_and_degree π hq
  intro r₁ r₂ hr
  have hsub : Ideal.Quotient.mk (Ideal.span ({ramifiedPoly R π q} : Set R[X]))
      (Polynomial.C (r₁ - r₂)) = 0 := by
    rw [map_sub, map_sub]
    change ramifiedOfBase R π q r₁ - ramifiedOfBase R π q r₂ = 0
    rw [hr, sub_self]
  have hdvd : ramifiedPoly R π q ∣ Polynomial.C (r₁ - r₂) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
  have hrem0 : Polynomial.C (r₁ - r₂) %ₘ ramifiedPoly R π q = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hdvd
  have hrem_self : Polynomial.C (r₁ - r₂) %ₘ ramifiedPoly R π q = Polynomial.C (r₁ - r₂) := by
    refine (Polynomial.div_modByMonic_unique 0 (Polynomial.C (r₁ - r₂)) hmon ⟨?_, ?_⟩).2
    · simp
    · rw [hdeg]
      have h0q : ((0 : ℕ) : WithBot ℕ) < (q : WithBot ℕ) :=
        WithBot.coe_lt_coe.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
      exact lt_of_le_of_lt Polynomial.degree_C_le h0q
  have hC0 : Polynomial.C (r₁ - r₂) = 0 := hrem_self.symm.trans hrem0
  have hc := congrArg (fun p : R[X] => p.coeff 0) hC0
  simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at hc
  exact sub_eq_zero.mp hc

/-- Functorial ring homomorphism `V[ϖ]/(ϖ^q - πV) →+* K[ϖ]/(ϖ^q - ι πV)` induced by `ι : V →+* K`. -/
def ramifiedMapExt {V K : Type*} [CommRing V] [CommRing K] (ι : V →+* K)
    (πV : V) (q : ℕ) :
    RamifiedUniformizerExt V πV q →+* RamifiedUniformizerExt K (ι πV) q :=
  Ideal.Quotient.lift (Ideal.span ({ramifiedPoly V πV q} : Set V[X]))
    ((Ideal.Quotient.mk (Ideal.span ({ramifiedPoly K (ι πV) q} : Set K[X]))).comp
      (Polynomial.mapRingHom ι))
    (fun p hp => by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
      simp only [RingHom.comp_apply, map_mul]
      have hpoly : Polynomial.mapRingHom ι (ramifiedPoly V πV q) = ramifiedPoly K (ι πV) q := by
        simp [ramifiedPoly]
      rw [hpoly]
      have hz : Ideal.Quotient.mk (Ideal.span ({ramifiedPoly K (ι πV) q} : Set K[X]))
          (ramifiedPoly K (ι πV) q) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [hz, zero_mul])

/-- When `ι : V →+* K` is injective and `q ≥ 1`, `ramifiedMapExt ι πV q` is injective. -/
theorem ramifiedMapExt_injective {V K : Type*} [CommRing V] [Nontrivial V]
    [CommRing K] {ι : V →+* K} (hι : Function.Injective ι) (πV : V) {q : ℕ} (hq : 1 ≤ q) :
    Function.Injective (ramifiedMapExt ι πV q) := by
  have : Nontrivial K :=
    ⟨⟨0, 1, fun h => zero_ne_one (hι ((map_zero ι).trans (h.trans (map_one ι).symm)))⟩⟩
  obtain ⟨hmonV, _, hdegV⟩ := ramifiedPoly_monic_and_degree πV hq
  obtain ⟨hmonK, _, hdegK⟩ := ramifiedPoly_monic_and_degree (ι πV) hq
  have hker : ∀ x : RamifiedUniformizerExt V πV q, ramifiedMapExt ι πV q x = 0 → x = 0 := by
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hmk0 : Ideal.Quotient.mk (Ideal.span ({ramifiedPoly K (ι πV) q} : Set K[X]))
        (Polynomial.map ι f) = 0 := hx
    have hdvdK : ramifiedPoly K (ι πV) q ∣ Polynomial.map ι f :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
    have hremK0 : Polynomial.map ι f %ₘ ramifiedPoly K (ι πV) q = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hmonK).mpr hdvdK
    have hmap_rem : Polynomial.map ι f %ₘ ramifiedPoly K (ι πV) q =
        Polynomial.map ι (f %ₘ ramifiedPoly V πV q) := by
      refine (Polynomial.div_modByMonic_unique
        (Polynomial.map ι (f /ₘ ramifiedPoly V πV q))
        (Polynomial.map ι (f %ₘ ramifiedPoly V πV q)) hmonK ⟨?_, ?_⟩).2
      · have hdiv := Polynomial.modByMonic_add_div f (ramifiedPoly V πV q)
        have hm := congrArg (Polynomial.map ι) hdiv
        have hpoly : Polynomial.map ι (ramifiedPoly V πV q) = ramifiedPoly K (ι πV) q := by
          simp [ramifiedPoly]
        simpa only [Polynomial.map_add, Polynomial.map_mul, hpoly] using hm
      · rw [hdegK]
        exact lt_of_le_of_lt Polynomial.degree_map_le
          (hdegV ▸ Polynomial.degree_modByMonic_lt f hmonV)
    have hremV0 : f %ₘ ramifiedPoly V πV q = 0 :=
      Polynomial.map_injective ι hι
        ((hmap_rem.symm.trans hremK0).trans (Polynomial.map_zero ι).symm)
    have hdvdV : ramifiedPoly V πV q ∣ f :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hmonV).mp hremV0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvdV)
  intro x y hxy
  have h0 : ramifiedMapExt ι πV q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hker (x - y) h0)

/-- Whenever `π` is invertible in `K`, the extracted `q`-th root `ϖ` (`q ≥ 1`) is an explicit unit
in `RamifiedUniformizerExt K π q` satisfying `ϖ^q = ofBase π`. -/
def ramifiedVarpiUnit {K : Type*} [CommRing K] (πK : Kˣ) {q : ℕ} (hq : 1 ≤ q) :
    (RamifiedUniformizerExt K (↑πK) q)ˣ where
  val := ramifiedVarpi K (↑πK) q
  inv := ramifiedOfBase K (↑πK) q (↑(πK⁻¹)) * (ramifiedVarpi K (↑πK) q) ^ (q - 1)
  val_inv := by
    have hsub : 1 + (q - 1) = q := by omega
    calc
      ramifiedVarpi K (↑πK) q *
          (ramifiedOfBase K (↑πK) q (↑(πK⁻¹)) * (ramifiedVarpi K (↑πK) q) ^ (q - 1))
        = ramifiedOfBase K (↑πK) q (↑(πK⁻¹)) *
            ((ramifiedVarpi K (↑πK) q) ^ 1 * (ramifiedVarpi K (↑πK) q) ^ (q - 1)) := by
          rw [pow_one]; ring
      _ = ramifiedOfBase K (↑πK) q (↑(πK⁻¹)) * (ramifiedVarpi K (↑πK) q) ^ q := by
          rw [← pow_add, hsub]
      _ = ramifiedOfBase K (↑πK) q (↑(πK⁻¹) * ↑πK) := by
          rw [ramifiedVarpi_pow_eq, map_mul]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  inv_val := by
    have hsub : (q - 1) + 1 = q := by omega
    calc
      (ramifiedOfBase K (↑πK) q (↑(πK⁻¹)) * (ramifiedVarpi K (↑πK) q) ^ (q - 1)) *
          ramifiedVarpi K (↑πK) q
        = ramifiedOfBase K (↑πK) q (↑(πK⁻¹)) *
            ((ramifiedVarpi K (↑πK) q) ^ (q - 1) * (ramifiedVarpi K (↑πK) q) ^ 1) := by
          rw [pow_one, mul_assoc]
      _ = ramifiedOfBase K (↑πK) q (↑(πK⁻¹)) * (ramifiedVarpi K (↑πK) q) ^ q := by
          rw [← pow_add, hsub]
      _ = ramifiedOfBase K (↑πK) q (↑(πK⁻¹) * ↑πK) := by
          rw [ramifiedVarpi_pow_eq, map_mul]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]

/-- Canonical residue extension `V[ϖ] / (ϖ^q - πV) →+* L` (`q ≥ 1`) sending `ϖ ↦ 0` and
restricting to `res : V →+* L` on `V` whenever `res πV = 0` (leaving the residue field `L`
unchanged!). -/
def ramifiedResidueLift {V L : Type*} [CommRing V] [CommRing L]
    (res : V →+* L) {πV : V} (hres_pi : res πV = 0) {q : ℕ} (hq : 1 ≤ q) :
    RamifiedUniformizerExt V πV q →+* L :=
  Ideal.Quotient.lift (Ideal.span ({ramifiedPoly V πV q} : Set V[X]))
    (Polynomial.eval₂RingHom res 0)
    (fun p hp => by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul]
      have hz : Polynomial.eval₂RingHom res 0 (ramifiedPoly V πV q) = 0 := by
        unfold ramifiedPoly
        simp [zero_pow (by omega : q ≠ 0), hres_pi]
      rw [hz, zero_mul])

/-- Standard `ℤ`-valued discrete valuation bridge `(V ↪ K, πV, res : V →+* L, ord : K → ℤ)`
requiring **no pre-existing fractional-slope uniformizers** in `K`: every nonzero `x ∈ K` factors
as `πK^(ord x) * ι u` with `u ∈ V` and `res u ≠ 0`. -/
structure IntDVRBridge (K V L : Type*) [CommRing K] [CommRing V] [Field L] where
  ι : V →+* K
  ι_injective : Function.Injective ι
  res : V →+* L
  πV : V
  res_πV : res πV = 0
  πK : Kˣ
  val_πK : (↑πK : K) = ι πV
  ord : K → ℤ
  factor_unit : ∀ {x : K}, x ≠ 0 →
    ∃ u : V, x = (↑(πK ^ (ord x)) : K) * ι u ∧ res u ≠ 0

/-- **Unramified `ℤ`-Valued DVR Four-Polygon Laurent Pole Elimination (Discharging Fractional
Slopes Constructively)**:
over any standard `ℤ`-valued discrete valuation bridge `IntDVRBridge K V L` (with *no* rational-slope
uniformizers assumed in `K`), for any six Laurent series `g₀, ..., g₅ ∈ K⟦ℤ⟧` satisfying Bar `03`
and Bar `12` `FrickeEq9`, `ℤ`-nonnegative valuations on `m ≥ 0`, strictly positive `ℤ`-valuations
`1 ≤ ord` on any negative-order pole terms, and 4-variable `F`-algebraic independence of
`(res(c₀ 0), ..., res(c₀ 3))`, constructing `RamifiedUniformizerExt K (↑πK) kMin` at the exact
minimizing pole denominator `q = kMin ≥ 1` eliminates all poles in `K` itself
(`∀ j : Fin 6, ∀ m < 0, (g j).coeff m = 0`). -/
theorem int_dvr_four_polygon_laurent_no_poles
    {F K V L : Type*} [Field F] [CharZero F] [CommRing K] [CommRing V]
    [Field L] [Algebra F L]
    (D : IntDVRBridge K V L)
    (g : Fin 6 → HahnSeries ℤ K)
    (c₀ : Fin 6 → V)
    (hbar03 : FrickeEq9 (g 0) (g 1) (g 0) (g 4))
    (hbar12 : FrickeEq9 (g 2) (g 3) (g 1) (g 5))
    (hc₀ : ∀ j : Fin 6, D.ι (c₀ j) = (g j).coeff 0)
    (hnonneg : ∀ (j : Fin 6) (m : ℤ), 0 ≤ m → (g j).coeff m ≠ 0 → 0 ≤ D.ord ((g j).coeff m))
    (hpole_pos : ∀ (j : Fin 6) (k : ℕ), 1 ≤ k →
      (g j).coeff (-(k : ℤ)) ≠ 0 → 1 ≤ D.ord ((g j).coeff (-(k : ℤ))))
    (hind4 : AlgebraicIndependent F
      ![D.res (c₀ 0), D.res (c₀ 1), D.res (c₀ 2), D.res (c₀ 3)]) :
    ∀ (j : Fin 6) (m : ℤ), m < 0 → (g j).coeff m = 0 := by
  classical
  have : Nontrivial V :=
    ⟨⟨0, 1, fun h => zero_ne_one ((map_zero D.res).symm.trans ((congrArg D.res h).trans (map_one D.res)))⟩⟩
  have : Nontrivial K :=
    ⟨⟨0, 1, fun h => zero_ne_one (D.ι_injective ((map_zero D.ι).trans (h.trans (map_one D.ι).symm)))⟩⟩
  intro j₀ m₀ hm₀_neg
  by_contra hm₀_ne
  let k₀ : ℕ := (-m₀).toNat
  have hk₀_ge : 1 ≤ k₀ := by omega
  have hm₀_eq : m₀ = -(k₀ : ℤ) := by omega
  have hk₀_ne : (g j₀).coeff (-(k₀ : ℤ)) ≠ 0 := by rwa [← hm₀_eq]
  let Kmax : ℕ := Finset.univ.sup (fun j : Fin 6 => (-(g j).order).toNat)
  have hk_bound : ∀ (j : Fin 6) (k : ℕ), (g j).coeff (-(k : ℤ)) ≠ 0 → k ≤ Kmax := by
    intro j k hne
    have hord_le : (g j).order ≤ -(k : ℤ) := HahnSeries.order_le_of_coeff_ne_zero hne
    have hk_le_j : k ≤ (-(g j).order).toNat := by omega
    exact le_trans hk_le_j (Finset.le_sup (f := fun i : Fin 6 => (-(g i).order).toNat)
      (Finset.mem_univ j))
  let S : Finset (Fin 6 × ℕ) :=
    (Finset.univ ×ˢ Finset.range (Kmax + 1)).filter
      (fun p => 1 ≤ p.2 ∧ (g p.1).coeff (-(p.2 : ℤ)) ≠ 0)
  have hmem₀ : (j₀, k₀) ∈ S := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, hk₀_ge, hk₀_ne⟩
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hk_bound j₀ k₀ hk₀_ne)
  obtain ⟨pMin, β, hpMin, hβ, hslopes, hmin_zero, hpos_shift⟩ :=
    exists_newton_slope_minimizer S ⟨(j₀, k₀), hmem₀⟩
      (fun p => p.2)
      (fun p => (D.ord ((g p.1).coeff (-(p.2 : ℤ))) : ℚ))
      (fun p hp => (Finset.mem_filter.mp hp).2.1)
      (fun p hp => by
        have h1 := hpole_pos p.1 p.2 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
        exact_mod_cast lt_of_lt_of_le Int.zero_lt_one h1)
  let q : ℕ := pMin.2
  have hq : 1 ≤ q := (Finset.mem_filter.mp hpMin).2.1
  let pNum : ℤ := D.ord ((g pMin.1).coeff (-(q : ℤ)))
  have hpNum_pos : 1 ≤ pNum :=
    hpole_pos pMin.1 q hq (Finset.mem_filter.mp hpMin).2.2
  have hβ_eq : (q : ℚ) * β = (pNum : ℚ) := by
    change (pMin.2 : ℚ) * β = (D.ord ((g pMin.1).coeff (-(pMin.2 : ℤ))) : ℚ)
    linarith [hmin_zero]
  let Vq := RamifiedUniformizerExt V D.πV q
  let Kq := RamifiedUniformizerExt K (D.ι D.πV) q
  let ιq : Vq →+* Kq := ramifiedMapExt D.ι D.πV q
  have hιq_inj : Function.Injective ιq := ramifiedMapExt_injective D.ι_injective D.πV hq
  let resq : Vq →+* L := ramifiedResidueLift D.res D.res_πV hq
  let ofK : K →+* Kq := ramifiedOfBase K (D.ι D.πV) q
  let πKq_unit : Kˣ := Units.copy D.πK (D.ι D.πV) D.val_πK.symm _ rfl
  let ϖ₁ : Kqˣ := ramifiedVarpiUnit πKq_unit hq
  let ϖ : Kqˣ := ϖ₁ ^ pNum
  have hϖ₁_q : ϖ₁ ^ (q : ℤ) = Units.map ofK.toMonoidHom πKq_unit := by
    apply Units.ext
    change (ramifiedVarpi K (D.ι D.πV) q) ^ q = ofK (D.ι D.πV)
    exact ramifiedVarpi_pow_eq (D.ι D.πV) q
  have hιq_base : ∀ v : V, ιq (ramifiedOfBase V D.πV q v) = ofK (D.ι v) := by
    intro v
    dsimp only [ιq, ofK, ramifiedMapExt, ramifiedOfBase, RingHom.comp_apply]
    rw [Ideal.Quotient.lift_mk]
    simp
  have hιq_varpi : ιq (ramifiedVarpi V D.πV q) = (↑ϖ₁ : Kq) := by
    dsimp only [ιq, ϖ₁, πKq_unit, ramifiedVarpiUnit, ramifiedMapExt, ramifiedVarpi]
    rw [Ideal.Quotient.lift_mk]
    simp; rfl
  let gq : Fin 6 → HahnSeries ℤ Kq := fun j => hahnMapRingHom ofK (g j)
  have hmem_all : ∀ (j : Fin 6) (n : ℤ),
      ∃ r : Vq, ιq r = (rescaleLaurentRingHom ϖ (gq j)).coeff n ∧
        (0 < n → resq r = 0) ∧
        (n = 0 → r = ramifiedOfBase V D.πV q (c₀ j)) ∧
        (j = pMin.1 ∧ n = -(q : ℤ) → resq r ≠ 0) := by
    intro j n
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨ramifiedOfBase V D.πV q (c₀ j), ?_, fun h => absurd h (lt_irrefl 0),
        fun _ => rfl, ?_⟩
      · change ιq (ramifiedOfBase V D.πV q (c₀ j)) =
          (↑(ϖ ^ (0 : ℤ)) : Kq) * ofK ((g j).coeff 0)
        rw [zpow_zero, Units.val_one, one_mul, ← hc₀ j]
        exact hιq_base (c₀ j)
      · rintro ⟨_, h0eq⟩
        omega
    · by_cases hx0 : (g j).coeff n = 0
      · refine ⟨0, ?_, fun _ => map_zero resq, fun h => absurd h hn0, ?_⟩
        · change ιq 0 = (↑(ϖ ^ n) : Kq) * ofK ((g j).coeff n)
          rw [map_zero, hx0, map_zero, mul_zero]
        · rintro ⟨rfl, rfl⟩
          exact absurd hx0 (Finset.mem_filter.mp hpMin).2.2
      · obtain ⟨u, hu_eq, hu_res⟩ := D.factor_unit hx0
        let E : ℤ := (q : ℤ) * D.ord ((g j).coeff n) + n * pNum
        have hE_rat : (E : ℚ) =
            (q : ℚ) * ((D.ord ((g j).coeff n) : ℚ) + (n : ℚ) * β) := by
          dsimp only [E]
          push_cast
          rw [← hβ_eq]
          ring
        have hE_nonneg : 0 ≤ E := by
          have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
          have hsum_nonneg : 0 ≤ (D.ord ((g j).coeff n) : ℚ) + (n : ℚ) * β := by
            by_cases hnpos : 0 < n
            · let mNat : ℕ := n.toNat
              have hmNat_ge : 1 ≤ mNat := by omega
              have hmNat_eq : (mNat : ℚ) = (n : ℚ) := by
                have : (mNat : ℤ) = n := by omega
                exact_mod_cast this
              rw [← hmNat_eq]
              exact le_of_lt (hpos_shift mNat (D.ord ((g j).coeff n) : ℚ) hmNat_ge
                (by exact_mod_cast hnonneg j n (le_of_lt hnpos) hx0))
            · have hnneg : n < 0 := lt_of_le_of_ne (le_of_not_gt hnpos) hn0
              let k : ℕ := (-n).toNat
              have hk_ge : 1 ≤ k := by omega
              have hn_eq : n = -(k : ℤ) := by omega
              have hjk_mem : (j, k) ∈ S := by
                have hx_neg : (g j).coeff (-(k : ℤ)) ≠ 0 := by rwa [← hn_eq]
                refine Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, hk_ge, hx_neg⟩
                rw [Finset.mem_range]
                exact Nat.lt_succ_of_le (hk_bound j k hx_neg)
              have hs := hslopes (j, k) hjk_mem
              dsimp only at hs
              rw [hn_eq]
              push_cast
              linarith
          have hEq_nonneg : (0 : ℚ) ≤ (E : ℚ) := by
            rw [hE_rat]
            exact mul_nonneg (le_of_lt hq_pos) hsum_nonneg
          exact_mod_cast hEq_nonneg
        let eNat : ℕ := E.toNat
        have heNat_eq : (eNat : ℤ) = E := Int.toNat_of_nonneg hE_nonneg
        let r : Vq := (ramifiedVarpi V D.πV q) ^ eNat * ramifiedOfBase V D.πV q u
        refine ⟨r, ?_, ?_, fun h => absurd h hn0, ?_⟩
        · change ιq ((ramifiedVarpi V D.πV q) ^ eNat * ramifiedOfBase V D.πV q u) =
            (↑(ϖ ^ n) : Kq) * ofK ((g j).coeff n)
          have hmap_r : ιq ((ramifiedVarpi V D.πV q) ^ eNat * ramifiedOfBase V D.πV q u) =
              (↑(ϖ₁ ^ (eNat : ℤ)) : Kq) * ofK (D.ι u) := by
            rw [map_mul, map_pow, zpow_natCast, Units.val_pow_eq_pow_val, hιq_varpi, hιq_base]
          rw [hmap_r, heNat_eq, hu_eq, map_mul]
          have hpow_pi : ofK (↑(D.πK ^ D.ord ((g j).coeff n)) : K) =
              (↑((ϖ₁ ^ (q : ℤ)) ^ D.ord ((g j).coeff n)) : Kq) := by
            rw [hϖ₁_q]
            have h1 : ofK (↑(D.πK ^ D.ord ((g j).coeff n)) : K) =
                ((Units.map ofK.toMonoidHom (D.πK ^ D.ord ((g j).coeff n)) : Kqˣ) : Kq) := rfl
            rw [h1, map_zpow]
            have hunit_eq : Units.map ofK.toMonoidHom D.πK =
                Units.map ofK.toMonoidHom πKq_unit := by
              apply Units.ext
              change ofK (↑D.πK) = ofK (D.ι D.πV)
              rw [D.val_πK]
            rw [hunit_eq]
          have hexp_eq : (↑(ϖ ^ n) : Kq) *
              (↑((ϖ₁ ^ (q : ℤ)) ^ D.ord ((g j).coeff n)) : Kq) =
              (↑(ϖ₁ ^ E) : Kq) := by
            dsimp only [ϖ, E]
            rw [← zpow_mul, ← zpow_mul, ← Units.val_mul, ← zpow_add]
            congr 2
            ring
          rw [hpow_pi, ← mul_assoc, hexp_eq]
        · intro hnpos
          have he_pos : 1 ≤ eNat := by
            have h1 : 1 ≤ n := hnpos
            have hord0 : 0 ≤ D.ord ((g j).coeff n) := hnonneg j n (le_of_lt hnpos) hx0
            have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
            have hnp : 1 ≤ n * pNum := by nlinarith
            have hqord : 0 ≤ (q : ℤ) * D.ord ((g j).coeff n) := mul_nonneg hq0 hord0
            have hE1 : 1 ≤ E := by dsimp only [E]; linarith
            omega
          dsimp only [r]
          rw [map_mul, map_pow]
          have hres_varpi : resq (ramifiedVarpi V D.πV q) = 0 := by
            change Polynomial.eval₂RingHom D.res 0 Polynomial.X = 0
            simp
          rw [hres_varpi, zero_pow (by omega : eNat ≠ 0), zero_mul]
        · rintro ⟨rfl, rfl⟩
          have hE0 : E = 0 := by
            dsimp only [E, pNum]
            ring
          have he0 : eNat = 0 := by omega
          dsimp only [r]
          rw [he0, pow_zero, one_mul]
          have hres_u : resq (ramifiedOfBase V D.πV q u) = D.res u := by
            change Polynomial.eval₂RingHom D.res 0 (Polynomial.C u) = D.res u
            simp
          rw [hres_u]
          exact hu_res
  let f : Fin 6 → HahnSeries ℤ Vq := fun j =>
    { coeff := fun n => Classical.choose (hmem_all j n)
      isPWO_support' := (rescaleLaurentRingHom ϖ (gq j)).isPWO_support.mono (fun n hn => by
        simp only [Function.mem_support, ne_eq] at hn ⊢
        intro hzero
        have hspec := (Classical.choose_spec (hmem_all j n)).1
        exact hn (hιq_inj ((hspec.trans hzero).trans (map_zero ιq).symm))) }
  have hf_map : ∀ j : Fin 6, hahnMapRingHom ιq (f j) = rescaleLaurentRingHom ϖ (gq j) := by
    intro j; ext n; exact (Classical.choose_spec (hmem_all j n)).1
  have pull_ιq : ∀ {x y z w : HahnSeries ℤ Vq},
      FrickeEq9 (hahnMapRingHom ιq x) (hahnMapRingHom ιq y)
        (hahnMapRingHom ιq z) (hahnMapRingHom ιq w) →
      FrickeEq9 x y z w := by
    intro x y z w hf
    unfold FrickeEq9 at hf ⊢
    dsimp only at hf ⊢
    apply hahnMapRingHom_injective hιq_inj
    simpa only [map_pow, map_add, map_sub, map_mul, map_ofNat] using hf
  have hf_bar03 : FrickeEq9 (f 0) (f 1) (f 0) (f 4) := by
    apply pull_ιq
    rw [hf_map 0, hf_map 1, hf_map 4]
    exact (hbar03.map (hahnMapRingHom ofK)).map (rescaleLaurentRingHom ϖ)
  have hf_bar12 : FrickeEq9 (f 2) (f 3) (f 1) (f 5) := by
    apply pull_ιq
    rw [hf_map 2, hf_map 3, hf_map 1, hf_map 5]
    exact (hbar12.map (hahnMapRingHom ofK)).map (rescaleLaurentRingHom ϖ)
  have hf_pos : ∀ m : ℤ, 0 < m →
      resq ((f 0).coeff m) = 0 ∧ resq ((f 1).coeff m) = 0 ∧ resq ((f 2).coeff m) = 0 ∧
        resq ((f 3).coeff m) = 0 ∧ resq ((f 4).coeff m) = 0 ∧ resq ((f 5).coeff m) = 0 :=
    fun m hm =>
      ⟨(Classical.choose_spec (hmem_all 0 m)).2.1 hm,
       (Classical.choose_spec (hmem_all 1 m)).2.1 hm,
       (Classical.choose_spec (hmem_all 2 m)).2.1 hm,
       (Classical.choose_spec (hmem_all 3 m)).2.1 hm,
       (Classical.choose_spec (hmem_all 4 m)).2.1 hm,
       (Classical.choose_spec (hmem_all 5 m)).2.1 hm⟩
  have hf_c0 : ∀ j : Fin 6, resq ((f j).coeff 0) = D.res (c₀ j) := by
    intro j
    have hfj0 : (f j).coeff 0 = ramifiedOfBase V D.πV q (c₀ j) :=
      (Classical.choose_spec (hmem_all j 0)).2.2.1 rfl
    rw [hfj0]
    change Polynomial.eval₂RingHom D.res 0 (Polynomial.C (c₀ j)) = D.res (c₀ j)
    simp
  have hf_ind4 : AlgebraicIndependent F
      ![resq ((f 0).coeff 0), resq ((f 1).coeff 0),
        resq ((f 2).coeff 0), resq ((f 3).coeff 0)] := by
    simpa only [hf_c0 0, hf_c0 1, hf_c0 2, hf_c0 3] using hind4
  have hno_poles :=
    global_four_polygon_rescaled_laurent_no_poles resq hf_bar03 hf_bar12 hf_pos hf_ind4 q hq
  have hmin_ne : resq ((f pMin.1).coeff (-(q : ℤ))) ≠ 0 :=
    (Classical.choose_spec (hmem_all pMin.1 (-(q : ℤ)))).2.2.2 ⟨rfl, rfl⟩
  have hmin_zero_res : resq ((f pMin.1).coeff (-(q : ℤ))) = 0 := by
    rcases pMin with ⟨jMin, kMin⟩
    fin_cases jMin
    · exact hno_poles.1
    · exact hno_poles.2.1
    · exact hno_poles.2.2.1
    · exact hno_poles.2.2.2.1
    · exact hno_poles.2.2.2.2.1
    · exact hno_poles.2.2.2.2.2
  exact hmin_ne hmin_zero_res

end LaurentPoleRescaling

end TruthMines.SmoothPoincare4D

end
