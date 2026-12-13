/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TruthMines.SmoothPoincare4D.FrickeMatchingRigidity

/-!
# Global Three-Bar Matching Elimination, Rank-64 Étale Chart, and Degenerate Ruling Audit

This fourth pillar module of `TruthMines.SmoothPoincare4D` completes the global commutative-algebraic
elimination and sharpness audit connecting the single-bar Markoff-cubic `𝔸¹`-rigidity theorems of
`FrickeMatchingRigidity.lean` across all four polygon trace variables `(t₀, t₁, t₂, t₃)` and all
three product bars (`bar03`, `bar12`, `bar45`) of the December 2026 knot-free Khovanov skein
lasagna construction (Qiuyu Ren, Sections 4.1–4.3 and Section 8.3 Lemma 8.6):

1. **Degenerate Boundary `𝔸¹`-Ruling & Singular-Locus Audit (`DegenerateRulingAudit`)**:
   * `bar03_parabolic_A1_ruling` and `bar03_zero_trace_A1_ruling`: proves that when the single-leg
     discriminant `t₀ (t₀ - 4)` vanishes (`P_a = P_d = 4` or `P_a = P_d = 0`), the Bar-`03`
     squared-trace Fricke equation admits **explicit non-constant degree-1 `𝔸¹`-lines**
     (`(4, X, 4, X)` and `(0, X, 0, 2 - X)`). Thus the transcendence-rank and leg-discriminant
     hypotheses in Lemma 8.5 / Definition 4.3 are strictly necessary.
   * `bar03_singular_locus_excluded_at_generic_pin` and
     `bar12_singular_locus_excluded_at_generic_pin`: proves that the singular locus `σ = 0` of
     Eq. (9) forces `P_d = P_a P_b (2 - P_a - P_b)` and is strictly disjoint from every
     algebraically independent pin on both tested bars.

2. **Rank-4 Single-Bar Projective Character Algebra & Jacobian Étaleness (`SingleBarMatchingChart`)**:
   * Constructs `QuadExt S α β` (`S[θ]/(θ² - α θ - β)`) and the rank-4 free `R`-algebra
     `SingleBarChart R a b t` (`c² = t`, `z² - a b z + a b (a + b - 2 - c) = 0`, Ren Lemma 4.2(1))
     with explicit `R`-linear basis equivalence `SingleBarChart R a b t ≃ₗ[R] (Fin 4 → R)`.
   * Proves `SingleBarChart.jacobian_mul_cofactor_eq` and `SingleBarChart.isUnit_jacobian_of_units`:
     the Jacobian determinant `J = 2 c (2 z - a b)` satisfies
     `J² · ((a - 4)(b - 4) - 8 - 4 c) = 4 a² b² t · barMatchingDiscriminant a b t` and is a unit
     whenever `2, a, b, t`, and `barMatchingDiscriminant a b t` are units.
   * Proves `SingleBarChart.hom_satisfies_frickeEq9`: any homomorphism into a field where `a, b ≠ 0`
     yields an explicit solution `P_ab = z² / (a b)` of Eq. (9).

3. **Rank-64 Global Three-Bar Matching Chart, Rational Witness, and Global Pin Field
   (`GlobalThreeBarMatchingChart`, Ren Lemma 4.2(2) & Definition 4.3)**:
   * Iterates `SingleBarChart` across `(t₀, t₁, t₀)`, `(t₂, t₃, t₁)`, and `(t₂, t₀, t₃)` to form
     `GlobalThreeBarChart R t₀ t₁ t₂ t₃`, free of rank `64` (`≃ₗ[R] (Fin 64 → R)`).
   * Exhibits an explicit pairwise-distinct rational point `(t₀, t₁, t₂, t₃) = (-1, -2, -3, -4)` in
     `ℚ⁴` where all leg traces, leg discriminants `t_i (t_i - 4)`, all `64` pants irreducibility
     factors, and all `3` bar discriminants are strictly nonvanishing
     (`rational_global_matching_chart_witness`).
   * Proves `exists_global_three_bar_pin_field`: over any field `F` with `(16 : F) ≠ 0`, extracts a
     residue field extension `L / F` of the rank-64 chart over `F(t₀, t₁, t₂, t₃)` in which
     `(t₀, t₁, t₂, t₃)` remain jointly algebraically independent over `F`, all three bars `03`,
     `12`, `45` simultaneously satisfy Eq. (9), and every denominator in `Den_Z` is nonzero.

4. **Two-Stage Global Constancy Cascade (`GlobalConstancyCascade`, Ren Lemma 8.6)**:
   * `global_four_polygon_sweep_family_constant`: combines Bar-`03` constancy (Stage 1, forcing
     `T₀` and `T₁` constant) with Bar-`12` constancy (Stage 2, using the deduced constancy of `T₁`
     to force `T₂` and `T₃` constant), proving that all four polygon polynomial families and both
     product-loop families are simultaneously constant.
-/

namespace TruthMines.SmoothPoincare4D

universe u

open Polynomial

noncomputable section

/-! ## Section 1: Sharpness Audit — Degenerate Boundary `𝔸¹`-Rulings and `σ = 0` Exclusion -/

section DegenerateRulingAudit

/-- Squared-trace `PGL₂` Fricke relation `((P_a + P_b + P_ab - 2)² + P_a P_b P_ab - P_d)² =
4 (P_a + P_b + P_ab - 2)² P_a P_b P_ab` (Ren Section 8.2 Equation (9)). -/
def FrickeEq9 {R : Type*} [CommRing R] (P_a P_b P_d P_ab : R) : Prop :=
  let σ := P_a + P_b + P_ab - 2
  (σ ^ 2 + P_a * P_b * P_ab - P_d) ^ 2 = 4 * σ ^ 2 * P_a * P_b * P_ab

/-- **Sharpness Witness 1 (Parabolic Boundary `P_a = P_d = 4` `𝔸¹`-Ruling on Bar `03`)**:
When `t₀ = 4` (so the leg discriminant `t₀ (t₀ - 4)` vanishes), Bar `03` (`P_d = P_a`) admits the
explicit non-constant degree-`1` polynomial family `(P_a, P_b, P_d, P_ab) = (4, X, 4, X) ∈ R[X]⁴`
solving `FrickeEq9`. -/
theorem bar03_parabolic_A1_ruling (R : Type*) [CommRing R] [Nontrivial R] :
    FrickeEq9 (4 : R[X]) X 4 X ∧
      (4 : R[X]) = 4 ∧
      (X : R[X]).natDegree = 1 := by
  refine ⟨?_, rfl, Polynomial.natDegree_X⟩
  unfold FrickeEq9
  dsimp only
  ring

/-- **Sharpness Witness 2 (Zero-Trace Singular `σ = 0` `𝔸¹`-Ruling on Bar `03`)**:
When `t₀ = 0` (the other root of `t₀ (t₀ - 4) = 0`), Bar `03` (`P_d = P_a`) admits the explicit
non-constant degree-`1` polynomial family `(P_a, P_b, P_d, P_ab) = (0, X, 0, 2 - X) ∈ R[X]⁴` lying
entirely inside the singular locus `σ = P_a + P_b + P_ab - 2 = 0` of `FrickeEq9`. -/
theorem bar03_zero_trace_A1_ruling (R : Type*) [CommRing R] [Nontrivial R] :
    FrickeEq9 (0 : R[X]) X 0 (2 - X) ∧
      ((0 : R[X]) + X + (2 - X) - 2 = 0) ∧
      (X : R[X]).natDegree = 1 := by
  refine ⟨?_, by ring, Polynomial.natDegree_X⟩
  unfold FrickeEq9
  dsimp only
  ring

/-- Any point on the singular locus `σ = P_a + P_b + P_ab - 2 = 0` of `FrickeEq9` over an integral
domain satisfies the cubic elimination `P_d = P_a P_b (2 - P_a - P_b)`. -/
theorem frickeEq9_pd_eq_of_sigma_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {P_a P_b P_d P_ab : R}
    (hfricke : FrickeEq9 P_a P_b P_d P_ab)
    (hσ : P_a + P_b + P_ab - 2 = 0) :
    P_d = P_a * P_b * (2 - P_a - P_b) := by
  unfold FrickeEq9 at hfricke
  dsimp only at hfricke
  rw [hσ] at hfricke
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero,
    zero_mul] at hfricke
  have hsub : P_a * P_b * P_ab - P_d = 0 := sq_eq_zero_iff.mp hfricke
  have hPab : P_ab = 2 - P_a - P_b := by linear_combination hσ
  rw [hPab] at hsub
  linear_combination -hsub

/-- **Exclusion of the Singular Locus `σ = 0` at Any Generic Bar-`03` Pin**:
If `(P_a, P_b)` are algebraically independent over `F`, no solution `(P_a, P_b, P_a, P_ab)` of
`FrickeEq9` can satisfy `P_a + P_b + P_ab - 2 = 0`. -/
theorem bar03_singular_locus_excluded_at_generic_pin
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    {P_a P_b P_ab : L}
    (hfricke : FrickeEq9 P_a P_b P_a P_ab)
    (hind : AlgebraicIndependent F ![P_a, P_b]) :
    P_a + P_b + P_ab - 2 ≠ 0 := by
  intro hσ
  have hrel := frickeEq9_pd_eq_of_sigma_eq_zero hfricke hσ
  let Q : MvPolynomial (Fin 2) F :=
    MvPolynomial.X 0 -
      MvPolynomial.X 0 * MvPolynomial.X 1 * (2 - MvPolynomial.X 0 - MvPolynomial.X 1)
  have hQ_eval : MvPolynomial.aeval ![P_a, P_b] Q = 0 := by
    simp only [Q, map_sub, map_mul, map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination hrel
  have hQ_zero : Q = 0 := (algebraicIndependent_iff.mp hind) Q hQ_eval
  have hev := congrArg (MvPolynomial.eval ![(1 : F), 0]) hQ_zero
  simp [Q] at hev

/-- **Exclusion of the Singular Locus `σ = 0` at Any Generic Bar-`12` Pin**:
If `(P_d, P_a, P_b)` are algebraically independent over `F`, no solution `(P_a, P_b, P_d, P_ab)` of
`FrickeEq9` can satisfy `P_a + P_b + P_ab - 2 = 0`. -/
theorem bar12_singular_locus_excluded_at_generic_pin
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    {P_a P_b P_d P_ab : L}
    (hfricke : FrickeEq9 P_a P_b P_d P_ab)
    (hind : AlgebraicIndependent F ![P_d, P_a, P_b]) :
    P_a + P_b + P_ab - 2 ≠ 0 := by
  intro hσ
  have hrel := frickeEq9_pd_eq_of_sigma_eq_zero hfricke hσ
  let Q : MvPolynomial (Fin 3) F :=
    MvPolynomial.X 0 -
      MvPolynomial.X 1 * MvPolynomial.X 2 * (2 - MvPolynomial.X 1 - MvPolynomial.X 2)
  have hQ_eval : MvPolynomial.aeval ![P_d, P_a, P_b] Q = 0 := by
    simp only [Q, map_sub, map_mul, map_ofNat, MvPolynomial.aeval_X]
    change P_d - P_a * P_b * (2 - P_a - P_b) = 0
    linear_combination hrel
  have hQ_zero : Q = 0 := (algebraicIndependent_iff.mp hind) Q hQ_eval
  have hev := congrArg (MvPolynomial.eval ![(1 : F), 0, 0]) hQ_zero
  simp [Q] at hev

/-- **Sharpness of 3-Variable Algebraic Independence on Bar `12` (`bar12_rank2_zero_leg_A1_ruling`)**:
On Bar `12` (`P_d` constant, not constrained to equal `P_a`), transcendence rank `2` of the
basepoint `(P_d(0), P_a(0), P_b(0))` is **not** sufficient for polynomial constancy when a leg
vanishes (`P_a = 0`): for *any* `u, v ∈ R`, the family
`P_a(t) = 0`, `P_b(t) = v + t`, `P_d(t) = u²`, `P_ab(t) = 2 + u - v - t`
satisfies `FrickeEq9 P_a P_b P_d P_ab` with `P_d.natDegree = 0` and `(P_b + P_a + P_ab - 2) = u`,
yet `P_b` has degree `1` even when `(u, v)` are algebraically independent over `F`. Hence the full
3-variable algebraic independence `AlgebraicIndependent F ![P_d(0), P_a(0), P_b(0)]` supplied by
`exists_global_three_bar_pin_field` is strictly necessary for Stage 2 of the constancy cascade. -/
theorem bar12_rank2_zero_leg_A1_ruling (R : Type*) [CommRing R] [Nontrivial R] (u v : R) :
    let P_a : R[X] := 0
    let P_b : R[X] := Polynomial.C v + Polynomial.X
    let P_d : R[X] := Polynomial.C (u ^ 2)
    let P_ab : R[X] := Polynomial.C (2 + u - v) - Polynomial.X
    FrickeEq9 P_a P_b P_d P_ab ∧
      P_d.natDegree = 0 ∧
      P_b.natDegree = 1 ∧
      P_d.eval 0 = u ^ 2 ∧
      P_a.eval 0 = 0 ∧
      P_b.eval 0 = v := by
  dsimp only
  refine ⟨?_, Polynomial.natDegree_C _, ?_, Polynomial.eval_C, Polynomial.eval_zero, ?_⟩
  · unfold FrickeEq9
    dsimp only
    have hsum :
        (0 : R[X]) + (Polynomial.C v + Polynomial.X) +
          (Polynomial.C (2 + u - v) - Polynomial.X) - 2 = Polynomial.C u := by
      have h1 :
          (0 : R[X]) + (Polynomial.C v + Polynomial.X) +
            (Polynomial.C (2 + u - v) - Polynomial.X) - 2 =
          Polynomial.C v + Polynomial.C (2 + u - v) - Polynomial.C 2 := by
        change (0 : R[X]) + (Polynomial.C v + Polynomial.X) +
            (Polynomial.C (2 + u - v) - Polynomial.X) - Polynomial.C 2 =
          Polynomial.C v + Polynomial.C (2 + u - v) - Polynomial.C 2
        ring
      rw [h1, ← map_add, ← map_sub]
      congr 1
      ring
    rw [hsum, ← map_pow]
    ring
  · compute_degree!
  · simp

/-- **Non-Degenerate Étale Rank-`2` `𝔸¹`-Ruling on Single Bar `12`**:
Even when *all* four traces, *all* three single-leg discriminants, and `barMatchingDiscriminant` are
nonzero at the basepoint, transcendence rank `2` of `(P_d(0), P_a(0), P_b(0))` does **not** force
constancy on an isolated Bar `12`: along the slice `P_a + P_b - 2 = u = √P_d`, setting
`P_a(X) = v + X`, `P_b(X) = 2 + u - v - X`, `P_d(X) = u²`, `P_ab(X) = P_a(X) · P_b(X)`
gives `σ = u + P_a P_b` and satisfies `FrickeEq9 P_a P_b P_d P_ab` over every commutative ring `R`,
with `P_d` constant, `P_a` of degree `1`, `P_ab` of degree `2` (over domains), and basepoint
`barMatchingDiscriminant (P_a(0)) (P_b(0)) (P_d(0)) = v (2 + u - v) (v (2 + u - v) - 8 u)`. -/
theorem bar12_nondegenerate_etale_rank2_A1_ruling (R : Type*) [CommRing R] [Nontrivial R]
    (u v : R) :
    let P_a : R[X] := Polynomial.C v + Polynomial.X
    let P_b : R[X] := Polynomial.C (2 + u - v) - Polynomial.X
    let P_d : R[X] := Polynomial.C (u ^ 2)
    let P_ab : R[X] := P_a * P_b
    FrickeEq9 P_a P_b P_d P_ab ∧
      P_d.natDegree = 0 ∧
      P_a.natDegree = 1 ∧
      P_a.eval 0 = v ∧
      P_b.eval 0 = 2 + u - v ∧
      P_d.eval 0 = u ^ 2 ∧
      P_ab.eval 0 = v * (2 + u - v) ∧
      barMatchingDiscriminant (P_a.eval 0) (P_b.eval 0) (P_d.eval 0) =
        v * (2 + u - v) * (v * (2 + u - v) - 8 * u) := by
  dsimp only
  have hev_a : (Polynomial.C v + Polynomial.X : R[X]).eval 0 = v := by simp
  have hev_b : (Polynomial.C (2 + u - v) - Polynomial.X : R[X]).eval 0 = 2 + u - v := by simp
  have hev_d : (Polynomial.C (u ^ 2) : R[X]).eval 0 = u ^ 2 := Polynomial.eval_C
  have hev_ab :
      ((Polynomial.C v + Polynomial.X) * (Polynomial.C (2 + u - v) - Polynomial.X) : R[X]).eval 0 =
        v * (2 + u - v) := by
    rw [Polynomial.eval_mul, hev_a, hev_b]
  refine ⟨?_, Polynomial.natDegree_C _, by compute_degree!, hev_a, hev_b, hev_d, hev_ab, ?_⟩
  · unfold FrickeEq9
    dsimp only
    have hsum :
        (Polynomial.C v + Polynomial.X : R[X]) +
          (Polynomial.C (2 + u - v) - Polynomial.X) - 2 = Polynomial.C u := by
      have h1 :
          (Polynomial.C v + Polynomial.X : R[X]) +
            (Polynomial.C (2 + u - v) - Polynomial.X) - 2 =
          Polynomial.C v + Polynomial.C (2 + u - v) - Polynomial.C 2 := by
        change (Polynomial.C v + Polynomial.X : R[X]) +
            (Polynomial.C (2 + u - v) - Polynomial.X) - Polynomial.C 2 =
          Polynomial.C v + Polynomial.C (2 + u - v) - Polynomial.C 2
        ring
      rw [h1, ← map_add, ← map_sub]
      congr 1
      ring
    have hsigma :
        (Polynomial.C v + Polynomial.X : R[X]) +
          (Polynomial.C (2 + u - v) - Polynomial.X) +
          (Polynomial.C v + Polynomial.X) * (Polynomial.C (2 + u - v) - Polynomial.X) - 2 =
        Polynomial.C u +
          (Polynomial.C v + Polynomial.X) * (Polynomial.C (2 + u - v) - Polynomial.X) := by
      linear_combination hsum
    rw [hsigma, map_pow]
    ring
  · rw [hev_a, hev_b, hev_d]
    unfold barMatchingDiscriminant
    ring

/-- **Generic Rank-`2` Étale Witness for Single Bar `12`**:
Over *every* field `F`, in the rank-`2` rational function field
`L = FractionRing (MvPolynomial (Fin 2) F)` with independent parameters `u = X₀, v = X₁`, the
non-constant ruling of `bar12_nondegenerate_etale_rank2_A1_ruling` has:
1. `AlgebraicIndependent F ![u, v]` while `(P_d(0), P_a(0), P_b(0))` satisfies
   `(P_a(0) + P_b(0) - 2)² = P_d(0)` (hence is **not** `F`-algebraically independent of rank `3`),
2. All four basepoint traces `P_a(0), P_b(0), P_d(0), P_ab(0)` nonzero,
3. All three basepoint leg discriminants `P(0)(P(0) - 4)` nonzero, and
4. Basepoint `barMatchingDiscriminant (P_a(0)) (P_b(0)) (P_d(0)) ≠ 0`.
Thus 3-variable algebraic independence in `bar12_sweep_polynomial_family_constant` is **strictly
sharp even on the full non-degenerate étale locus of a single Bar `12`** (whereas on the simultaneous
3-bar system, joint 4-variable independence of `(t₀, t₁, t₂, t₃)` supplies rank `3` on
`(t₁, t₂, t₃)` and excludes `(t₂ + t₃ - 2)² = t₁`). -/
theorem bar12_nondegenerate_etale_rank2_witness (F : Type*) [Field F] :
    let R₀ := MvPolynomial (Fin 2) F
    let L := FractionRing R₀
    let u : L := algebraMap R₀ L (MvPolynomial.X 0)
    let v : L := algebraMap R₀ L (MvPolynomial.X 1)
    let P_a : L[X] := Polynomial.C v + Polynomial.X
    let P_b : L[X] := Polynomial.C (2 + u - v) - Polynomial.X
    let P_d : L[X] := Polynomial.C (u ^ 2)
    let P_ab : L[X] := P_a * P_b
    AlgebraicIndependent F ![u, v] ∧
      ¬ AlgebraicIndependent F ![P_d.eval 0, P_a.eval 0, P_b.eval 0] ∧
      FrickeEq9 P_a P_b P_d P_ab ∧
      P_d.natDegree = 0 ∧
      P_a.natDegree = 1 ∧
      P_a.eval 0 ≠ 0 ∧ P_b.eval 0 ≠ 0 ∧ P_d.eval 0 ≠ 0 ∧ P_ab.eval 0 ≠ 0 ∧
      P_a.eval 0 * (P_a.eval 0 - 4) ≠ 0 ∧
      P_b.eval 0 * (P_b.eval 0 - 4) ≠ 0 ∧
      P_d.eval 0 * (P_d.eval 0 - 4) ≠ 0 ∧
      barMatchingDiscriminant (P_a.eval 0) (P_b.eval 0) (P_d.eval 0) ≠ 0 := by
  let R₀ := MvPolynomial (Fin 2) F
  let L := FractionRing R₀
  let ι : R₀ →+* L := algebraMap R₀ L
  have hι_inj : Function.Injective ι := IsFractionRing.injective R₀ L
  have hι_ne : ∀ P : R₀, P ≠ 0 → ι P ≠ 0 :=
    fun P hP h0 => hP (hι_inj (h0.trans (map_zero ι).symm))
  let u : L := ι (MvPolynomial.X 0)
  let v : L := ι (MvPolynomial.X 1)
  let P_a : L[X] := Polynomial.C v + Polynomial.X
  let P_b : L[X] := Polynomial.C (2 + u - v) - Polynomial.X
  let P_d : L[X] := Polynomial.C (u ^ 2)
  let P_ab : L[X] := P_a * P_b
  change AlgebraicIndependent F ![u, v] ∧
      ¬ AlgebraicIndependent F ![P_d.eval 0, P_a.eval 0, P_b.eval 0] ∧
      FrickeEq9 P_a P_b P_d P_ab ∧
      P_d.natDegree = 0 ∧
      P_a.natDegree = 1 ∧
      P_a.eval 0 ≠ 0 ∧ P_b.eval 0 ≠ 0 ∧ P_d.eval 0 ≠ 0 ∧ P_ab.eval 0 ≠ 0 ∧
      P_a.eval 0 * (P_a.eval 0 - 4) ≠ 0 ∧
      P_b.eval 0 * (P_b.eval 0 - 4) ≠ 0 ∧
      P_d.eval 0 * (P_d.eval 0 - 4) ≠ 0 ∧
      barMatchingDiscriminant (P_a.eval 0) (P_b.eval 0) (P_d.eval 0) ≠ 0
  have hrul := bar12_nondegenerate_etale_rank2_A1_ruling L u v
  dsimp only at hrul
  obtain ⟨hfr, hdeg_d, hdeg_a, hev_a, hev_b, hev_d, hev_ab, hdisc_eq⟩ := hrul
  have hind_uv : AlgebraicIndependent F ![u, v] := by
    have hX := MvPolynomial.algebraicIndependent_X (Fin 2) F
    have hmap := @AlgebraicIndependent.map' (Fin 2) F R₀ L MvPolynomial.X _ _ _ _ _
      hX (IsScalarTower.toAlgHom F R₀ L) hι_inj
    have heq : (IsScalarTower.toAlgHom F R₀ L ∘ MvPolynomial.X) = ![u, v] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hmap
  have hnot_ind3 : ¬ AlgebraicIndependent F ![P_d.eval 0, P_a.eval 0, P_b.eval 0] := by
    rw [hev_d, hev_a, hev_b]
    intro hind3
    let Q : MvPolynomial (Fin 3) F :=
      (MvPolynomial.X 1 + MvPolynomial.X 2 - 2) ^ 2 - MvPolynomial.X 0
    have hQ0 : MvPolynomial.aeval ![u ^ 2, v, 2 + u - v] Q = 0 := by
      simp only [Q, map_sub, map_add, map_pow, map_ofNat, MvPolynomial.aeval_X]
      change (v + (2 + u - v) - 2) ^ 2 - u ^ 2 = 0
      ring
    have hQz : Q = 0 := (algebraicIndependent_iff.mp hind3) Q hQ0
    have hev := congrArg (MvPolynomial.eval ![(1 : F), 1, 1]) hQz
    simp only [Q, map_sub, map_add, map_pow, map_ofNat, MvPolynomial.eval_X, map_zero] at hev
    norm_num at hev
  have hv_ne : v ≠ 0 := by
    refine hι_ne (MvPolynomial.X 1) (fun h => ?_)
    have hev := congrArg (MvPolynomial.eval ![(0 : F), 1]) h
    simp at hev
  have hb_ne : 2 + u - v ≠ 0 := by
    have himg : 2 + u - v = ι (2 + MvPolynomial.X 0 - MvPolynomial.X 1) := by
      simp only [u, v, map_sub, map_add, map_ofNat]
    rw [himg]
    refine hι_ne _ (fun h => ?_)
    have hev := congrArg (MvPolynomial.eval ![(0 : F), 1]) h
    simp only [map_sub, map_add, map_ofNat, MvPolynomial.eval_X, map_zero] at hev
    norm_num at hev
  have hd_ne : u ^ 2 ≠ 0 := by
    have himg : u ^ 2 = ι (MvPolynomial.X 0 ^ 2) := by simp [u]
    rw [himg]
    refine hι_ne _ (fun h => ?_)
    have hev := congrArg (MvPolynomial.eval ![(1 : F), 0]) h
    simp at hev
  have hab_ne : v * (2 + u - v) ≠ 0 := mul_ne_zero hv_ne hb_ne
  have hleg_a : v * (v - 4) ≠ 0 := by
    have himg : v * (v - 4) = ι (MvPolynomial.X 1 * (MvPolynomial.X 1 - 4)) := by
      simp only [v, map_mul, map_sub, map_ofNat]
    rw [himg]
    refine hι_ne _ (fun h => ?_)
    have hp := congrArg (fun p : F[X] => p.coeff 2)
      (congrArg (MvPolynomial.aeval ![(0 : F[X]), Polynomial.X]) h)
    simp only [map_mul, map_sub, map_ofNat, MvPolynomial.aeval_X,
      Matrix.cons_val_one, Matrix.cons_val_zero, map_zero, Polynomial.coeff_zero] at hp
    have hexp : (Polynomial.X * (Polynomial.X - 4) : F[X]) =
        Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X := by
      change Polynomial.X * (Polynomial.X - Polynomial.C 4) =
        Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X
      ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X] at hp
    norm_num at hp
  have hleg_b : (2 + u - v) * ((2 + u - v) - 4) ≠ 0 := by
    have himg : (2 + u - v) * ((2 + u - v) - 4) =
        ι ((2 + MvPolynomial.X 0 - MvPolynomial.X 1) *
          ((2 + MvPolynomial.X 0 - MvPolynomial.X 1) - 4)) := by
      simp only [u, v, map_mul, map_sub, map_add, map_ofNat]
    rw [himg]
    refine hι_ne _ (fun h => ?_)
    have hp := congrArg (fun p : F[X] => p.coeff 2)
      (congrArg (MvPolynomial.aeval ![Polynomial.X, (0 : F[X])]) h)
    simp only [map_mul, map_sub, map_add, map_ofNat, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
      Polynomial.coeff_zero] at hp
    have hexp : ((2 + Polynomial.X - 0) * ((2 + Polynomial.X - 0) - 4) : F[X]) =
        Polynomial.X ^ 2 - Polynomial.C 4 := by
      have h1 : ((2 + Polynomial.X - 0) * ((2 + Polynomial.X - 0) - 4) : F[X]) =
          Polynomial.X ^ 2 - 4 := by ring
      exact h1
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_of_ne_zero (by decide)] at hp
    norm_num at hp
  have hleg_d : u ^ 2 * (u ^ 2 - 4) ≠ 0 := by
    have himg : u ^ 2 * (u ^ 2 - 4) =
        ι (MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 ^ 2 - 4)) := by
      simp only [u, map_mul, map_sub, map_pow, map_ofNat]
    rw [himg]
    refine hι_ne _ (fun h => ?_)
    have hp := congrArg (fun p : F[X] => p.coeff 4)
      (congrArg (MvPolynomial.aeval ![Polynomial.X, (0 : F[X])]) h)
    simp only [map_mul, map_sub, map_pow, map_ofNat, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, map_zero, Polynomial.coeff_zero] at hp
    have hexp : (Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 4) : F[X]) =
        Polynomial.X ^ 4 - Polynomial.C 4 * Polynomial.X ^ 2 := by
      change Polynomial.X ^ 2 * (Polynomial.X ^ 2 - Polynomial.C 4) =
        Polynomial.X ^ 4 - Polynomial.C 4 * Polynomial.X ^ 2
      ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at hp
    norm_num at hp
  have hdisc_ne : v * (2 + u - v) * (v * (2 + u - v) - 8 * u) ≠ 0 := by
    have himg : v * (2 + u - v) * (v * (2 + u - v) - 8 * u) =
        ι (MvPolynomial.X 1 * (2 + MvPolynomial.X 0 - MvPolynomial.X 1) *
          (MvPolynomial.X 1 * (2 + MvPolynomial.X 0 - MvPolynomial.X 1) -
            8 * MvPolynomial.X 0)) := by
      simp only [u, v, map_mul, map_sub, map_add, map_ofNat]
    rw [himg]
    refine hι_ne _ (fun h => ?_)
    have hev := congrArg (MvPolynomial.eval ![(0 : F), 1]) h
    simp only [map_mul, map_sub, map_add, map_ofNat, MvPolynomial.eval_X, map_zero] at hev
    norm_num at hev
  refine ⟨hind_uv, hnot_ind3, hfr, hdeg_d, hdeg_a, ?_⟩
  dsimp only [P_a, P_b, P_d, P_ab]
  rw [hdisc_eq, hev_a, hev_b, hev_d, hev_ab]
  exact ⟨hv_ne, hb_ne, hd_ne, hab_ne, hleg_a, hleg_b, hleg_d, hdisc_ne⟩

end DegenerateRulingAudit

/-! ## Section 2: Monic Quadratic Extension Tower and Rank-4 Single-Bar Matching Chart -/

section SingleBarMatchingChart

/-- Monic quadratic ring extension `S[θ] / (θ² - α θ - β)` represented on `S × S` as
`re + im · θ`. -/
@[ext]
structure QuadExt (S : Type*) (α β : S) where
  re : S
  im : S
  deriving DecidableEq

namespace QuadExt

section RingStructure

variable {S : Type*} [CommRing S] {α β : S}

instance : Zero (QuadExt S α β) := ⟨⟨0, 0⟩⟩
instance : One (QuadExt S α β) := ⟨⟨1, 0⟩⟩
instance : Add (QuadExt S α β) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (QuadExt S α β) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (QuadExt S α β) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : SMul ℕ (QuadExt S α β) := ⟨fun n x => ⟨n • x.re, n • x.im⟩⟩
instance : SMul ℤ (QuadExt S α β) := ⟨fun n x => ⟨n • x.re, n • x.im⟩⟩
instance : Mul (QuadExt S α β) :=
  ⟨fun x y => ⟨x.re * y.re + β * x.im * y.im, x.re * y.im + x.im * y.re + α * x.im * y.im⟩⟩

@[simp] theorem zero_re : (0 : QuadExt S α β).re = 0 := rfl
@[simp] theorem zero_im : (0 : QuadExt S α β).im = 0 := rfl
@[simp] theorem one_re : (1 : QuadExt S α β).re = 1 := rfl
@[simp] theorem one_im : (1 : QuadExt S α β).im = 0 := rfl
@[simp] theorem add_re (x y : QuadExt S α β) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : QuadExt S α β) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : QuadExt S α β) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : QuadExt S α β) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : QuadExt S α β) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : QuadExt S α β) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : QuadExt S α β) :
    (x * y).re = x.re * y.re + β * x.im * y.im := rfl
@[simp] theorem mul_im (x y : QuadExt S α β) :
    (x * y).im = x.re * y.im + x.im * y.re + α * x.im * y.im := rfl

instance : CommRing (QuadExt S α β) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  mul_comm _ _ := by ext <;> simp <;> ring

@[simp] theorem ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadExt S α β).re = OfNat.ofNat n := by
  change (Nat.cast n : QuadExt S α β).re = Nat.cast n
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] theorem ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadExt S α β).im = 0 := by
  change (Nat.cast n : QuadExt S α β).im = 0
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

/-- Canonical inclusion `S →+* QuadExt S α β`. -/
def ofBase : S →+* QuadExt S α β where
  toFun s := ⟨s, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

@[simp] theorem ofBase_re (s : S) : (ofBase s : QuadExt S α β).re = s := rfl
@[simp] theorem ofBase_im (s : S) : (ofBase s : QuadExt S α β).im = 0 := rfl

instance : Algebra S (QuadExt S α β) :=
  ofBase.toAlgebra

@[simp] theorem smul_re (s : S) (x : QuadExt S α β) : (s • x).re = s * x.re := by
  change (ofBase s * x).re = s * x.re
  simp

@[simp] theorem smul_im (s : S) (x : QuadExt S α β) : (s • x).im = s * x.im := by
  change (ofBase s * x).im = s * x.im
  simp

instance [Nontrivial S] : Nontrivial (QuadExt S α β) :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg QuadExt.re h)⟩⟩

/-- The adjoined root `θ = ⟨0, 1⟩` satisfying `θ² = α θ + β`. -/
def gen : QuadExt S α β := ⟨0, 1⟩

@[simp] theorem gen_re : (gen : QuadExt S α β).re = 0 := rfl
@[simp] theorem gen_im : (gen : QuadExt S α β).im = 1 := rfl

theorem gen_sq :
    (gen : QuadExt S α β) ^ 2 = ofBase α * gen + ofBase β := by
  ext <;> simp [sq]

/-- Explicit `S`-linear isomorphism `QuadExt S α β ≃ₗ[S] (Fin 2 → S)` witnessing that
`QuadExt S α β` is free of rank `2` over `S`. -/
def basisEquiv : QuadExt S α β ≃ₗ[S] (Fin 2 → S) where
  toFun x := ![x.re, x.im]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun f := ⟨f 0, f 1⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

end RingStructure

end QuadExt

/-- **Rank-`4` Projective Single-Bar Matching Algebra (Ren Lemma 4.2(1), Equation (6))**:
`B(a, b, t) = R[c, z] / (c² - t, z² - a b z + a b (a + b - 2 - c))`, represented directly on the
free `R`-basis `{1, c, z, c z}` as `c0 + c1 · c + c2 · z + c3 · c z`. -/
@[ext]
structure SingleBarChart (R : Type*) (a b t : R) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  deriving DecidableEq

namespace SingleBarChart

variable {R : Type*} [CommRing R] {a b t : R}

instance : Zero (SingleBarChart R a b t) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (SingleBarChart R a b t) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (SingleBarChart R a b t) :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance : Neg (SingleBarChart R a b t) :=
  ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩⟩
instance : Sub (SingleBarChart R a b t) :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩
instance : SMul ℕ (SingleBarChart R a b t) :=
  ⟨fun n x => ⟨n • x.c0, n • x.c1, n • x.c2, n • x.c3⟩⟩
instance : SMul ℤ (SingleBarChart R a b t) :=
  ⟨fun n x => ⟨n • x.c0, n • x.c1, n • x.c2, n • x.c3⟩⟩
instance : Mul (SingleBarChart R a b t) :=
  ⟨fun x y =>
    let u := a * b
    let v := -(a * b * (a + b - 2))
    let p := x.c2 * y.c2 + t * x.c3 * y.c3
    let q := x.c2 * y.c3 + x.c3 * y.c2
    ⟨x.c0 * y.c0 + t * x.c1 * y.c1 + v * p + t * u * q,
     x.c0 * y.c1 + x.c1 * y.c0 + u * p + v * q,
     x.c0 * y.c2 + t * x.c1 * y.c3 + x.c2 * y.c0 + t * x.c3 * y.c1 + u * p,
     x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 + u * q⟩⟩

@[simp] theorem zero_c0 : (0 : SingleBarChart R a b t).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : SingleBarChart R a b t).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : SingleBarChart R a b t).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : SingleBarChart R a b t).c3 = 0 := rfl
@[simp] theorem one_c0 : (1 : SingleBarChart R a b t).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : SingleBarChart R a b t).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : SingleBarChart R a b t).c2 = 0 := rfl
@[simp] theorem one_c3 : (1 : SingleBarChart R a b t).c3 = 0 := rfl
@[simp] theorem add_c0 (x y : SingleBarChart R a b t) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem add_c1 (x y : SingleBarChart R a b t) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem add_c2 (x y : SingleBarChart R a b t) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem add_c3 (x y : SingleBarChart R a b t) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] theorem neg_c0 (x : SingleBarChart R a b t) : (-x).c0 = -x.c0 := rfl
@[simp] theorem neg_c1 (x : SingleBarChart R a b t) : (-x).c1 = -x.c1 := rfl
@[simp] theorem neg_c2 (x : SingleBarChart R a b t) : (-x).c2 = -x.c2 := rfl
@[simp] theorem neg_c3 (x : SingleBarChart R a b t) : (-x).c3 = -x.c3 := rfl
@[simp] theorem sub_c0 (x y : SingleBarChart R a b t) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] theorem sub_c1 (x y : SingleBarChart R a b t) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] theorem sub_c2 (x y : SingleBarChart R a b t) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] theorem sub_c3 (x y : SingleBarChart R a b t) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] theorem mul_c0 (x y : SingleBarChart R a b t) :
    (x * y).c0 = x.c0 * y.c0 + t * x.c1 * y.c1 +
      (-(a * b * (a + b - 2))) * (x.c2 * y.c2 + t * x.c3 * y.c3) +
      t * (a * b) * (x.c2 * y.c3 + x.c3 * y.c2) := rfl
@[simp] theorem mul_c1 (x y : SingleBarChart R a b t) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 +
      (a * b) * (x.c2 * y.c2 + t * x.c3 * y.c3) +
      (-(a * b * (a + b - 2))) * (x.c2 * y.c3 + x.c3 * y.c2) := rfl
@[simp] theorem mul_c2 (x y : SingleBarChart R a b t) :
    (x * y).c2 = x.c0 * y.c2 + t * x.c1 * y.c3 + x.c2 * y.c0 + t * x.c3 * y.c1 +
      (a * b) * (x.c2 * y.c2 + t * x.c3 * y.c3) := rfl
@[simp] theorem mul_c3 (x y : SingleBarChart R a b t) :
    (x * y).c3 = x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 +
      (a * b) * (x.c2 * y.c3 + x.c3 * y.c2) := rfl

instance : CommRing (SingleBarChart R a b t) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  mul_comm _ _ := by ext <;> simp <;> ring

@[simp] theorem ofNat_c0 (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : SingleBarChart R a b t).c0 = OfNat.ofNat n := by
  change (Nat.cast n : SingleBarChart R a b t).c0 = Nat.cast n
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] theorem ofNat_c1 (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : SingleBarChart R a b t).c1 = 0 := by
  change (Nat.cast n : SingleBarChart R a b t).c1 = 0
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] theorem ofNat_c2 (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : SingleBarChart R a b t).c2 = 0 := by
  change (Nat.cast n : SingleBarChart R a b t).c2 = 0
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] theorem ofNat_c3 (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : SingleBarChart R a b t).c3 = 0 := by
  change (Nat.cast n : SingleBarChart R a b t).c3 = 0
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

instance [Nontrivial R] : Nontrivial (SingleBarChart R a b t) :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg SingleBarChart.c0 h)⟩⟩

/-- Base inclusion `R →+* SingleBarChart R a b t`. -/
def ofBase (R : Type*) [CommRing R] (a b t : R) : R →+* SingleBarChart R a b t where
  toFun r := ⟨r, 0, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

@[simp] theorem ofBase_c0 (r : R) : (ofBase R a b t r).c0 = r := rfl
@[simp] theorem ofBase_c1 (r : R) : (ofBase R a b t r).c1 = 0 := rfl
@[simp] theorem ofBase_c2 (r : R) : (ofBase R a b t r).c2 = 0 := rfl
@[simp] theorem ofBase_c3 (r : R) : (ofBase R a b t r).c3 = 0 := rfl

instance : Algebra R (SingleBarChart R a b t) :=
  (ofBase R a b t).toAlgebra

@[simp] theorem smul_c0 (r : R) (x : SingleBarChart R a b t) : (r • x).c0 = r * x.c0 := by
  change (ofBase R a b t r * x).c0 = r * x.c0; simp
@[simp] theorem smul_c1 (r : R) (x : SingleBarChart R a b t) : (r • x).c1 = r * x.c1 := by
  change (ofBase R a b t r * x).c1 = r * x.c1; simp
@[simp] theorem smul_c2 (r : R) (x : SingleBarChart R a b t) : (r • x).c2 = r * x.c2 := by
  change (ofBase R a b t r * x).c2 = r * x.c2; simp
@[simp] theorem smul_c3 (r : R) (x : SingleBarChart R a b t) : (r • x).c3 = r * x.c3 := by
  change (ofBase R a b t r * x).c3 = r * x.c3; simp

/-- Signed commutator-trace generator `c ∈ SingleBarChart R a b t` (`c² = t`). -/
def cGen (a b t : R) : SingleBarChart R a b t :=
  ⟨0, 1, 0, 0⟩

/-- Signed triple-product trace generator `z = p r w ∈ SingleBarChart R a b t`. -/
def zGen (a b t : R) : SingleBarChart R a b t :=
  ⟨0, 0, 1, 0⟩

theorem cGen_sq :
    (cGen a b t) ^ 2 = ofBase R a b t t := by
  rw [sq]
  ext <;> simp [cGen]

/-- **Sharpness of Discriminant Inversion for Étaleness**:
whereas `SingleBarChart R a b t` is strictly free of rank `4` over *any* commutative ring `R`,
at `t = 0` the generator `cGen a b 0 ≠ 0` satisfies `(cGen a b 0)² = 0`, producing a non-reduced
(hence non-étale) nilpotent fiber when `t` is not inverted. -/
theorem cGen_nilpotent_at_zero [Nontrivial R] (a b : R) :
    cGen a b (0 : R) ≠ 0 ∧ (cGen a b (0 : R)) ^ 2 = 0 := by
  refine ⟨?_, ?_⟩
  · intro h0
    exact one_ne_zero (congrArg SingleBarChart.c1 h0)
  · rw [cGen_sq, map_zero]

theorem zGen_quad :
    (zGen a b t) ^ 2 - ofBase R a b t (a * b) * zGen a b t +
      ofBase R a b t (a * b) * (ofBase R a b t (a + b - 2) - cGen a b t) = 0 := by
  rw [sq]
  ext <;> simp [zGen, cGen]

/-- Explicit `R`-linear equivalence `SingleBarChart R a b t ≃ₗ[R] (Fin 4 → R)` on the basis
`{1, c, z, c z}` proving strict freeness of rank `4` over any commutative ring `R`. -/
def rank4Equiv (R : Type*) [CommRing R] (a b t : R) :
    SingleBarChart R a b t ≃ₗ[R] (Fin 4 → R) where
  toFun x := ![x.c0, x.c1, x.c2, x.c3]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

/-- Relative Jacobian determinant `J = 2 c (2 z - a b)` of
`(c² - t, z² - a b z + a b(a + b - 2 - c))`. -/
def jacobian (a b t : R) : SingleBarChart R a b t :=
  2 * cGen a b t * (2 * zGen a b t - ofBase R a b t (a * b))

theorem jacobian_eq (a b t : R) :
    jacobian a b t = ⟨0, -(2 * a * b), 0, 4⟩ := by
  have h2 : (2 : SingleBarChart R a b t) = ofBase R a b t 2 := (map_ofNat (ofBase R a b t) 2).symm
  unfold jacobian
  rw [h2]
  ext <;>
    simp only [mul_c0, mul_c1, mul_c2, mul_c3, sub_c0, sub_c1, sub_c2, sub_c3,
      ofBase_c0, ofBase_c1, ofBase_c2, ofBase_c3, cGen, zGen] <;>
    ring

/-- Conjugate norm cofactor `J · ((a - 4)(b - 4) - 8 - 4 c)` whose product with `J` lies in `R`. -/
def jacobianCofactor (a b t : R) : SingleBarChart R a b t :=
  jacobian a b t * (ofBase R a b t ((a - 4) * (b - 4) - 8) - 4 * cGen a b t)

/-- **Exact Jacobian Norm & Étaleness Identity (Ren Lemma 4.2(1))**:
`jacobian · jacobianCofactor = 4 a b t · barMatchingDiscriminant a b t` in
`SingleBarChart R a b t`. -/
theorem jacobian_mul_cofactor_eq (a b t : R) :
    jacobian a b t * jacobianCofactor a b t =
      ofBase R a b t (4 * a * b * t * barMatchingDiscriminant a b t) := by
  have h4 : (4 : SingleBarChart R a b t) = ofBase R a b t 4 := (map_ofNat (ofBase R a b t) 4).symm
  unfold jacobianCofactor
  rw [h4, jacobian_eq]
  ext <;>
    simp only [mul_c0, mul_c1, mul_c2, mul_c3, sub_c0, sub_c1, sub_c2, sub_c3,
      ofBase_c0, ofBase_c1, ofBase_c2, ofBase_c3, cGen, barMatchingDiscriminant] <;>
    ring

/-- Whenever `2, a, b, t`, and `barMatchingDiscriminant a b t` are units in `R`, the relative
Jacobian determinant `jacobian a b t` is a unit in `SingleBarChart R a b t`. -/
theorem isUnit_jacobian_of_units
    (h2 : IsUnit (2 : R)) (ha : IsUnit a) (hb : IsUnit b) (ht : IsUnit t)
    (hdisc : IsUnit (barMatchingDiscriminant a b t)) :
    IsUnit (jacobian a b t) := by
  have h4 : IsUnit (4 : R) := by
    have : (4 : R) = 2 * 2 := by norm_num
    rw [this]; exact h2.mul h2
  have hbase_unit : IsUnit (4 * a * b * t * barMatchingDiscriminant a b t) :=
    ((((h4.mul ha).mul hb).mul ht).mul hdisc)
  have himg_unit :
      IsUnit (ofBase R a b t (4 * a * b * t * barMatchingDiscriminant a b t)) :=
    hbase_unit.map (ofBase R a b t)
  rw [← jacobian_mul_cofactor_eq a b t] at himg_unit
  exact isUnit_of_mul_isUnit_left himg_unit

/-- **Bridge from `SingleBarChart` to the `PGL₂` Fricke Equation (Eq. (9))**:
Under any ring homomorphism `φ : SingleBarChart R a b t →+* S` into a field `S` where `φ a ≠ 0`
and `φ b ≠ 0`, setting `P_ab := (φ (zGen a b t))² / (φ a · φ b)` satisfies
`FrickeEq9 (φ a) (φ b) (φ t) P_ab`. -/
theorem hom_satisfies_frickeEq9 {S : Type*} [Field S]
    (φ : SingleBarChart R a b t →+* S)
    (ha : φ (ofBase R a b t a) ≠ 0) (hb : φ (ofBase R a b t b) ≠ 0) :
    FrickeEq9
      (φ (ofBase R a b t a))
      (φ (ofBase R a b t b))
      (φ (ofBase R a b t t))
      ((φ (zGen a b t)) ^ 2 / (φ (ofBase R a b t a) * φ (ofBase R a b t b))) := by
  let Pa := φ (ofBase R a b t a)
  let Pb := φ (ofBase R a b t b)
  let Pd := φ (ofBase R a b t t)
  let c := φ (cGen a b t)
  let z := φ (zGen a b t)
  have hab : Pa * Pb ≠ 0 := mul_ne_zero ha hb
  have hz2 : Pa * Pb * (z ^ 2 / (Pa * Pb)) = z ^ 2 := mul_div_cancel₀ (z ^ 2) hab
  generalize z ^ 2 / (Pa * Pb) = Pab at hz2 ⊢
  change FrickeEq9 Pa Pb Pd Pab
  have hc2 : c ^ 2 = Pd := by
    have h := congrArg φ (cGen_sq (a := a) (b := b) (t := t))
    simpa [map_pow, c, Pd] using h
  have hzq : z ^ 2 - Pa * Pb * z + Pa * Pb * (Pa + Pb - 2 - c) = 0 := by
    have h := congrArg φ (zGen_quad (a := a) (b := b) (t := t))
    simpa [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, Pa, Pb, c, z] using h
  have hlin_mul : Pa * Pb * (Pa + Pb + Pab - 2 - z - c) = 0 := by
    linear_combination hzq + hz2
  have hlin : Pa + Pb + Pab - 2 - z - c = 0 :=
    (mul_eq_zero.mp hlin_mul).resolve_left hab
  unfold FrickeEq9
  dsimp only
  have hc_eq : c = Pa + Pb + Pab - 2 - z := by linear_combination -hlin
  have hpd_eq : Pd = (Pa + Pb + Pab - 2 - z) ^ 2 := by rw [← hc2, hc_eq]
  rw [hpd_eq, hz2]
  linear_combination -4 * (Pa + Pb + Pab - 2) ^ 2 * hz2

end SingleBarChart

end SingleBarMatchingChart

/-! ## Section 3: Rank-64 Global Three-Bar Matching Chart and Global Pin Field Existence -/

section GlobalThreeBarMatchingChart

/-- Explicit additive basis equivalence `A ≃+ (Fin n → R)` intertwining multiplication by
`φ r` (`φ : R →+* A`) with scalar multiplication `r * ·` on coordinates. -/
structure FreeChartBasis (R : Type*) [CommRing R] (A : Type*) [CommRing A]
    (φ : R →+* A) (n : ℕ) where
  equiv : A ≃+ (Fin n → R)
  map_base_mul : ∀ (r : R) (y : A) (j : Fin n), equiv (φ r * y) j = r * equiv y j

/-- Base rank-`4` free chart basis for `SingleBarChart R a b t`. -/
def baseFreeChartBasis (R : Type*) [CommRing R] (a b t : R) :
    FreeChartBasis R (SingleBarChart R a b t) (SingleBarChart.ofBase R a b t) 4 where
  equiv :=
    { toFun := fun x => ![x.c0, x.c1, x.c2, x.c3]
      invFun := fun f => ⟨f 0, f 1, f 2, f 3⟩
      left_inv := fun _ => by ext <;> rfl
      right_inv := fun _ => by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl }
  map_base_mul r y j := by
    fin_cases j <;> simp

/-- Inductive rank-`(4 * n)` free chart basis for `SingleBarChart A a b t` over `R`. -/
def stepFreeChartBasis {R A : Type*} [CommRing R] [CommRing A] {φ : R →+* A} {n : ℕ}
    (hA : FreeChartBasis R A φ n) (a b t : A) :
    FreeChartBasis R (SingleBarChart A a b t)
      ((SingleBarChart.ofBase A a b t).comp φ) (4 * n) := by
  let finEq := finProdFinEquiv (m := 4) (n := n)
  let coord : SingleBarChart A a b t → Fin 4 → A := fun x => ![x.c0, x.c1, x.c2, x.c3]
  refine
    { equiv :=
        { toFun := fun x k =>
            let p := finEq.symm k
            hA.equiv (coord x p.1) p.2
          invFun := fun g =>
            ⟨hA.equiv.symm (fun j => g (finEq (0, j))),
             hA.equiv.symm (fun j => g (finEq (1, j))),
             hA.equiv.symm (fun j => g (finEq (2, j))),
             hA.equiv.symm (fun j => g (finEq (3, j)))⟩
          left_inv := fun x => by
            ext <;> simp [coord, finEq.symm_apply_apply]
          right_inv := fun g => by
            ext k
            obtain ⟨⟨i, j⟩, rfl⟩ := finEq.surjective k
            dsimp only
            rw [finEq.symm_apply_apply]
            fin_cases i <;> simp [coord]
          map_add' := fun x y => by
            ext k
            obtain ⟨⟨i, j⟩, rfl⟩ := finEq.surjective k
            dsimp only
            rw [finEq.symm_apply_apply]
            fin_cases i <;> simp [coord, map_add] }
      map_base_mul := fun r x k => by
        obtain ⟨⟨i, j⟩, rfl⟩ := finEq.surjective k
        change hA.equiv
            (coord ((SingleBarChart.ofBase A a b t) (φ r) * x) (finEq.symm (finEq (i, j))).1)
            (finEq.symm (finEq (i, j))).2 =
          r * hA.equiv (coord x (finEq.symm (finEq (i, j))).1) (finEq.symm (finEq (i, j))).2
        rw [finEq.symm_apply_apply]
        fin_cases i <;> simp [coord, hA.map_base_mul] }

/-- Two-bar intermediate algebra `B₀₃ ⊗ B₁₂` of rank `16` over `R`. -/
def TwoBarChart (R : Type*) [CommRing R] (t₀ t₁ t₂ t₃ : R) : Type _ :=
  let B₁ := SingleBarChart R t₀ t₁ t₀
  let ι₁ := SingleBarChart.ofBase R t₀ t₁ t₀
  SingleBarChart B₁ (ι₁ t₂) (ι₁ t₃) (ι₁ t₁)

instance (R : Type*) [CommRing R] (t₀ t₁ t₂ t₃ : R) :
    CommRing (TwoBarChart R t₀ t₁ t₂ t₃) := by
  unfold TwoBarChart; infer_instance

instance (R : Type*) [CommRing R] [Nontrivial R] (t₀ t₁ t₂ t₃ : R) :
    Nontrivial (TwoBarChart R t₀ t₁ t₂ t₃) := by
  unfold TwoBarChart; infer_instance

def twoBarOfBase (R : Type*) [CommRing R] (t₀ t₁ t₂ t₃ : R) :
    R →+* TwoBarChart R t₀ t₁ t₂ t₃ :=
  let B₁ := SingleBarChart R t₀ t₁ t₀
  let ι₁ := SingleBarChart.ofBase R t₀ t₁ t₀
  (SingleBarChart.ofBase B₁ (ι₁ t₂) (ι₁ t₃) (ι₁ t₁)).comp ι₁

instance (R : Type*) [CommRing R] (t₀ t₁ t₂ t₃ : R) :
    Algebra R (TwoBarChart R t₀ t₁ t₂ t₃) :=
  (twoBarOfBase R t₀ t₁ t₂ t₃).toAlgebra

/-- **Rank-`64` Global Three-Bar Projective Matching Algebra (Ren Lemma 4.2(2))**:
tensor tower of `SingleBarChart` across Bar `03` `(t₀, t₁, t₀)`, Bar `12` `(t₂, t₃, t₁)`, and
Bar `45` `(t₂, t₀, t₃)`. -/
def GlobalThreeBarChart (R : Type*) [CommRing R] (t₀ t₁ t₂ t₃ : R) : Type _ :=
  let B₂ := TwoBarChart R t₀ t₁ t₂ t₃
  let ι₂ := twoBarOfBase R t₀ t₁ t₂ t₃
  SingleBarChart B₂ (ι₂ t₂) (ι₂ t₀) (ι₂ t₃)

instance (R : Type*) [CommRing R] (t₀ t₁ t₂ t₃ : R) :
    CommRing (GlobalThreeBarChart R t₀ t₁ t₂ t₃) := by
  unfold GlobalThreeBarChart; infer_instance

instance (R : Type*) [CommRing R] [Nontrivial R] (t₀ t₁ t₂ t₃ : R) :
    Nontrivial (GlobalThreeBarChart R t₀ t₁ t₂ t₃) := by
  unfold GlobalThreeBarChart; infer_instance

/-- Base ring homomorphism `R →+* GlobalThreeBarChart R t₀ t₁ t₂ t₃`. -/
def globalThreeBarOfBase (R : Type*) [CommRing R] (t₀ t₁ t₂ t₃ : R) :
    R →+* GlobalThreeBarChart R t₀ t₁ t₂ t₃ :=
  let B₂ := TwoBarChart R t₀ t₁ t₂ t₃
  let ι₂ := twoBarOfBase R t₀ t₁ t₂ t₃
  (SingleBarChart.ofBase B₂ (ι₂ t₂) (ι₂ t₀) (ι₂ t₃)).comp ι₂

instance (R : Type*) [CommRing R] (t₀ t₁ t₂ t₃ : R) :
    Algebra R (GlobalThreeBarChart R t₀ t₁ t₂ t₃) :=
  (globalThreeBarOfBase R t₀ t₁ t₂ t₃).toAlgebra

/-- Explicit `R`-linear isomorphism `GlobalThreeBarChart R t₀ t₁ t₂ t₃ ≃ₗ[R] (Fin 64 → R)`
proving that the global three-bar matching presentation is strictly free of rank `64` over any
commutative ring `R` before any denominator inversions (Ren Lemma 4.2(2)). -/
def globalThreeBarRank64Equiv (R : Type*) [CommRing R] (t₀ t₁ t₂ t₃ : R) :
    GlobalThreeBarChart R t₀ t₁ t₂ t₃ ≃ₗ[R] (Fin 64 → R) := by
  let ι₁ := SingleBarChart.ofBase R t₀ t₁ t₀
  let ι₂ := twoBarOfBase R t₀ t₁ t₂ t₃
  let b₁ := baseFreeChartBasis R t₀ t₁ t₀
  let b₂ : FreeChartBasis R (TwoBarChart R t₀ t₁ t₂ t₃) ι₂ 16 :=
    stepFreeChartBasis b₁ (ι₁ t₂) (ι₁ t₃) (ι₁ t₁)
  let b₃ : FreeChartBasis R (GlobalThreeBarChart R t₀ t₁ t₂ t₃)
      (globalThreeBarOfBase R t₀ t₁ t₂ t₃) 64 :=
    stepFreeChartBasis b₂ (ι₂ t₂) (ι₂ t₀) (ι₂ t₃)
  refine
    { b₃.equiv with
      map_smul' := fun r x => by
        ext k
        exact b₃.map_base_mul r x k }

/-- **Constructive Rational Étaleness Witness**:
At the pairwise-distinct rational point `(t₀, t₁, t₂, t₃) = (-1, -2, -3, -4) ∈ ℚ⁴`, all four single
leg traces, all four leg discriminants `t_i (t_i - 4)`, all `64` pair-of-pants irreducibility
polynomials, and all three product-bar matching discriminants are simultaneously nonzero. -/
theorem rational_global_matching_chart_witness :
    let t : Fin 4 → ℚ := ![-1, -2, -3, -4]
    Function.Injective t ∧
      (∀ i : Fin 4, t i ≠ 0 ∧ t i * (t i - 4) ≠ 0) ∧
      (∀ i₁ i₂ i₃ : Fin 4, pantsReducibilityPoly (t i₁) (t i₂) (t i₃) ≠ 0) ∧
      barMatchingDiscriminant (t 0) (t 1) (t 0) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 3) (t 1) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 0) (t 3) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i
    fin_cases i <;> norm_num
  · intro i₁ i₂ i₃
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
      norm_num [pantsReducibilityPoly]
  · norm_num [barMatchingDiscriminant]
  · norm_num [barMatchingDiscriminant]
  · norm_num [barMatchingDiscriminant]

/-- Canonical generic rank-`64` three-bar matching algebra over
`FractionRing (MvPolynomial (Fin 4) F)`. -/
abbrev GlobalThreeBarGeneric (F : Type u) [Field F] : Type u :=
  GlobalThreeBarChart (FractionRing (MvPolynomial (Fin 4) F))
    (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
      (MvPolynomial.X 0))
    (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
      (MvPolynomial.X 1))
    (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
      (MvPolynomial.X 2))
    (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
      (MvPolynomial.X 3))

/-- Canonical `F`-algebra structure on the residue quotient `GlobalThreeBarGeneric F ⧸ M`. -/
abbrev globalThreeBarQuotientAlgebra (F : Type u) [Field F]
    (M : Ideal (GlobalThreeBarGeneric F)) :
    Algebra F (GlobalThreeBarGeneric F ⧸ M) :=
  (((Ideal.Quotient.mk M).comp
    (globalThreeBarOfBase (FractionRing (MvPolynomial (Fin 4) F))
      (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
        (MvPolynomial.X 0))
      (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
        (MvPolynomial.X 1))
      (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
        (MvPolynomial.X 2))
      (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
        (MvPolynomial.X 3)))).comp
    ((algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))).comp
      MvPolynomial.C)).toAlgebra

/-- Canonical polygon trace tuple `t : Fin 4 → (GlobalThreeBarGeneric F ⧸ M)` sending `i` to the
quotient image of `X i` in `GlobalThreeBarGeneric F ⧸ M`. -/
def globalThreeBarQuotientTrace (F : Type u) [Field F]
    (M : Ideal (GlobalThreeBarGeneric F)) (i : Fin 4) :
    GlobalThreeBarGeneric F ⧸ M :=
  Ideal.Quotient.mk M
    (globalThreeBarOfBase (FractionRing (MvPolynomial (Fin 4) F))
      (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
        (MvPolynomial.X 0))
      (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
        (MvPolynomial.X 1))
      (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
        (MvPolynomial.X 2))
      (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
        (MvPolynomial.X 3))
      (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
        (MvPolynomial.X i)))

/-- **Explicit Residue-Field Pin Theorem Typed Directly on `GlobalThreeBarGeneric F ⧸ M`**:
for **every** maximal ideal `M` of `GlobalThreeBarGeneric F` (`(16 : F) ≠ 0`), the canonical trace
tuple `t = globalThreeBarQuotientTrace F M : Fin 4 → (GlobalThreeBarGeneric F ⧸ M)` directly in the
residue field `GlobalThreeBarGeneric F ⧸ M` is jointly `F`-algebraically independent, satisfies
`FrickeEq9` on all three product bars `03, 12, 45`, and keeps all leg, pants, and bar discriminants
nonzero. -/
theorem global_three_bar_quotient_pin (F : Type u) [Field F] (h16 : (16 : F) ≠ 0)
    (M : Ideal (GlobalThreeBarGeneric F)) (hM : M.IsMaximal) :
    let t := globalThreeBarQuotientTrace F M
    @AlgebraicIndependent (Fin 4) F (GlobalThreeBarGeneric F ⧸ M) t _ _
        (globalThreeBarQuotientAlgebra F M) ∧
      (∃ P_ab03 P_ab12 P_ab45 : GlobalThreeBarGeneric F ⧸ M,
        FrickeEq9 (t 0) (t 1) (t 0) P_ab03 ∧
        FrickeEq9 (t 2) (t 3) (t 1) P_ab12 ∧
        FrickeEq9 (t 2) (t 0) (t 3) P_ab45) ∧
      (∀ i : Fin 4, t i ≠ 0 ∧ t i * (t i - 4) ≠ 0) ∧
      (∀ i₁ i₂ i₃ : Fin 4, pantsReducibilityPoly (t i₁) (t i₂) (t i₃) ≠ 0) ∧
      barMatchingDiscriminant (t 0) (t 1) (t 0) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 3) (t 1) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 0) (t 3) ≠ 0 := by
  let R₀ := MvPolynomial (Fin 4) F
  let K := FractionRing R₀
  let ιK : R₀ →+* K := algebraMap R₀ K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective R₀ K
  let kT : Fin 4 → K := fun i => ιK (MvPolynomial.X i)
  let B₁ := SingleBarChart K (kT 0) (kT 1) (kT 0)
  let ι₁ := SingleBarChart.ofBase K (kT 0) (kT 1) (kT 0)
  let B₂ := TwoBarChart K (kT 0) (kT 1) (kT 2) (kT 3)
  let h₁₂ : B₁ →+* B₂ := SingleBarChart.ofBase B₁ (ι₁ (kT 2)) (ι₁ (kT 3)) (ι₁ (kT 1))
  let ι₂ : K →+* B₂ := twoBarOfBase K (kT 0) (kT 1) (kT 2) (kT 3)
  let B₃ := GlobalThreeBarGeneric F
  let h₂₃ : B₂ →+* B₃ := SingleBarChart.ofBase B₂ (ι₂ (kT 2)) (ι₂ (kT 0)) (ι₂ (kT 3))
  let L := B₃ ⧸ M
  let fL : Field L := Ideal.Quotient.field M
  let q : B₃ →+* L := Ideal.Quotient.mk M
  let φ₃ : SingleBarChart B₂ (ι₂ (kT 2)) (ι₂ (kT 0)) (ι₂ (kT 3)) →+* L := q
  let φ₂ : SingleBarChart B₁ (ι₁ (kT 2)) (ι₁ (kT 3)) (ι₁ (kT 1)) →+* L := q.comp h₂₃
  let φ₁ : SingleBarChart K (kT 0) (kT 1) (kT 0) →+* L := φ₂.comp h₁₂
  let κ : K →+* L := φ₁.comp ι₁
  have h1_ne : (1 : L) ≠ 0 := fun h10 =>
    hM.ne_top ((Ideal.eq_top_iff_one M).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h10))
  have hκ_inj : Function.Injective κ := by
    intro x y hxy
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hmul : κ ((x - y) * (x - y)⁻¹) = 0 := by
      rw [map_mul, show κ (x - y) = 0 by rw [map_sub, hxy, sub_self], zero_mul]
    rw [mul_inv_cancel₀ hsub, map_one] at hmul
    exact h1_ne hmul
  let ψRing : R₀ →+* L := κ.comp ιK
  have hψ_inj : Function.Injective ψRing := hκ_inj.comp hιK_inj
  let algFL : Algebra F L := globalThreeBarQuotientAlgebra F M
  let ψAlg : @AlgHom F R₀ L _ _ _ _ algFL :=
    { ψRing with
      commutes' := fun _ => rfl }
  let t : Fin 4 → L := globalThreeBarQuotientTrace F M
  have hind : @AlgebraicIndependent (Fin 4) F L t _ _ algFL :=
    @AlgebraicIndependent.map' (Fin 4) F R₀ L (MvPolynomial.X) _ _ _ _ algFL
      (MvPolynomial.algebraicIndependent_X (Fin 4) F) ψAlg hψ_inj
  have hψ_ne : ∀ P : R₀, P ≠ 0 → ψRing P ≠ 0 :=
    fun P hP h0 => hP (hψ_inj (h0.trans (map_zero ψRing).symm))
  have ht_ne : ∀ i : Fin 4, t i ≠ 0 :=
    fun i => hψ_ne (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
  let divL : L → L → L := @HDiv.hDiv L L L (@instHDiv L fL.toDivInvMonoid.toDiv)
  have hbar03 : FrickeEq9 (t 0) (t 1) (t 0)
      (divL ((φ₁ (SingleBarChart.zGen (kT 0) (kT 1) (kT 0))) ^ 2) (t 0 * t 1)) :=
    @SingleBarChart.hom_satisfies_frickeEq9 K _ (kT 0) (kT 1) (kT 0) L fL φ₁
      (ht_ne 0) (ht_ne 1)
  have hbar12 : FrickeEq9 (t 2) (t 3) (t 1)
      (divL ((φ₂ (SingleBarChart.zGen (ι₁ (kT 2)) (ι₁ (kT 3)) (ι₁ (kT 1)))) ^ 2) (t 2 * t 3)) :=
    @SingleBarChart.hom_satisfies_frickeEq9 B₁ _ (ι₁ (kT 2)) (ι₁ (kT 3)) (ι₁ (kT 1))
      L fL φ₂ (ht_ne 2) (ht_ne 3)
  have hbar45 : FrickeEq9 (t 2) (t 0) (t 3)
      (divL ((φ₃ (SingleBarChart.zGen (ι₂ (kT 2)) (ι₂ (kT 0)) (ι₂ (kT 3)))) ^ 2) (t 2 * t 0)) :=
    @SingleBarChart.hom_satisfies_frickeEq9 B₂ _ (ι₂ (kT 2)) (ι₂ (kT 0)) (ι₂ (kT 3))
      L fL φ₃ (ht_ne 2) (ht_ne 0)
  have hleg : ∀ i : Fin 4, t i ≠ 0 ∧ t i * (t i - 4) ≠ 0 := by
    intro i
    refine ⟨ht_ne i, ?_⟩
    have hpoly_ne : (MvPolynomial.X i * (MvPolynomial.X i - 4) : R₀) ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun _ : Fin 4 => (2 : F))) h0
      simp only [map_mul, map_sub, map_ofNat, MvPolynomial.eval_X, map_zero] at hev
      have h16_zero : (16 : F) = 0 := by
        linear_combination (-4 : F) * hev
      exact h16 h16_zero
    have himg : t i * (t i - 4) = ψRing (MvPolynomial.X i * (MvPolynomial.X i - 4)) := by
      change ψRing (MvPolynomial.X i) * (ψRing (MvPolynomial.X i) - 4) =
        ψRing (MvPolynomial.X i * (MvPolynomial.X i - 4))
      simp only [map_mul, map_sub, map_ofNat]
    rw [himg]
    exact hψ_ne _ hpoly_ne
  have hpants : ∀ i₁ i₂ i₃ : Fin 4, pantsReducibilityPoly (t i₁) (t i₂) (t i₃) ≠ 0 := by
    intro i₁ i₂ i₃
    have himg : pantsReducibilityPoly (t i₁) (t i₂) (t i₃) =
        ψRing (pantsReducibilityPoly (MvPolynomial.X i₁) (MvPolynomial.X i₂)
          (MvPolynomial.X i₃)) := by
      change pantsReducibilityPoly (ψRing (MvPolynomial.X i₁)) (ψRing (MvPolynomial.X i₂))
          (ψRing (MvPolynomial.X i₃)) =
        ψRing (pantsReducibilityPoly (MvPolynomial.X i₁) (MvPolynomial.X i₂)
          (MvPolynomial.X i₃))
      simp only [pantsReducibilityPoly, map_sub, map_add, map_mul, map_pow, map_ofNat]
    rw [himg]
    exact hψ_ne _ (pants_reducibility_ne_zero h16 i₁ i₂ i₃)
  obtain ⟨hd0, hd1, hd2⟩ := three_bar_discriminants_ne_zero (R := F) h16
  have hdisc0 : barMatchingDiscriminant (t 0) (t 1) (t 0) ≠ 0 := by
    have himg : barMatchingDiscriminant (t 0) (t 1) (t 0) =
        ψRing (barMatchingDiscriminant (MvPolynomial.X 0) (MvPolynomial.X 1)
          (MvPolynomial.X 0)) := by
      change barMatchingDiscriminant (ψRing (MvPolynomial.X 0)) (ψRing (MvPolynomial.X 1))
          (ψRing (MvPolynomial.X 0)) =
        ψRing (barMatchingDiscriminant (MvPolynomial.X 0) (MvPolynomial.X 1)
          (MvPolynomial.X 0))
      simp only [barMatchingDiscriminant, map_sub, map_mul, map_pow, map_ofNat]
    rw [himg]; exact hψ_ne _ hd0
  have hdisc1 : barMatchingDiscriminant (t 2) (t 3) (t 1) ≠ 0 := by
    have himg : barMatchingDiscriminant (t 2) (t 3) (t 1) =
        ψRing (barMatchingDiscriminant (MvPolynomial.X 2) (MvPolynomial.X 3)
          (MvPolynomial.X 1)) := by
      change barMatchingDiscriminant (ψRing (MvPolynomial.X 2)) (ψRing (MvPolynomial.X 3))
          (ψRing (MvPolynomial.X 1)) =
        ψRing (barMatchingDiscriminant (MvPolynomial.X 2) (MvPolynomial.X 3)
          (MvPolynomial.X 1))
      simp only [barMatchingDiscriminant, map_sub, map_mul, map_pow, map_ofNat]
    rw [himg]; exact hψ_ne _ hd1
  have hdisc2 : barMatchingDiscriminant (t 2) (t 0) (t 3) ≠ 0 := by
    have himg : barMatchingDiscriminant (t 2) (t 0) (t 3) =
        ψRing (barMatchingDiscriminant (MvPolynomial.X 2) (MvPolynomial.X 0)
          (MvPolynomial.X 3)) := by
      change barMatchingDiscriminant (ψRing (MvPolynomial.X 2)) (ψRing (MvPolynomial.X 0))
          (ψRing (MvPolynomial.X 3)) =
        ψRing (barMatchingDiscriminant (MvPolynomial.X 2) (MvPolynomial.X 0)
          (MvPolynomial.X 3))
      simp only [barMatchingDiscriminant, map_sub, map_mul, map_pow, map_ofNat]
    rw [himg]; exact hψ_ne _ hd2
  exact ⟨hind,
    ⟨divL ((φ₁ (SingleBarChart.zGen (kT 0) (kT 1) (kT 0))) ^ 2) (t 0 * t 1),
     divL ((φ₂ (SingleBarChart.zGen (ι₁ (kT 2)) (ι₁ (kT 3)) (ι₁ (kT 1)))) ^ 2) (t 2 * t 3),
     divL ((φ₃ (SingleBarChart.zGen (ι₂ (kT 2)) (ι₂ (kT 0)) (ι₂ (kT 3)))) ^ 2) (t 2 * t 0),
     hbar03, hbar12, hbar45⟩,
    hleg, hpants, hdisc0, hdisc1, hdisc2⟩

/-- **Universal Maximal-Ideal Pin Theorem on `GlobalThreeBarChart` (Ren Lemma 4.2(2))**:
existential packaging of `global_three_bar_quotient_pin` for every maximal ideal `M` of
`GlobalThreeBarGeneric F`. -/
theorem global_three_bar_maximal_ideal_pin (F : Type u) [Field F] (h16 : (16 : F) ≠ 0)
    (M : Ideal (GlobalThreeBarGeneric F)) (hM : M.IsMaximal) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L)
      (t : Fin 4 → L) (P_ab03 P_ab12 P_ab45 : L),
      AlgebraicIndependent F t ∧
      FrickeEq9 (t 0) (t 1) (t 0) P_ab03 ∧
      FrickeEq9 (t 2) (t 3) (t 1) P_ab12 ∧
      FrickeEq9 (t 2) (t 0) (t 3) P_ab45 ∧
      (∀ i : Fin 4, t i ≠ 0 ∧ t i * (t i - 4) ≠ 0) ∧
      (∀ i₁ i₂ i₃ : Fin 4, pantsReducibilityPoly (t i₁) (t i₂) (t i₃) ≠ 0) ∧
      barMatchingDiscriminant (t 0) (t 1) (t 0) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 3) (t 1) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 0) (t 3) ≠ 0 := by
  obtain ⟨hind, ⟨P03, P12, P45, h03, h12, h45⟩, hleg, hpants, hd0, hd1, hd2⟩ :=
    global_three_bar_quotient_pin F h16 M hM
  exact ⟨GlobalThreeBarGeneric F ⧸ M, Ideal.Quotient.field M,
    globalThreeBarQuotientAlgebra F M, globalThreeBarQuotientTrace F M,
    P03, P12, P45, hind, h03, h12, h45, hleg, hpants, hd0, hd1, hd2⟩

/-- **Global Three-Bar Pin Field Existence Theorem (Ren Definition 4.3 & Lemma 4.2(2))**:
Over any field `F` with `(16 : F) ≠ 0`, choosing any maximal ideal `M` of the nontrivial rank-`64`
global 3-bar algebra `GlobalThreeBarChart` yields an extension `L / F` satisfying joint 4-variable
algebraic independence, all three `FrickeEq9` bar equations, and non-vanishing of all leg, pants,
and bar discriminants. -/
theorem exists_global_three_bar_pin_field (F : Type u) [Field F] (h16 : (16 : F) ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L)
      (t : Fin 4 → L) (P_ab03 P_ab12 P_ab45 : L),
      AlgebraicIndependent F t ∧
      FrickeEq9 (t 0) (t 1) (t 0) P_ab03 ∧
      FrickeEq9 (t 2) (t 3) (t 1) P_ab12 ∧
      FrickeEq9 (t 2) (t 0) (t 3) P_ab45 ∧
      (∀ i : Fin 4, t i ≠ 0 ∧ t i * (t i - 4) ≠ 0) ∧
      (∀ i₁ i₂ i₃ : Fin 4, pantsReducibilityPoly (t i₁) (t i₂) (t i₃) ≠ 0) ∧
      barMatchingDiscriminant (t 0) (t 1) (t 0) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 3) (t 1) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 0) (t 3) ≠ 0 := by
  let K := FractionRing (MvPolynomial (Fin 4) F)
  let kT : Fin 4 → K := fun i => algebraMap (MvPolynomial (Fin 4) F) K (MvPolynomial.X i)
  let B₃ := GlobalThreeBarChart K (kT 0) (kT 1) (kT 2) (kT 3)
  obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal B₃) bot_ne_top
  exact global_three_bar_maximal_ideal_pin F h16 M hM

end GlobalThreeBarMatchingChart

/-! ## Section 4: Two-Stage Global Four-Polygon Sweep Constancy Cascade (Ren Lemma 8.6) -/

section GlobalConstancyCascade

/-- **Two-Stage Global Four-Polygon Constancy Cascade (Ren Lemma 8.6)**:
Over any characteristic-zero field `F` and field extension `L / F`, let `(T₀, T₁, T₂, T₃) ∈ L[X]⁴`
be polynomial families on the four polygons and `(P_ab03, P_ab12) ∈ L[X]²` be the product-loop
families on Bars `03` and `12`. If:
1. Bar `03` satisfies `FrickeEq9 T₀ T₁ T₀ P_ab03`,
2. Bar `12` satisfies `FrickeEq9 T₂ T₃ T₁ P_ab12`, and
3. The four basepoint evaluations `(T₀(0), T₁(0), T₂(0), T₃(0))` are algebraically independent over
   `F` (guaranteed at the global pin of `exists_global_three_bar_pin_field`),
then **all six polynomial families are constant** (`natDegree = 0`). Note that `T₁.natDegree = 0`
is **not** assumed for Bar `12`: it is deduced in Stage 1 from Bar `03` and fed into Stage 2 on
Bar `12`. -/
theorem global_four_polygon_sweep_family_constant
    {F L : Type*} [Field F] [CharZero F] [Field L] [Algebra F L]
    {T₀ T₁ T₂ T₃ P_ab03 P_ab12 : L[X]}
    (hbar03 : FrickeEq9 T₀ T₁ T₀ P_ab03)
    (hbar12 : FrickeEq9 T₂ T₃ T₁ P_ab12)
    (hind4 : AlgebraicIndependent F ![T₀.eval 0, T₁.eval 0, T₂.eval 0, T₃.eval 0]) :
    T₀.natDegree = 0 ∧ T₁.natDegree = 0 ∧ T₂.natDegree = 0 ∧ T₃.natDegree = 0 ∧
      P_ab03.natDegree = 0 ∧ P_ab12.natDegree = 0 := by
  have hg01 : Function.Injective (![0, 1] : Fin 2 → Fin 4) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hind01 : AlgebraicIndependent F ![T₀.eval 0, T₁.eval 0] := by
    have hcomp := hind4.comp (![0, 1] : Fin 2 → Fin 4) hg01
    have heq : (![T₀.eval 0, T₁.eval 0, T₂.eval 0, T₃.eval 0] ∘ (![0, 1] : Fin 2 → Fin 4)) =
        ![T₀.eval 0, T₁.eval 0] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hcomp
  obtain ⟨hT0, hT1, _, hP03⟩ :=
    bar03_sweep_polynomial_family_constant hbar03 rfl hind01
  have hg123 : Function.Injective (![1, 2, 3] : Fin 3 → Fin 4) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hind123 : AlgebraicIndependent F ![T₁.eval 0, T₂.eval 0, T₃.eval 0] := by
    have hcomp := hind4.comp (![1, 2, 3] : Fin 3 → Fin 4) hg123
    have heq : (![T₀.eval 0, T₁.eval 0, T₂.eval 0, T₃.eval 0] ∘ (![1, 2, 3] : Fin 3 → Fin 4)) =
        ![T₁.eval 0, T₂.eval 0, T₃.eval 0] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hcomp
  obtain ⟨hT2, hT3, _, hP12⟩ :=
    bar12_sweep_polynomial_family_constant hbar12 hT1 hind123
  exact ⟨hT0, hT1, hT2, hT3, hP03, hP12⟩

end GlobalConstancyCascade

end

end TruthMines.SmoothPoincare4D
