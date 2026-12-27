module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DysonSchwingerAndFirstExitBoundary

/-!
# 16-Vertex Parity Star Cover, Unconditional Polynomial All-Mode Plaquette Covariance Floor, Rao–Blackwell Noise Cancellation & Differential Dyson–Schwinger Identities

This module extends `DysonSchwingerAndFirstExitBoundary` with four non-proxy structural results on
`wilsonMeasure 2 L β` (`Lattice4DWilson`) and the dynamic first-exit crossing strip:

1. **Exact `SU(2)` 4-Vector Quaternion Covariance Floor & Transverse Lie Isotropy on `sunHaar 2`**:
   - Using the 4-component real quaternion coordinates `su2Coord` (`(½ Re Tr M, Re Tr(X₀ M), Re Tr(X₁ M), Re Tr(X₂ M))`),
     Klein 4-group adjoint reflections `Ad_{su2Rot a π}` and quarter-turn permutations `Ad_{su2Rot a (π/2)}`
     diagonalize the `SU(2)` von Mises–Fisher covariance matrix on `sunHaar 2`.
   - Combining `su2_haar_dysonSchwinger_affine` with the independent-copy score-Lipschitz bound proves
     `3 / (4 + t) ≤ E_t[1 - u²]`, `m(t) / (3 + 2 t) ≤ Var_t(u)`, `Var_t(q_{a+1}) = m(t) / 3`,
     `Var_t(∑_{p ∈ s} c_p ½ Re Tr(g S_p)) ≥ (3 / ((4 + t)(3 + 2 t))) ∑_{i=0}^3 (su2Coord K i)²`,
     and `∑_{i=0}^3 Var_t(su2Coord (A g⁻¹ B) i) = 1 - R(t)² ≥ 3(4 + 2 t) / ((4 + t)(3 + 2 t))`.

2. **Multi-Block `PlaquetteSeparated` Conditional Variance Additivity & Rao–Blackwell Antipodal Covariance Preservation**:
   - `wilsonMeasure_var_decomp_blockHeatBath`: exact law of total variance on `wilsonMeasure N L β`.
   - `wilsonMeasure_cov_eq_blockHeatBath_of_disjoint`: for any pairwise `PlaquetteSeparated` link set `B`
     (such as `parityStarLinks L`) and continuous observables `Φ, Ψ` whose supports share no link in `B`
     (`Disjoint (B ∩ E_Φ) (B ∩ E_Ψ)`), `Cov_μ(Φ, Ψ) = Cov_μ(Π_B Φ, Π_B Ψ)`, removing the extensive
     `Θ(|Λ|)` local action variance without altering separated slice covariances.

3. **16-Vertex Parity Star Cover & Unconditional Polynomial All-Mode Plaquette Covariance Floor**:
   - `parityStarLinks L` selects `|Λ|` links (`1` outgoing link per site determined by site parity in
     `(Fin 4 → ZMod 2)` via `[0,0,2,3,3,1,2,1,1,2,1,3,3,2,0,0]`) covering every 4D plaquette on an
     even periodic torus (`∀ μ, Even (L μ)`, `∀ μ, 2 ≤ L μ`) **uniquely** (`card = 1`), making all
     `|Λ|` selected links pairwise `PlaquetteSeparated`.
   - Conditioning first on `(parityStarLinks L)ᶜ` and then, for each selected link `e`, on the
     complement of its `6` opposite parallel links (`∀ μ, 4 ≤ L μ`, proved distinct and pairwise
     `PlaquetteSeparated`) yields the unconditional all-mode polynomial covariance floor
     (`su2_wilsonMeasure_allMode_plaquette_var_ge`, `su2_wilsonMeasure_action_var_ge_poly`):
     `9 (4 + 12 β) / ((4 + 6 β)² (3 + 12 β)²) * ∑ p, (c p)² ≤ Var_μ(∑ p, c p * u_p(U))`
     and `54 |Λ| (4 + 12 β) / ((4 + 6 β)² (3 + 12 β)²) ≤ Var_μ(S₁)` for all `β ≥ 0`.

4. **Differential Dyson–Schwinger Curvature Identities & Shape-2 vs Shape-4 Multiplicity Dichotomy**:
   - `su2_hasDerivAt_wilsonMeasure_integral`, `su2_wilsonMeasure_hasDerivAt_totalForceSq`, and
     `su2_wilsonMeasure_hasDerivAt_utot_div_beta`: `d/dβ E_β[F] = Cov_β(U_tot, F)` for every continuous
     `F`, and `12 β d/dβ (E_β[U_tot] / β) = β Cov_β(U_tot, totalForceSq) = β² d/dβ E_β[totalForceSq]`
     for `β ≠ 0`.
   - `shapeFour_to_shapeTwo_abs_deriv_le_of_relSlope` & `shapeTwo_only_relSlope_multiplicity_blowup`:
     `|A'_{2L}| ≤ (4 / 3) B_max d` holds multiplicity-freely when both `|Δ'_k| ≤ B_max Δ_k` and
     shape-4 `∑ exp(-L Δ_k) ≤ d` hold, whereas shape-2 containment `∑ exp(-2 L Δ_k) = ε ∈ (0, 1)` +
     `|Δ'_k| ≤ B_max Δ_k` alone admits an `M`-fold degenerate level along which both `|A'_{2L}|` and
     `(2 L)² G_{2L}^diag` diverge as `ln(M / ε)` and `(ln(M / ε))²` as `M → ∞`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: `SU(2)` 4-Vector Quaternion Coordinates & Axial vMF Covariance Floor -/

section SU2QuaternionVarianceFloor

/-- Four real quaternion coordinates of a `2 × 2` complex matrix:
`q₀(M) = ½ Re Tr(M)` and `q_{a+1}(M) = Re Tr(X_a M)` (`a ∈ Fin 3`). -/
noncomputable def su2Coord (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 4) : ℝ :=
  match i with
  | ⟨0, _⟩ => M.trace.re / 2
  | ⟨1, _⟩ => (su2Gen 0 * M).trace.re
  | ⟨2, _⟩ => (su2Gen 1 * M).trace.re
  | ⟨3, _⟩ => (su2Gen 2 * M).trace.re

theorem su2Coord_zero (M : Matrix (Fin 2) (Fin 2) ℂ) :
    su2Coord M 0 = M.trace.re / 2 := rfl

theorem su2Coord_succ (M : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) :
    su2Coord M a.succ = (su2Gen a * M).trace.re := by
  fin_cases a <;> rfl

theorem su2Coord_sun_zero (g : SUN 2) :
    su2Coord g.1 0 = su2HalfReTr g := rfl

theorem su2Coord_sun_succ (g : SUN 2) (a : Fin 3) :
    su2Coord g.1 a.succ = 2 * su2LieDir a g := by
  rw [su2Coord_succ, su2LieDir]
  ring

theorem continuous_su2Coord_sun (i : Fin 4) :
    Continuous (fun g : SUN 2 => su2Coord g.1 i) := by
  fin_cases i
  · exact continuous_su2HalfReTr
  · change Continuous (fun g : SUN 2 => su2Coord g.1 1)
    have h : (fun g : SUN 2 => su2Coord g.1 1) = fun g => 2 * su2LieDir 0 g :=
      funext fun g => su2Coord_sun_succ g 0
    rw [h]; exact continuous_const.mul (continuous_su2LieDir 0)
  · change Continuous (fun g : SUN 2 => su2Coord g.1 2)
    have h : (fun g : SUN 2 => su2Coord g.1 2) = fun g => 2 * su2LieDir 1 g :=
      funext fun g => su2Coord_sun_succ g 1
    rw [h]; exact continuous_const.mul (continuous_su2LieDir 1)
  · change Continuous (fun g : SUN 2 => su2Coord g.1 3)
    have h : (fun g : SUN 2 => su2Coord g.1 3) = fun g => 2 * su2LieDir 2 g :=
      funext fun g => su2Coord_sun_succ g 2
    rw [h]; exact continuous_const.mul (continuous_su2LieDir 2)

theorem su2Coord_add (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 4) :
    su2Coord (M₁ + M₂) i = su2Coord M₁ i + su2Coord M₂ i := by
  fin_cases i <;> (simp [su2Coord, Matrix.mul_add, Matrix.trace_add]; try ring)

theorem su2Coord_real_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 4) :
    su2Coord ((c : ℂ) • M) i = c * su2Coord M i := by
  fin_cases i <;>
    (simp [su2Coord, Matrix.trace_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]; try ring)

theorem su2Coord_finsetSum {α : Type*} (s : Finset α) (c : α → ℝ)
    (F : α → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 4) :
    su2Coord (∑ p ∈ s, (c p : ℂ) • F p) i = ∑ p ∈ s, c p * su2Coord (F p) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    fin_cases i <;> simp [su2Coord]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, su2Coord_add, su2Coord_real_smul, ih]

/-- On `SUN 2`, the four `su2Coord` components form a unit vector in `ℝ⁴`. -/
theorem su2Coord_sun_sq_sum (g : SUN 2) :
    (∑ i : Fin 4, (su2Coord g.1 i) ^ 2) = 1 := by
  have hpyth := su2_pythagorean_lieDir_sq g
  rw [Fin.sum_univ_four]
  have h0 : su2Coord g.1 0 = su2HalfReTr g := rfl
  have h1 : su2Coord g.1 1 = 2 * su2LieDir 0 g := su2Coord_sun_succ g 0
  have h2 : su2Coord g.1 2 = 2 * su2LieDir 1 g := su2Coord_sun_succ g 1
  have h3 : su2Coord g.1 3 = 2 * su2LieDir 2 g := su2Coord_sun_succ g 2
  rw [h0, h1, h2, h3]
  rw [Fin.sum_univ_three] at hpyth
  linarith

private theorem su2Coord_quatMatrix2_zero (z w : ℂ) :
    su2Coord (quatMatrix2 z w) 0 = z.re := by
  simp [su2Coord, quatMatrix2, Matrix.trace, Fin.sum_univ_two]

private theorem su2Coord_quatMatrix2_one (z w : ℂ) :
    su2Coord (quatMatrix2 z w) 1 = -w.im := by
  simp [su2Coord, su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two,
    Complex.div_ofNat_re, Complex.div_ofNat_im]; ring

private theorem su2Coord_quatMatrix2_two (z w : ℂ) :
    su2Coord (quatMatrix2 z w) 2 = -w.re := by
  simp [su2Coord, su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two]; ring

private theorem su2Coord_quatMatrix2_three (z w : ℂ) :
    su2Coord (quatMatrix2 z w) 3 = -z.im := by
  simp [su2Coord, su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two,
    Complex.div_ofNat_re, Complex.div_ofNat_im]; ring

private theorem su2Coord_quatMatrix2_sq_sum (z w : ℂ) :
    (∑ i : Fin 4, (su2Coord (quatMatrix2 z w) i) ^ 2) = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Fin.sum_univ_four,
    su2Coord_quatMatrix2_zero, su2Coord_quatMatrix2_one,
    su2Coord_quatMatrix2_two, su2Coord_quatMatrix2_three]
  simp only [Complex.normSq_apply]
  ring

private theorem quatMatrix2_add (z₁ w₁ z₂ w₂ : ℂ) :
    quatMatrix2 z₁ w₁ + quatMatrix2 z₂ w₂ = quatMatrix2 (z₁ + z₂) (w₁ + w₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [quatMatrix2]; try ring)

private theorem quatMatrix2_real_smul (c : ℝ) (z w : ℂ) :
    (c : ℂ) • quatMatrix2 z w = quatMatrix2 ((c : ℂ) * z) ((c : ℂ) * w) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatMatrix2, Complex.conj_ofReal]

private theorem quatMatrix2_star (z w : ℂ) :
    star (quatMatrix2 z w) = quatMatrix2 (starRingEnd ℂ z) (-w) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatMatrix2, Matrix.star_apply]

private theorem quatMatrix2_mul (z₁ w₁ z₂ w₂ : ℂ) :
    quatMatrix2 z₁ w₁ * quatMatrix2 z₂ w₂ =
      quatMatrix2 (z₁ * z₂ - w₁ * starRingEnd ℂ w₂) (z₁ * w₂ + w₁ * starRingEnd ℂ z₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [quatMatrix2, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private theorem exists_quatMatrix2_of_sun2 (U : SUN 2) :
    ∃ z w : ℂ, ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 ∧ U.1 = quatMatrix2 z w :=
  ⟨U.1 0 0, U.1 0 1, (sun2_entries_eq U).2.2, sun2_eq_quatMatrix2 U⟩

private theorem exists_quatMatrix2_of_realSpan {α : Type*} (s : Finset α)
    (c : α → ℝ) (S : α → SUN 2) :
    ∃ z w : ℂ, (∑ p ∈ s, (c p : ℂ) • (S p).1) = quatMatrix2 z w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [quatMatrix2]
  | @insert a s ha ih =>
    obtain ⟨z₀, w₀, h₀⟩ := ih
    obtain ⟨z₁, w₁, _, h₁⟩ := exists_quatMatrix2_of_sun2 (S a)
    refine ⟨(c a : ℂ) * z₁ + z₀, (c a : ℂ) * w₁ + w₀, ?_⟩
    rw [Finset.sum_insert ha, h₁, h₀, quatMatrix2_real_smul, quatMatrix2_add]

/-- Right-multiplying any real linear combination of `SUN 2` matrices by `V ∈ SUN 2` preserves
its Euclidean `su2Coord` squared norm. -/
theorem su2Coord_realSpan_mul_right_sq_sum {α : Type*} (s : Finset α)
    (c : α → ℝ) (S : α → SUN 2) (V : SUN 2) :
    (∑ i : Fin 4, (su2Coord ((∑ p ∈ s, (c p : ℂ) • (S p).1) * V.1) i) ^ 2) =
      ∑ i : Fin 4, (su2Coord (∑ p ∈ s, (c p : ℂ) • (S p).1) i) ^ 2 := by
  obtain ⟨z, w, hK⟩ := exists_quatMatrix2_of_realSpan s c S
  obtain ⟨u, v, huv, hV⟩ := exists_quatMatrix2_of_sun2 V
  rw [hK, hV, quatMatrix2_mul, su2Coord_quatMatrix2_sq_sum, su2Coord_quatMatrix2_sq_sum]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at huv ⊢
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.add_im] at huv ⊢
  calc
    (z.re * u.re - z.im * u.im - (w.re * v.re - w.im * -v.im)) *
          (z.re * u.re - z.im * u.im - (w.re * v.re - w.im * -v.im)) +
        (z.re * u.im + z.im * u.re - (w.re * -v.im + w.im * v.re)) *
          (z.re * u.im + z.im * u.re - (w.re * -v.im + w.im * v.re)) +
      ((z.re * v.re - z.im * v.im + (w.re * u.re - w.im * -u.im)) *
          (z.re * v.re - z.im * v.im + (w.re * u.re - w.im * -u.im)) +
        (z.re * v.im + z.im * v.re + (w.re * -u.im + w.im * u.re)) *
          (z.re * v.im + z.im * v.re + (w.re * -u.im + w.im * u.re)))
        = (z.re * z.re + z.im * z.im + (w.re * w.re + w.im * w.im)) *
            (u.re * u.re + u.im * u.im + (v.re * v.re + v.im * v.im)) := by ring
    _ = z.re * z.re + z.im * z.im + (w.re * w.re + w.im * w.im) := by rw [huv, mul_one]

/-- Exact bilinear trace identity `(g * quatMatrix2 z w).trace.re / 2` in `su2Coord`. -/
private theorem su2HalfReTr_quatMatrix2_eq_coord (g : SUN 2) (z w : ℂ) :
    (g.1 * quatMatrix2 z w).trace.re / 2 =
      su2Coord g.1 0 * su2Coord (quatMatrix2 z w) 0 -
        ∑ a : Fin 3, su2Coord g.1 a.succ * su2Coord (quatMatrix2 z w) a.succ := by
  obtain ⟨u, v, _, hg⟩ := exists_quatMatrix2_of_sun2 g
  rw [hg, Fin.sum_univ_three]
  simp [su2Coord, su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

theorem su2HalfReTr_realSpan_eq_coord {α : Type*} (s : Finset α)
    (c : α → ℝ) (S : α → SUN 2) (g : SUN 2) :
    (∑ p ∈ s, c p * su2HalfReTr (g * S p)) =
      su2Coord g.1 0 * su2Coord (∑ p ∈ s, (c p : ℂ) • (S p).1) 0 -
        ∑ a : Fin 3, su2Coord g.1 a.succ * su2Coord (∑ p ∈ s, (c p : ℂ) • (S p).1) a.succ := by
  obtain ⟨z, w, hK⟩ := exists_quatMatrix2_of_realSpan s c S
  have hlhs : (∑ p ∈ s, c p * su2HalfReTr (g * S p)) =
      (g.1 * (∑ p ∈ s, (c p : ℂ) • (S p).1)).trace.re / 2 := by
    unfold su2HalfReTr
    rw [Matrix.mul_sum, Matrix.trace_sum]
    have hre : (∑ p ∈ s, (g.1 * ((c p : ℂ) • (S p).1)).trace).re =
        ∑ p ∈ s, c p * (g.1 * (S p).1).trace.re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    change c p * ((g.1 * (S p).1).trace.re / 2) = _
    ring
  rw [hlhs, hK]
  exact su2HalfReTr_quatMatrix2_eq_coord g z w

/-- Basis expansion of `(h⁻¹).1` in `{I₂, X₀, X₁, X₂}` for `h ∈ SUN 2`. -/
theorem su2_inv_val_eq_coord (h : SUN 2) :
    (h⁻¹).1 = (su2Coord h.1 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ a : Fin 3, ((2 * su2Coord h.1 a.succ : ℝ) : ℂ) • su2Gen a := by
  have hinv : (h⁻¹).1 = star h.1 := rfl
  obtain ⟨u, v, _, hh⟩ := exists_quatMatrix2_of_sun2 h
  rw [hinv, hh, quatMatrix2_star, Fin.sum_univ_three,
    show (0 : Fin 3).succ = 1 from rfl,
    show (1 : Fin 3).succ = 2 from rfl,
    show (2 : Fin 3).succ = 3 from rfl,
    su2Coord_quatMatrix2_zero, su2Coord_quatMatrix2_one,
    su2Coord_quatMatrix2_two, su2Coord_quatMatrix2_three]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    (simp [su2Gen, quatMatrix2, Complex.div_ofNat_re, Complex.div_ofNat_im]; try ring)

/-- Adjoint conjugation `h ↦ W * h * W⁻¹` preserves `sunHaar 2`. -/
private theorem integral_conj_sunHaar (W : SUN 2) (f : SUN 2 → ℝ) :
    (∫ h : SUN 2, f (W * h * W⁻¹) ∂(sunHaar 2)) = ∫ h : SUN 2, f h ∂(sunHaar 2) := by
  have h1 : (∫ h : SUN 2, f (W * h * W⁻¹) ∂(sunHaar 2)) =
      ∫ h : SUN 2, f (W * h) ∂(sunHaar 2) := by
    simpa only [mul_assoc] using
      (integral_mul_right_eq_self (μ := sunHaar 2) (fun x : SUN 2 => f (W * x)) W⁻¹)
  rw [h1]
  exact integral_mul_left_eq_self (μ := sunHaar 2) f W

private noncomputable def su2QuatJ0 : SUN 2 :=
  quatToSUN2 0 Complex.I (by simp)

private noncomputable def su2QuatJ1 : SUN 2 :=
  quatToSUN2 0 1 (by simp)

private noncomputable def su2QuatJ2 : SUN 2 :=
  quatToSUN2 Complex.I 0 (by simp)

private noncomputable def su2QuatS0 : SUN 2 :=
  quatToSUN2 (Real.sqrt (1 / 2 : ℝ)) (Complex.I * (Real.sqrt (1 / 2 : ℝ))) (by
    rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num)

private noncomputable def su2QuatS2 : SUN 2 :=
  quatToSUN2 ((Real.sqrt (1 / 2 : ℝ) : ℂ) + Complex.I * (Real.sqrt (1 / 2 : ℝ) : ℂ)) 0 (by
    rw [← Complex.normSq_eq_norm_sq, norm_zero]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
      Complex.add_im, Complex.mul_im]
    have hsq : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) = 1 / 2 :=
      Real.mul_self_sqrt (by norm_num)
    linarith)

private theorem quatMatrix2_conj (a b u v : ℂ) :
    quatMatrix2 a b * quatMatrix2 u v * star (quatMatrix2 a b) =
      quatMatrix2
        ((a * u - b * starRingEnd ℂ v) * starRingEnd ℂ a -
          (a * v + b * starRingEnd ℂ u) * (-starRingEnd ℂ b))
        ((a * u - b * starRingEnd ℂ v) * (-b) +
          (a * v + b * starRingEnd ℂ u) * a) := by
  rw [quatMatrix2_star, quatMatrix2_mul, quatMatrix2_mul]
  simp only [map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]

private theorem su2Coord_conj_J0 (h : SUN 2) :
    su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0 = su2Coord h.1 0 ∧
    su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 1 = su2Coord h.1 1 ∧
    su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 2 = -su2Coord h.1 2 ∧
    su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 3 = -su2Coord h.1 3 := by
  obtain ⟨u, v, _, hh⟩ := exists_quatMatrix2_of_sun2 h
  have hM : (su2QuatJ0 * h * su2QuatJ0⁻¹).1 =
      quatMatrix2 0 Complex.I * quatMatrix2 u v * star (quatMatrix2 0 Complex.I) := by
    change su2QuatJ0.1 * h.1 * star su2QuatJ0.1 = _
    rw [hh]; rfl
  rw [hM, hh, quatMatrix2_conj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [su2Coord_quatMatrix2_zero, su2Coord_quatMatrix2_zero]; simp
  · rw [su2Coord_quatMatrix2_one, su2Coord_quatMatrix2_one]; simp
  · rw [su2Coord_quatMatrix2_two, su2Coord_quatMatrix2_two]; simp
  · rw [su2Coord_quatMatrix2_three, su2Coord_quatMatrix2_three]; simp

private theorem su2Coord_conj_J1 (h : SUN 2) :
    su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 0 = su2Coord h.1 0 ∧
    su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 1 = -su2Coord h.1 1 ∧
    su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 2 = su2Coord h.1 2 ∧
    su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 3 = -su2Coord h.1 3 := by
  obtain ⟨u, v, _, hh⟩ := exists_quatMatrix2_of_sun2 h
  have hM : (su2QuatJ1 * h * su2QuatJ1⁻¹).1 =
      quatMatrix2 0 1 * quatMatrix2 u v * star (quatMatrix2 0 1) := by
    change su2QuatJ1.1 * h.1 * star su2QuatJ1.1 = _
    rw [hh]; rfl
  rw [hM, hh, quatMatrix2_conj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [su2Coord_quatMatrix2_zero, su2Coord_quatMatrix2_zero]; simp
  · rw [su2Coord_quatMatrix2_one, su2Coord_quatMatrix2_one]; simp
  · rw [su2Coord_quatMatrix2_two, su2Coord_quatMatrix2_two]; simp
  · rw [su2Coord_quatMatrix2_three, su2Coord_quatMatrix2_three]; simp

private theorem su2Coord_conj_J2 (h : SUN 2) :
    su2Coord (su2QuatJ2 * h * su2QuatJ2⁻¹).1 0 = su2Coord h.1 0 ∧
    su2Coord (su2QuatJ2 * h * su2QuatJ2⁻¹).1 1 = -su2Coord h.1 1 ∧
    su2Coord (su2QuatJ2 * h * su2QuatJ2⁻¹).1 2 = -su2Coord h.1 2 ∧
    su2Coord (su2QuatJ2 * h * su2QuatJ2⁻¹).1 3 = su2Coord h.1 3 := by
  obtain ⟨u, v, _, hh⟩ := exists_quatMatrix2_of_sun2 h
  have hM : (su2QuatJ2 * h * su2QuatJ2⁻¹).1 =
      quatMatrix2 Complex.I 0 * quatMatrix2 u v * star (quatMatrix2 Complex.I 0) := by
    change su2QuatJ2.1 * h.1 * star su2QuatJ2.1 = _
    rw [hh]; rfl
  rw [hM, hh, quatMatrix2_conj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [su2Coord_quatMatrix2_zero, su2Coord_quatMatrix2_zero]; simp
  · rw [su2Coord_quatMatrix2_one, su2Coord_quatMatrix2_one]; simp
  · rw [su2Coord_quatMatrix2_two, su2Coord_quatMatrix2_two]; simp
  · rw [su2Coord_quatMatrix2_three, su2Coord_quatMatrix2_three]; simp

private theorem su2Coord_conj_S0_sq (h : SUN 2) :
    su2Coord (su2QuatS0 * h * su2QuatS0⁻¹).1 0 = su2Coord h.1 0 ∧
    (su2Coord (su2QuatS0 * h * su2QuatS0⁻¹).1 3) ^ 2 = (su2Coord h.1 2) ^ 2 := by
  obtain ⟨u, v, _, hh⟩ := exists_quatMatrix2_of_sun2 h
  let s : ℝ := Real.sqrt (1 / 2 : ℝ)
  have hsq2 : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hsq4 : s ^ 4 = 1 / 4 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hsq2]; norm_num
  have hM : (su2QuatS0 * h * su2QuatS0⁻¹).1 =
      quatMatrix2 (s : ℂ) (Complex.I * (s : ℂ)) * quatMatrix2 u v *
        star (quatMatrix2 (s : ℂ) (Complex.I * (s : ℂ))) := by
    change su2QuatS0.1 * h.1 * star su2QuatS0.1 = _
    rw [hh]; rfl
  rw [hM, hh, quatMatrix2_conj]
  constructor
  · rw [su2Coord_quatMatrix2_zero, su2Coord_quatMatrix2_zero]
    simp [map_mul]
    ring_nf; rw [hsq2]; ring
  · rw [su2Coord_quatMatrix2_three, su2Coord_quatMatrix2_two]
    simp [map_mul]
    ring_nf; rw [hsq4]; ring

private theorem su2Coord_conj_S2_sq (h : SUN 2) :
    su2Coord (su2QuatS2 * h * su2QuatS2⁻¹).1 0 = su2Coord h.1 0 ∧
    (su2Coord (su2QuatS2 * h * su2QuatS2⁻¹).1 2) ^ 2 = (su2Coord h.1 1) ^ 2 := by
  obtain ⟨u, v, _, hh⟩ := exists_quatMatrix2_of_sun2 h
  let s : ℝ := Real.sqrt (1 / 2 : ℝ)
  have hsq2 : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hsq4 : s ^ 4 = 1 / 4 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hsq2]; norm_num
  have hM : (su2QuatS2 * h * su2QuatS2⁻¹).1 =
      quatMatrix2 ((s : ℂ) + Complex.I * (s : ℂ)) 0 * quatMatrix2 u v *
        star (quatMatrix2 ((s : ℂ) + Complex.I * (s : ℂ)) 0) := by
    change su2QuatS2.1 * h.1 * star su2QuatS2.1 = _
    rw [hh]; rfl
  rw [hM, hh, quatMatrix2_conj]
  constructor
  · rw [su2Coord_quatMatrix2_zero, su2Coord_quatMatrix2_zero]
    simp [map_add, map_mul]
    ring_nf; rw [hsq2]; ring
  · rw [su2Coord_quatMatrix2_two, su2Coord_quatMatrix2_one]
    simp
    ring_nf; rw [hsq4]; ring

/-- Axial `SU(2)` von Mises–Fisher normalizing integral
`z(t) = ∫ exp(t * su2HalfReTr h) ∂(sunHaar 2)`. -/
noncomputable def su2AxialZ (t : ℝ) : ℝ :=
  ∫ h : SUN 2, Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)

theorem su2AxialZ_pos (t : ℝ) : 0 < su2AxialZ t := by
  unfold su2AxialZ
  have hc : Continuous (fun h : SUN 2 => Real.exp (t * su2HalfReTr h)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)
  have hint : Integrable (fun h : SUN 2 => Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : ∀ h : SUN 2, Real.exp (-|t|) ≤ Real.exp (t * su2HalfReTr h) := by
    intro h
    apply Real.exp_le_exp.mpr
    have hu := abs_su2HalfReTr_le_one h
    have hmul : |t * su2HalfReTr h| ≤ |t| * 1 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg t)
    linarith [neg_abs_le (t * su2HalfReTr h)]
  have hconst : (∫ _h : SUN 2, Real.exp (-|t|) ∂(sunHaar 2)) = Real.exp (-|t|) := by
    simp [Measure.real, measure_univ]
  exact lt_of_lt_of_le (Real.exp_pos (-|t|))
    (hconst ▸ integral_mono (integrable_const _) hint hle)

private theorem su2Axial_coord_mean_zero (t : ℝ) (a : Fin 3) :
    (∫ h : SUN 2, su2Coord h.1 a.succ * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0 := by
  fin_cases a
  · change (∫ h : SUN 2, su2Coord h.1 1 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ1
      (fun h => su2Coord h.1 1 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 1 *
          Real.exp (t * su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 0)) =
        fun h => -(su2Coord h.1 1 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, h1, _, _⟩ := su2Coord_conj_J1 h; rw [h0, h1]; ring
    rw [hneg, integral_neg] at hc; linarith
  · change (∫ h : SUN 2, su2Coord h.1 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ0
      (fun h => su2Coord h.1 2 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 2 *
          Real.exp (t * su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0)) =
        fun h => -(su2Coord h.1 2 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, _, h2, _⟩ := su2Coord_conj_J0 h; rw [h0, h2]; ring
    rw [hneg, integral_neg] at hc; linarith
  · change (∫ h : SUN 2, su2Coord h.1 3 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ0
      (fun h => su2Coord h.1 3 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 3 *
          Real.exp (t * su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0)) =
        fun h => -(su2Coord h.1 3 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, _, _, h3⟩ := su2Coord_conj_J0 h; rw [h0, h3]; ring
    rw [hneg, integral_neg] at hc; linarith

private theorem su2Axial_coord_orthog (t : ℝ) {i j : Fin 4} (hij : i ≠ j) :
    (∫ h : SUN 2, su2Coord h.1 i * su2Coord h.1 j *
      Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0 := by
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
  · exact absurd rfl hij
  · change (∫ h : SUN 2, su2Coord h.1 0 * su2Coord h.1 1 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ1
      (fun h => su2Coord h.1 0 * su2Coord h.1 1 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 0 *
          su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 1 *
          Real.exp (t * su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 0)) =
        fun h => -(su2Coord h.1 0 * su2Coord h.1 1 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, h1, _, _⟩ := su2Coord_conj_J1 h; rw [h0, h1]; ring
    rw [hneg, integral_neg] at hc; linarith
  · change (∫ h : SUN 2, su2Coord h.1 0 * su2Coord h.1 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ0
      (fun h => su2Coord h.1 0 * su2Coord h.1 2 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0 *
          su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 2 *
          Real.exp (t * su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0)) =
        fun h => -(su2Coord h.1 0 * su2Coord h.1 2 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, _, h2, _⟩ := su2Coord_conj_J0 h; rw [h0, h2]; ring
    rw [hneg, integral_neg] at hc; linarith
  · change (∫ h : SUN 2, su2Coord h.1 0 * su2Coord h.1 3 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ0
      (fun h => su2Coord h.1 0 * su2Coord h.1 3 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0 *
          su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 3 *
          Real.exp (t * su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0)) =
        fun h => -(su2Coord h.1 0 * su2Coord h.1 3 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, _, _, h3⟩ := su2Coord_conj_J0 h; rw [h0, h3]; ring
    rw [hneg, integral_neg] at hc; linarith
  · change (∫ h : SUN 2, su2Coord h.1 1 * su2Coord h.1 0 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ1
      (fun h => su2Coord h.1 1 * su2Coord h.1 0 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 1 *
          su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 0 *
          Real.exp (t * su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 0)) =
        fun h => -(su2Coord h.1 1 * su2Coord h.1 0 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, h1, _, _⟩ := su2Coord_conj_J1 h; rw [h0, h1]; ring
    rw [hneg, integral_neg] at hc; linarith
  · exact absurd rfl hij
  · change (∫ h : SUN 2, su2Coord h.1 1 * su2Coord h.1 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ0
      (fun h => su2Coord h.1 1 * su2Coord h.1 2 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 1 *
          su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 2 *
          Real.exp (t * su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0)) =
        fun h => -(su2Coord h.1 1 * su2Coord h.1 2 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, h1, h2, _⟩ := su2Coord_conj_J0 h; rw [h0, h1, h2]; ring
    rw [hneg, integral_neg] at hc; linarith
  · change (∫ h : SUN 2, su2Coord h.1 1 * su2Coord h.1 3 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ0
      (fun h => su2Coord h.1 1 * su2Coord h.1 3 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 1 *
          su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 3 *
          Real.exp (t * su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0)) =
        fun h => -(su2Coord h.1 1 * su2Coord h.1 3 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, h1, _, h3⟩ := su2Coord_conj_J0 h; rw [h0, h1, h3]; ring
    rw [hneg, integral_neg] at hc; linarith
  · change (∫ h : SUN 2, su2Coord h.1 2 * su2Coord h.1 0 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ0
      (fun h => su2Coord h.1 2 * su2Coord h.1 0 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 2 *
          su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0 *
          Real.exp (t * su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0)) =
        fun h => -(su2Coord h.1 2 * su2Coord h.1 0 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, _, h2, _⟩ := su2Coord_conj_J0 h; rw [h0, h2]; ring
    rw [hneg, integral_neg] at hc; linarith
  · change (∫ h : SUN 2, su2Coord h.1 2 * su2Coord h.1 1 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ0
      (fun h => su2Coord h.1 2 * su2Coord h.1 1 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 2 *
          su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 1 *
          Real.exp (t * su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0)) =
        fun h => -(su2Coord h.1 2 * su2Coord h.1 1 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, h1, h2, _⟩ := su2Coord_conj_J0 h; rw [h0, h1, h2]; ring
    rw [hneg, integral_neg] at hc; linarith
  · exact absurd rfl hij
  · change (∫ h : SUN 2, su2Coord h.1 2 * su2Coord h.1 3 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ1
      (fun h => su2Coord h.1 2 * su2Coord h.1 3 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 2 *
          su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 3 *
          Real.exp (t * su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 0)) =
        fun h => -(su2Coord h.1 2 * su2Coord h.1 3 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, _, h2, h3⟩ := su2Coord_conj_J1 h; rw [h0, h2, h3]; ring
    rw [hneg, integral_neg] at hc; linarith
  · change (∫ h : SUN 2, su2Coord h.1 3 * su2Coord h.1 0 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ0
      (fun h => su2Coord h.1 3 * su2Coord h.1 0 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 3 *
          su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0 *
          Real.exp (t * su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0)) =
        fun h => -(su2Coord h.1 3 * su2Coord h.1 0 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, _, _, h3⟩ := su2Coord_conj_J0 h; rw [h0, h3]; ring
    rw [hneg, integral_neg] at hc; linarith
  · change (∫ h : SUN 2, su2Coord h.1 3 * su2Coord h.1 1 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ0
      (fun h => su2Coord h.1 3 * su2Coord h.1 1 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 3 *
          su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 1 *
          Real.exp (t * su2Coord (su2QuatJ0 * h * su2QuatJ0⁻¹).1 0)) =
        fun h => -(su2Coord h.1 3 * su2Coord h.1 1 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, h1, _, h3⟩ := su2Coord_conj_J0 h; rw [h0, h1, h3]; ring
    rw [hneg, integral_neg] at hc; linarith
  · change (∫ h : SUN 2, su2Coord h.1 3 * su2Coord h.1 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = 0
    have hc := integral_conj_sunHaar su2QuatJ1
      (fun h => su2Coord h.1 3 * su2Coord h.1 2 * Real.exp (t * su2Coord h.1 0))
    have hneg : (fun h : SUN 2 =>
        su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 3 *
          su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 2 *
          Real.exp (t * su2Coord (su2QuatJ1 * h * su2QuatJ1⁻¹).1 0)) =
        fun h => -(su2Coord h.1 3 * su2Coord h.1 2 * Real.exp (t * su2Coord h.1 0)) := by
      funext h; obtain ⟨h0, _, h2, h3⟩ := su2Coord_conj_J1 h; rw [h0, h2, h3]; ring
    rw [hneg, integral_neg] at hc; linarith
  · exact absurd rfl hij

private theorem su2Axial_transverse_sq_eq (t : ℝ) (a : Fin 3) :
    (∫ h : SUN 2, (su2Coord h.1 a.succ) ^ 2 *
        Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) =
      (1 / 3 : ℝ) * ∫ h : SUN 2, (1 - (su2Coord h.1 0) ^ 2) *
        Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2) := by
  have heq12 : (∫ h : SUN 2, (su2Coord h.1 2) ^ 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) =
      ∫ h : SUN 2, (su2Coord h.1 1) ^ 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2) := by
    have hc := integral_conj_sunHaar su2QuatS2
      (fun h => (su2Coord h.1 2) ^ 2 * Real.exp (t * su2Coord h.1 0))
    have hfn : (fun h : SUN 2 =>
        (su2Coord (su2QuatS2 * h * su2QuatS2⁻¹).1 2) ^ 2 *
          Real.exp (t * su2Coord (su2QuatS2 * h * su2QuatS2⁻¹).1 0)) =
        fun h => (su2Coord h.1 1) ^ 2 * Real.exp (t * su2Coord h.1 0) := by
      funext h; obtain ⟨h0, h2⟩ := su2Coord_conj_S2_sq h; rw [h0, h2]
    rw [hfn] at hc; exact hc.symm
  have heq23 : (∫ h : SUN 2, (su2Coord h.1 3) ^ 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) =
      ∫ h : SUN 2, (su2Coord h.1 2) ^ 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2) := by
    have hc := integral_conj_sunHaar su2QuatS0
      (fun h => (su2Coord h.1 3) ^ 2 * Real.exp (t * su2Coord h.1 0))
    have hfn : (fun h : SUN 2 =>
        (su2Coord (su2QuatS0 * h * su2QuatS0⁻¹).1 3) ^ 2 *
          Real.exp (t * su2Coord (su2QuatS0 * h * su2QuatS0⁻¹).1 0)) =
        fun h => (su2Coord h.1 2) ^ 2 * Real.exp (t * su2Coord h.1 0) := by
      funext h; obtain ⟨h0, h3⟩ := su2Coord_conj_S0_sq h; rw [h0, h3]
    rw [hfn] at hc; exact hc.symm
  have hi (j : Fin 4) : Integrable (fun h : SUN 2 =>
      (su2Coord h.1 j) ^ 2 * Real.exp (t * su2Coord h.1 0)) (sunHaar 2) :=
    (((continuous_su2Coord_sun j).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_su2Coord_sun 0)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : (∫ h : SUN 2, (1 - (su2Coord h.1 0) ^ 2) *
        Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) =
      (∫ h : SUN 2, (su2Coord h.1 1) ^ 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) +
      (∫ h : SUN 2, (su2Coord h.1 2) ^ 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) +
      (∫ h : SUN 2, (su2Coord h.1 3) ^ 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) := by
    have hpt : (fun h : SUN 2 => (1 - (su2Coord h.1 0) ^ 2) * Real.exp (t * su2Coord h.1 0)) =
        fun h => ∑ b : Fin 3, (su2Coord h.1 b.succ) ^ 2 * Real.exp (t * su2Coord h.1 0) := by
      funext h
      have h1 := su2Coord_sun_sq_sum h
      rw [Fin.sum_univ_four] at h1
      have h1' : 1 - (su2Coord h.1 0) ^ 2 =
          (su2Coord h.1 1) ^ 2 + (su2Coord h.1 2) ^ 2 + (su2Coord h.1 3) ^ 2 := by linarith
      rw [h1', Fin.sum_univ_three]
      change ((su2Coord h.1 1) ^ 2 + (su2Coord h.1 2) ^ 2 + (su2Coord h.1 3) ^ 2) *
          Real.exp (t * su2Coord h.1 0) =
        (su2Coord h.1 1) ^ 2 * Real.exp (t * su2Coord h.1 0) +
          (su2Coord h.1 2) ^ 2 * Real.exp (t * su2Coord h.1 0) +
          (su2Coord h.1 3) ^ 2 * Real.exp (t * su2Coord h.1 0)
      ring
    rw [hpt, integral_finsetSum Finset.univ fun b _ => hi b.succ, Fin.sum_univ_three]
    rfl
  fin_cases a
  · change (∫ h : SUN 2, (su2Coord h.1 1) ^ 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = _; linarith
  · change (∫ h : SUN 2, (su2Coord h.1 2) ^ 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = _; linarith
  · change (∫ h : SUN 2, (su2Coord h.1 3) ^ 2 * Real.exp (t * su2Coord h.1 0) ∂(sunHaar 2)) = _; linarith

/-- From `su2_haar_dysonSchwinger_affine t 0 1 1`, `E_t[1 - u²] ≥ 3 / (4 + t)` for all `t ≥ 0`. -/
theorem su2Axial_one_sub_sq_ge {t : ℝ} (ht : 0 ≤ t) :
    (3 / (4 + t)) * su2AxialZ t ≤
      ∫ h : SUN 2, (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2) := by
  have hds0 := su2_haar_dysonSchwinger_affine t 0 1 (1 : SUN 2)
  simp only [inv_one, mul_one, zero_add, one_mul] at hds0
  have hds : (∫ g : SUN 2,
      ((1 + t * su2HalfReTr g) * (1 - (su2HalfReTr g) ^ 2) - 3 * (su2HalfReTr g) ^ 2) *
        Real.exp (t * su2HalfReTr g) ∂(sunHaar 2)) = 0 := by
    convert hds0 using 2; funext g; ring
  have hle : ∀ h : SUN 2,
      ((1 + t * su2HalfReTr h) * (1 - (su2HalfReTr h) ^ 2) - 3 * (su2HalfReTr h) ^ 2) *
          Real.exp (t * su2HalfReTr h) ≤
        ((4 + t) * (1 - (su2HalfReTr h) ^ 2) - 3) * Real.exp (t * su2HalfReTr h) := by
    intro h
    have hu := abs_su2HalfReTr_le_one h
    have hu_le : su2HalfReTr h ≤ 1 := (abs_le.mp hu).2
    have h1_nn : 0 ≤ 1 - (su2HalfReTr h) ^ 2 := by nlinarith [abs_le.mp hu]
    have hexp_pos : 0 ≤ Real.exp (t * su2HalfReTr h) := (Real.exp_pos _).le
    have hdiff : ((4 + t) * (1 - (su2HalfReTr h) ^ 2) - 3) -
        ((1 + t * su2HalfReTr h) * (1 - (su2HalfReTr h) ^ 2) - 3 * (su2HalfReTr h) ^ 2) =
        t * (1 - su2HalfReTr h) * (1 - (su2HalfReTr h) ^ 2) := by ring
    have hnn : 0 ≤ t * (1 - su2HalfReTr h) * (1 - (su2HalfReTr h) ^ 2) :=
      mul_nonneg (mul_nonneg ht (by linarith)) h1_nn
    nlinarith [mul_nonneg hnn hexp_pos]
  have hint1 : Integrable (fun h : SUN 2 =>
      ((1 + t * su2HalfReTr h) * (1 - (su2HalfReTr h) ^ 2) - 3 * (su2HalfReTr h) ^ 2) *
        Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
    ((((continuous_const.add (continuous_const.mul continuous_su2HalfReTr)).mul
      (continuous_const.sub (continuous_su2HalfReTr.pow 2))).sub
      (continuous_const.mul (continuous_su2HalfReTr.pow 2))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_m : Integrable (fun h : SUN 2 =>
      (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
    ((continuous_const.sub (continuous_su2HalfReTr.pow 2)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_z : Integrable (fun h : SUN 2 => Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun h : SUN 2 =>
      ((4 + t) * (1 - (su2HalfReTr h) ^ 2) - 3) * Real.exp (t * su2HalfReTr h)) (sunHaar 2) := by
    have heq : (fun h : SUN 2 =>
        ((4 + t) * (1 - (su2HalfReTr h) ^ 2) - 3) * Real.exp (t * su2HalfReTr h)) =
        fun h => (4 + t) * ((1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h)) -
          3 * Real.exp (t * su2HalfReTr h) := by funext h; ring
    rw [heq]
    exact (hint_m.const_mul (4 + t)).sub (hint_z.const_mul 3)
  have hmono := integral_mono hint1 hint2 hle
  rw [hds] at hmono
  have hsplit : (∫ h : SUN 2,
      ((4 + t) * (1 - (su2HalfReTr h) ^ 2) - 3) * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) =
      (4 + t) * (∫ h : SUN 2, (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) -
        3 * su2AxialZ t := by
    have heq : (fun h : SUN 2 =>
        ((4 + t) * (1 - (su2HalfReTr h) ^ 2) - 3) * Real.exp (t * su2HalfReTr h)) =
        fun h => (4 + t) * ((1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h)) -
          3 * Real.exp (t * su2HalfReTr h) := by funext h; ring
    rw [heq, integral_sub (hint_m.const_mul (4 + t)) (hint_z.const_mul 3),
      integral_const_mul, integral_const_mul]
    rfl
  rw [hsplit] at hmono
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  linarith

/-- Score-Lipschitz axial variance lower bound: `E_t[1 - u²] ≤ (3 + 2 t) * Var_t(u)` for `t ≥ 0`. -/
theorem su2Axial_var_u_ge {t : ℝ} (ht : 0 ≤ t) :
    let Z := su2AxialZ t
    let R := (∫ h : SUN 2, su2HalfReTr h * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) / Z
    (∫ h : SUN 2, (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) / Z ≤
      (3 + 2 * t) *
        ((∫ h : SUN 2, (su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) / Z) := by
  intro Z R
  have hZ : 0 < Z := su2AxialZ_pos t
  -- Double-copy bound via `((3 + 2 t) (u - R) - (s(u) - E_t[s]))`: note `E_t[3 u - t(1 - u²)] = 0`!
  have hscore_zero : (∫ h : SUN 2,
      (3 * su2HalfReTr h - t * (1 - (su2HalfReTr h) ^ 2)) *
        Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) = 0 := by
    have hds0 := su2_haar_dysonSchwinger_affine t 1 0 (1 : SUN 2)
    simp only [inv_one, mul_one, zero_mul, add_zero, zero_add] at hds0
    have hneg : (fun h : SUN 2 =>
        (3 * su2HalfReTr h - t * (1 - (su2HalfReTr h) ^ 2)) * Real.exp (t * su2HalfReTr h)) =
        fun h => -((t * (1 - (su2HalfReTr h) ^ 2) - 3 * su2HalfReTr h) *
          Real.exp (t * su2HalfReTr h)) := by funext h; ring
    rw [hneg, integral_neg, hds0, neg_zero]
  have hcov_eq : (∫ h : SUN 2,
      (su2HalfReTr h - R) *
        ((3 * su2HalfReTr h - t * (1 - (su2HalfReTr h) ^ 2)) -
          (3 * R - t * (1 - R ^ 2))) *
        Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) =
      ∫ h : SUN 2, (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2) := by
    have hds1_raw := su2_haar_dysonSchwinger_affine t 0 1 (1 : SUN 2)
    simp only [inv_one, mul_one, zero_add, one_mul] at hds1_raw
    have hds1 : (∫ g : SUN 2,
        ((1 + t * su2HalfReTr g) * (1 - (su2HalfReTr g) ^ 2) - 3 * (su2HalfReTr g) ^ 2) *
          Real.exp (t * su2HalfReTr g) ∂(sunHaar 2)) = 0 := by
      convert hds1_raw using 2; funext g; ring
    set c_R : ℝ := 3 * R - t * (1 - R ^ 2)
    have hint_z : Integrable (fun h : SUN 2 => Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_u : Integrable (fun h : SUN 2 =>
        su2HalfReTr h * Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
      (continuous_su2HalfReTr.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_s : Integrable (fun h : SUN 2 =>
        (3 * su2HalfReTr h - t * (1 - (su2HalfReTr h) ^ 2)) *
          Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
      (((continuous_const.mul continuous_su2HalfReTr).sub
        (continuous_const.mul (continuous_const.sub (continuous_su2HalfReTr.pow 2)))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_m : Integrable (fun h : SUN 2 =>
        (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
      ((continuous_const.sub (continuous_su2HalfReTr.pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_ds1 : Integrable (fun h : SUN 2 =>
        ((1 + t * su2HalfReTr h) * (1 - (su2HalfReTr h) ^ 2) - 3 * (su2HalfReTr h) ^ 2) *
          Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
      ((((continuous_const.add (continuous_const.mul continuous_su2HalfReTr)).mul
        (continuous_const.sub (continuous_su2HalfReTr.pow 2))).sub
        (continuous_const.mul (continuous_su2HalfReTr.pow 2))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_A : Integrable (fun h : SUN 2 =>
        (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h) -
          ((1 + t * su2HalfReTr h) * (1 - (su2HalfReTr h) ^ 2) - 3 * (su2HalfReTr h) ^ 2) *
            Real.exp (t * su2HalfReTr h)) (sunHaar 2) := hint_m.sub hint_ds1
    have hint_B1 : Integrable (fun h : SUN 2 =>
        R * ((3 * su2HalfReTr h - t * (1 - (su2HalfReTr h) ^ 2)) * Real.exp (t * su2HalfReTr h)) +
          c_R * (su2HalfReTr h * Real.exp (t * su2HalfReTr h))) (sunHaar 2) :=
      (hint_s.const_mul R).add (hint_u.const_mul c_R)
    have hint_B : Integrable (fun h : SUN 2 =>
        (R * ((3 * su2HalfReTr h - t * (1 - (su2HalfReTr h) ^ 2)) * Real.exp (t * su2HalfReTr h)) +
          c_R * (su2HalfReTr h * Real.exp (t * su2HalfReTr h))) -
          (c_R * R) * Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
      hint_B1.sub (hint_z.const_mul (c_R * R))
    have hpt : (fun h : SUN 2 =>
        (su2HalfReTr h - R) *
          ((3 * su2HalfReTr h - t * (1 - (su2HalfReTr h) ^ 2)) - c_R) *
          Real.exp (t * su2HalfReTr h)) =
        fun h =>
          ((1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h) -
            ((1 + t * su2HalfReTr h) * (1 - (su2HalfReTr h) ^ 2) - 3 * (su2HalfReTr h) ^ 2) *
              Real.exp (t * su2HalfReTr h)) -
          ((R * ((3 * su2HalfReTr h - t * (1 - (su2HalfReTr h) ^ 2)) *
              Real.exp (t * su2HalfReTr h)) +
            c_R * (su2HalfReTr h * Real.exp (t * su2HalfReTr h))) -
            (c_R * R) * Real.exp (t * su2HalfReTr h)) := by
      funext h; ring
    rw [hpt, integral_sub hint_A hint_B,
      integral_sub hint_m hint_ds1,
      integral_sub hint_B1 (hint_z.const_mul (c_R * R)),
      integral_add (hint_s.const_mul R) (hint_u.const_mul c_R),
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hRZ : ∫ h : SUN 2, su2HalfReTr h * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2) = R * Z := by
      dsimp only [R, Z]; exact (div_mul_cancel₀ _ hZ.ne').symm
    have hZZ : ∫ h : SUN 2, Real.exp (t * su2HalfReTr h) ∂(sunHaar 2) = Z := rfl
    rw [hds1, hscore_zero, hRZ, hZZ]
    ring
  -- Pointwise Lipschitz bound at `R`: since `|u| ≤ 1` and `|R| ≤ 1`,
  -- `(u - R) * ((3 u - t(1 - u²)) - (3 R - t(1 - R²))) = (3 + t(u + R)) (u - R)² ≤ (3 + 2 t) (u - R)²`!
  have hR_le : |R| ≤ 1 := by
    dsimp only [R]
    rw [abs_div, abs_of_pos hZ, div_le_one hZ]
    calc
      |∫ h : SUN 2, su2HalfReTr h * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)|
          ≤ ∫ h : SUN 2, |su2HalfReTr h * Real.exp (t * su2HalfReTr h)| ∂(sunHaar 2) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ h : SUN 2, Real.exp (t * su2HalfReTr h) ∂(sunHaar 2) := by
          refine integral_mono
            (((continuous_su2HalfReTr.mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr))).abs).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            fun h => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_su2HalfReTr_le_one h)
      _ = Z := rfl
  have hpt_le : ∀ h : SUN 2,
      (su2HalfReTr h - R) *
          ((3 * su2HalfReTr h - t * (1 - (su2HalfReTr h) ^ 2)) -
            (3 * R - t * (1 - R ^ 2))) *
          Real.exp (t * su2HalfReTr h) ≤
        (3 + 2 * t) * ((su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h)) := by
    intro h
    have hu := abs_su2HalfReTr_le_one h
    have hfac : (su2HalfReTr h - R) *
        ((3 * su2HalfReTr h - t * (1 - (su2HalfReTr h) ^ 2)) - (3 * R - t * (1 - R ^ 2))) =
        (3 + t * (su2HalfReTr h + R)) * (su2HalfReTr h - R) ^ 2 := by ring
    rw [hfac]
    have hsum_le : su2HalfReTr h + R ≤ 2 := by
      linarith [(abs_le.mp hu).2, (abs_le.mp hR_le).2]
    have hcoef : 3 + t * (su2HalfReTr h + R) ≤ 3 + 2 * t := by nlinarith
    have hnn : 0 ≤ (su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h) :=
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right hcoef hnn]
  have hint_lhs : Integrable (fun h : SUN 2 =>
      (su2HalfReTr h - R) *
        ((3 * su2HalfReTr h - t * (1 - (su2HalfReTr h) ^ 2)) -
          (3 * R - t * (1 - R ^ 2))) *
        Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
    ((((continuous_su2HalfReTr.sub continuous_const).mul
      (((continuous_const.mul continuous_su2HalfReTr).sub
        (continuous_const.mul (continuous_const.sub (continuous_su2HalfReTr.pow 2)))).sub
        continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun h : SUN 2 =>
      (3 + 2 * t) * ((su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h))) (sunHaar 2) :=
    (continuous_const.mul (((continuous_su2HalfReTr.sub continuous_const).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono hint_lhs hint_rhs hpt_le
  rw [hcov_eq, integral_const_mul] at hmono
  rw [← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right hZ).mpr hmono

private theorem su2HalfReTr_conj_cancel (V h : SUN 2) :
    su2HalfReTr (V * h * V⁻¹) = su2HalfReTr h := by
  unfold su2HalfReTr
  have hmat : (V * h * V⁻¹).1.trace = h.1.trace := by
    calc
      (V.1 * h.1 * (V⁻¹).1).trace = ((V⁻¹).1 * (V.1 * h.1)).trace :=
        Matrix.trace_mul_comm _ _
      _ = (((V⁻¹ * V).1) * h.1).trace := by rw [← Matrix.mul_assoc]; rfl
      _ = h.1.trace := by simp
  rw [hmat]

private theorem su2HalfReTr_mul_left_comm (V h S : SUN 2) :
    su2HalfReTr ((V * h) * S) = su2HalfReTr (h * (S * V)) := by
  unfold su2HalfReTr
  have hmat : ((V * h) * S).1.trace = (h * (S * V)).1.trace := by
    calc
      (V.1 * h.1 * S.1).trace = (V.1 * (h.1 * S.1)).trace := by rw [Matrix.mul_assoc]
      _ = ((h.1 * S.1) * V.1).trace := Matrix.trace_mul_comm _ _
      _ = (h.1 * (S.1 * V.1)).trace := by rw [Matrix.mul_assoc]
  rw [hmat]

private theorem su2VmfZ_eq_su2AxialZ (t : ℝ) (V : SUN 2) :
    (∫ g : SUN 2, Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) = su2AxialZ t := by
  have hl := integral_mul_left_eq_self (μ := sunHaar 2)
    (fun g : SUN 2 => Real.exp (t * su2HalfReTr (g * V⁻¹))) V
  simp_rw [su2HalfReTr_conj_cancel V] at hl
  exact hl.symm

/-- **4-Component `SU(2)` von Mises–Fisher Linear Trace Variance Lower Bound (`t ≥ 0`)**:
Under the single-link conditional density proportional to `exp(t * su2HalfReTr (g * V⁻¹))` on
`sunHaar 2`, for every finite weighted sum `f(g) = ∑_{p ∈ s} c_p * su2HalfReTr (g * S_p)`,
`Var_{t, V}(f) ≥ (3 / ((4 + t)(3 + 2 t))) * ∑_{i : Fin 4} (su2Coord (∑_{p ∈ s} c_p • S_p) i)²`. -/
theorem su2_haar_vmf_linear_var_ge {α : Type*} (s : Finset α) (c : α → ℝ) (S : α → SUN 2)
    {t : ℝ} (ht : 0 ≤ t) (V : SUN 2) :
    let Z := ∫ g : SUN 2, Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)
    let f : SUN 2 → ℝ := fun g => ∑ p ∈ s, c p * su2HalfReTr (g * S p)
    let μ_f := (∫ g : SUN 2, f g * Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) / Z
    (3 / ((4 + t) * (3 + 2 * t))) *
        (∑ i : Fin 4, (su2Coord (∑ p ∈ s, (c p : ℂ) • (S p).1) i) ^ 2) ≤
      (∫ g : SUN 2, (f g - μ_f) ^ 2 * Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) / Z := by
  intro Z f μ_f
  have hZ_eq : Z = su2AxialZ t := su2VmfZ_eq_su2AxialZ t V
  have hZ : 0 < su2AxialZ t := su2AxialZ_pos t
  let K : Matrix (Fin 2) (Fin 2) ℂ := ∑ p ∈ s, (c p : ℂ) • (S p * V).1
  let y : Fin 4 → ℝ := su2Coord K
  have hy_norm : (∑ i : Fin 4, (y i) ^ 2) =
      ∑ i : Fin 4, (su2Coord (∑ p ∈ s, (c p : ℂ) • (S p).1) i) ^ 2 := by
    have hK_mul : K = (∑ p ∈ s, (c p : ℂ) • (S p).1) * V.1 := by
      dsimp only [K]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.smul_mul]; rfl
    dsimp only [y]
    rw [hK_mul]
    exact su2Coord_realSpan_mul_right_sq_sum s c S V
  have hf_rot : ∀ h : SUN 2, f (V * h) =
      su2Coord h.1 0 * y 0 - ∑ a : Fin 3, su2Coord h.1 a.succ * y a.succ := by
    intro h
    dsimp only [f, y, K]
    have hrew : (∑ p ∈ s, c p * su2HalfReTr ((V * h) * S p)) =
        ∑ p ∈ s, c p * su2HalfReTr (h * (S p * V)) :=
      Finset.sum_congr rfl fun p _ => by rw [su2HalfReTr_mul_left_comm]
    rw [hrew]
    exact su2HalfReTr_realSpan_eq_coord s c (fun p => S p * V) h
  let R : ℝ := (∫ h : SUN 2, su2HalfReTr h * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) / su2AxialZ t
  have hμ_eq : μ_f = R * y 0 := by
    dsimp only [μ_f]
    rw [hZ_eq]
    have hl := integral_mul_left_eq_self (μ := sunHaar 2)
      (fun g : SUN 2 => f g * Real.exp (t * su2HalfReTr (g * V⁻¹))) V
    simp_rw [su2HalfReTr_conj_cancel V, hf_rot] at hl
    rw [← hl]
    have hi_q (i : Fin 4) : Integrable (fun h : SUN 2 =>
        su2Coord h.1 i * Real.exp (t * su2Coord h.1 0)) (sunHaar 2) :=
      ((continuous_su2Coord_sun i).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_su2Coord_sun 0)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt' : (fun h : SUN 2 =>
        (su2Coord h.1 0 * y 0 - ∑ a : Fin 3, su2Coord h.1 a.succ * y a.succ) *
          Real.exp (t * su2HalfReTr h)) =
        fun h => y 0 * (su2Coord h.1 0 * Real.exp (t * su2Coord h.1 0)) -
          ∑ a : Fin 3, y a.succ * (su2Coord h.1 a.succ * Real.exp (t * su2Coord h.1 0)) := by
      funext h
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      change (su2Coord h.1 0 * y 0 -
          (su2Coord h.1 1 * y 1 + su2Coord h.1 2 * y 2 + su2Coord h.1 3 * y 3)) *
          Real.exp (t * su2Coord h.1 0) =
        y 0 * (su2Coord h.1 0 * Real.exp (t * su2Coord h.1 0)) -
          (y 1 * (su2Coord h.1 1 * Real.exp (t * su2Coord h.1 0)) +
            y 2 * (su2Coord h.1 2 * Real.exp (t * su2Coord h.1 0)) +
            y 3 * (su2Coord h.1 3 * Real.exp (t * su2Coord h.1 0)))
      ring
    have hi_sum : Integrable (fun h : SUN 2 =>
        ∑ a : Fin 3, y a.succ * (su2Coord h.1 a.succ * Real.exp (t * su2Coord h.1 0))) (sunHaar 2) :=
      integrable_finsetSum Finset.univ fun a _ => (hi_q a.succ).const_mul (y a.succ)
    rw [hpt', integral_sub ((hi_q 0).const_mul (y 0)) hi_sum,
      integral_finsetSum Finset.univ fun a _ => (hi_q a.succ).const_mul (y a.succ),
      Fin.sum_univ_three]
    simp only [integral_const_mul,
      su2Axial_coord_mean_zero t 0, su2Axial_coord_mean_zero t 1, su2Axial_coord_mean_zero t 2,
      mul_zero, add_zero, sub_zero]
    dsimp only [R]
    change (y 0 * ∫ h : SUN 2, su2HalfReTr h * Real.exp (t * su2HalfReTr h) ∂sunHaar 2) /
        su2AxialZ t = _
    ring
  -- Now expand `∫ (f g - μ_f)² exp(...)` after `g = V * h`: all cross-terms integrate to `0`!
  have hvar_eq : (∫ g : SUN 2, (f g - μ_f) ^ 2 * Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) =
      (y 0) ^ 2 * (∫ h : SUN 2, (su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) +
      ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) *
        ((1 / 3 : ℝ) * ∫ h : SUN 2, (1 - (su2HalfReTr h) ^ 2) *
          Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) := by
    rw [hμ_eq]
    have hl := integral_mul_left_eq_self (μ := sunHaar 2)
      (fun g : SUN 2 => (f g - R * y 0) ^ 2 * Real.exp (t * su2HalfReTr (g * V⁻¹))) V
    simp_rw [su2HalfReTr_conj_cancel V, hf_rot] at hl
    rw [← hl]
    let w : SUN 2 → ℝ := fun h => Real.exp (t * su2Coord h.1 0)
    have hw_c : Continuous w :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_su2Coord_sun 0))
    let d0 : SUN 2 → ℝ := fun h => (su2Coord h.1 0 - R) * y 0
    let d1 : SUN 2 → ℝ := fun h => -(su2Coord h.1 1 * y 1 + su2Coord h.1 2 * y 2 + su2Coord h.1 3 * y 3)
    have hd0_c : Continuous d0 := ((continuous_su2Coord_sun 0).sub continuous_const).mul continuous_const
    have hd1_c : Continuous d1 := (((continuous_su2Coord_sun 1).mul continuous_const).add
      ((continuous_su2Coord_sun 2).mul continuous_const) |>.add
      ((continuous_su2Coord_sun 3).mul continuous_const)).neg
    have hsplit1 : (fun h : SUN 2 =>
        (su2Coord h.1 0 * y 0 - ∑ a : Fin 3, su2Coord h.1 a.succ * y a.succ - R * y 0) ^ 2 *
          Real.exp (t * su2HalfReTr h)) =
        fun h => (d0 h ^ 2 * w h + d1 h ^ 2 * w h) + (2 * d0 h * d1 h) * w h := by
      funext h
      rw [Fin.sum_univ_three]
      dsimp only [d0, d1, w]
      change (su2Coord h.1 0 * y 0 -
          (su2Coord h.1 1 * y 1 + su2Coord h.1 2 * y 2 + su2Coord h.1 3 * y 3) - R * y 0) ^ 2 *
          Real.exp (t * su2Coord h.1 0) = _
      ring
    have hi_d0 : Integrable (fun h => d0 h ^ 2 * w h) (sunHaar 2) :=
      ((hd0_c.pow 2).mul hw_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_d1 : Integrable (fun h => d1 h ^ 2 * w h) (sunHaar 2) :=
      ((hd1_c.pow 2).mul hw_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_d01 : Integrable (fun h => d0 h ^ 2 * w h + d1 h ^ 2 * w h) (sunHaar 2) :=
      hi_d0.add hi_d1
    have hi_cr : Integrable (fun h => (2 * d0 h * d1 h) * w h) (sunHaar 2) :=
      (((continuous_const.mul hd0_c).mul hd1_c).mul hw_c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hsplit1, integral_add hi_d01 hi_cr, integral_add hi_d0 hi_d1]
    -- Show `∫ (2 * d0 h * d1 h) * w h = 0`:
    have hsucc0 : (0 : Fin 3).succ = 1 := rfl
    have hsucc1 : (1 : Fin 3).succ = 2 := rfl
    have hsucc2 : (2 : Fin 3).succ = 3 := rfl
    have hcr_zero : (∫ h : SUN 2, (2 * d0 h * d1 h) * w h ∂(sunHaar 2)) = 0 := by
      have hi_0a (a : Fin 3) : Integrable (fun h : SUN 2 =>
          su2Coord h.1 0 * su2Coord h.1 a.succ * w h) (sunHaar 2) :=
        (((continuous_su2Coord_sun 0).mul (continuous_su2Coord_sun a.succ)).mul hw_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi_a (a : Fin 3) : Integrable (fun h : SUN 2 =>
          su2Coord h.1 a.succ * w h) (sunHaar 2) :=
        ((continuous_su2Coord_sun a.succ).mul hw_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi_term (a : Fin 3) : Integrable (fun h : SUN 2 =>
          (-2 * y 0 * y a.succ) * (su2Coord h.1 0 * su2Coord h.1 a.succ * w h) +
            (2 * R * y 0 * y a.succ) * (su2Coord h.1 a.succ * w h)) (sunHaar 2) :=
        ((hi_0a a).const_mul _).add ((hi_a a).const_mul _)
      have hcr_pt : (fun h : SUN 2 => (2 * d0 h * d1 h) * w h) =
          fun h => ∑ a : Fin 3,
            ((-2 * y 0 * y a.succ) * (su2Coord h.1 0 * su2Coord h.1 a.succ * w h) +
              (2 * R * y 0 * y a.succ) * (su2Coord h.1 a.succ * w h)) := by
        funext h; rw [Fin.sum_univ_three, hsucc0, hsucc1, hsucc2]; dsimp only [d0, d1]; ring
      rw [hcr_pt, integral_finsetSum Finset.univ fun a _ => hi_term a]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [integral_add ((hi_0a a).const_mul _) ((hi_a a).const_mul _),
        integral_const_mul, integral_const_mul]
      dsimp only [w]
      rw [su2Axial_coord_mean_zero t a,
        su2Axial_coord_orthog t (Fin.succ_ne_zero a).symm]
      ring
    -- Show `∫ d1 h ^ 2 * w h = (y1² + y2² + y3²) * (1/3) ∫ (1 - u²) w`:
    have hd1_eq : (∫ h : SUN 2, d1 h ^ 2 * w h ∂(sunHaar 2)) =
        ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) *
          ((1 / 3 : ℝ) * ∫ h : SUN 2, (1 - (su2HalfReTr h) ^ 2) *
            Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) := by
      have hi_ij (i j : Fin 4) : Integrable (fun h : SUN 2 =>
          su2Coord h.1 i * su2Coord h.1 j * w h) (sunHaar 2) :=
        (((continuous_su2Coord_sun i).mul (continuous_su2Coord_sun j)).mul hw_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi_sq (i : Fin 4) : Integrable (fun h : SUN 2 =>
          (su2Coord h.1 i) ^ 2 * w h) (sunHaar 2) :=
        (((continuous_su2Coord_sun i).pow 2).mul hw_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hd1_pt : (fun h : SUN 2 => d1 h ^ 2 * w h) =
          fun h =>
            (∑ a : Fin 3, (y a.succ) ^ 2 * ((su2Coord h.1 a.succ) ^ 2 * w h)) +
            ((2 * y 1 * y 2) * (su2Coord h.1 1 * su2Coord h.1 2 * w h) +
              ((2 * y 1 * y 3) * (su2Coord h.1 1 * su2Coord h.1 3 * w h) +
                (2 * y 2 * y 3) * (su2Coord h.1 2 * su2Coord h.1 3 * w h))) := by
        funext h; rw [Fin.sum_univ_three, hsucc0, hsucc1, hsucc2]; dsimp only [d1]; ring
      have hi_p1 : Integrable (fun h : SUN 2 =>
          ∑ a : Fin 3, (y a.succ) ^ 2 * ((su2Coord h.1 a.succ) ^ 2 * w h)) (sunHaar 2) :=
        integrable_finsetSum Finset.univ fun a _ => (hi_sq a.succ).const_mul _
      have hi_p23 : Integrable (fun h : SUN 2 =>
          (2 * y 1 * y 3) * (su2Coord h.1 1 * su2Coord h.1 3 * w h) +
            (2 * y 2 * y 3) * (su2Coord h.1 2 * su2Coord h.1 3 * w h)) (sunHaar 2) :=
        ((hi_ij 1 3).const_mul _).add ((hi_ij 2 3).const_mul _)
      have hi_p2 : Integrable (fun h : SUN 2 =>
          (2 * y 1 * y 2) * (su2Coord h.1 1 * su2Coord h.1 2 * w h) +
            ((2 * y 1 * y 3) * (su2Coord h.1 1 * su2Coord h.1 3 * w h) +
              (2 * y 2 * y 3) * (su2Coord h.1 2 * su2Coord h.1 3 * w h))) (sunHaar 2) :=
        ((hi_ij 1 2).const_mul _).add hi_p23
      rw [hd1_pt, integral_add hi_p1 hi_p2,
        integral_finsetSum Finset.univ fun a _ => (hi_sq a.succ).const_mul _,
        integral_add ((hi_ij 1 2).const_mul _) hi_p23,
        integral_add ((hi_ij 1 3).const_mul _) ((hi_ij 2 3).const_mul _)]
      dsimp only [w]
      simp only [integral_const_mul,
        su2Axial_coord_orthog t (by decide : (1 : Fin 4) ≠ 2),
        su2Axial_coord_orthog t (by decide : (1 : Fin 4) ≠ 3),
        su2Axial_coord_orthog t (by decide : (2 : Fin 4) ≠ 3),
        mul_zero, add_zero]
      rw [Fin.sum_univ_three,
        su2Axial_transverse_sq_eq t 0, su2Axial_transverse_sq_eq t 1, su2Axial_transverse_sq_eq t 2,
        hsucc0, hsucc1, hsucc2]
      simp only [su2Coord_sun_zero]
      ring
    have hd0_eq : (∫ h : SUN 2, d0 h ^ 2 * w h ∂(sunHaar 2)) =
        (y 0) ^ 2 * ∫ h : SUN 2, (su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2) := by
      have hpt0 : (fun h : SUN 2 => d0 h ^ 2 * w h) =
          fun h => (y 0) ^ 2 * ((su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h)) := by
        funext h; dsimp only [d0, w]; rw [su2Coord_sun_zero]; ring
      rw [hpt0, integral_const_mul]
    rw [hcr_zero, add_zero, hd0_eq, hd1_eq]
  -- Combine `su2Axial_one_sub_sq_ge` and `su2Axial_var_u_ge`!
  rw [hZ_eq, hvar_eq, ← hy_norm, Fin.sum_univ_four]
  have hm_ge : 3 / (4 + t) ≤
      (∫ h : SUN 2, (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) /
        su2AxialZ t := by
    rw [le_div_iff₀ hZ]
    exact su2Axial_one_sub_sq_ge ht
  have hv_ge := su2Axial_var_u_ge ht
  dsimp only at hv_ge
  have hv_floor : 3 / ((4 + t) * (3 + 2 * t)) ≤
      (∫ h : SUN 2, (su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) /
        su2AxialZ t := by
    have h1 : 3 / (4 + t) ≤ (3 + 2 * t) *
        ((∫ h : SUN 2, (su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) /
          su2AxialZ t) := le_trans hm_ge hv_ge
    have hpos : 0 < 3 + 2 * t := by linarith
    have hdiv : (3 / (4 + t)) / (3 + 2 * t) = 3 / ((4 + t) * (3 + 2 * t)) := div_div _ _ _
    rw [← hdiv, div_le_iff₀ hpos, mul_comm]
    exact h1
  have htr_floor : 3 / ((4 + t) * (3 + 2 * t)) ≤
      (1 / 3 : ℝ) *
        ((∫ h : SUN 2, (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) /
          su2AxialZ t) := by
    have h3 : (1 / (3 + 2 * t)) ≤ (1 / 3 : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h4 : 0 ≤ 3 / (4 + t) := div_nonneg (by norm_num) (by linarith)
    calc
      3 / ((4 + t) * (3 + 2 * t)) = (1 / (3 + 2 * t)) * (3 / (4 + t)) := by
          field_simp [show (4 + t) ≠ 0 by linarith, show (3 + 2 * t) ≠ 0 by linarith]
      _ ≤ (1 / 3 : ℝ) *
          ((∫ h : SUN 2, (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) /
            su2AxialZ t) :=
        mul_le_mul h3 hm_ge h4 (by norm_num)
  rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc]
  have h0 := mul_le_mul_of_nonneg_left hv_floor (sq_nonneg (y 0))
  have h123 := mul_le_mul_of_nonneg_left htr_floor
    (by positivity : 0 ≤ (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2)
  linarith

/-- **Single-Link Staple Trace-Variance Floor (`t ≥ 0`)**:
For any `A, B, V ∈ SUN 2` and `t ≥ 0`, under the `SU(2)` vMF law `∝ exp(t * su2HalfReTr (g * V⁻¹))`,
the total 4-component `su2Coord` variance of the rotated inverse staple `A * g⁻¹ * B` equals
`1 - R(t)²` and satisfies
`3 * (4 + 2 t) / ((4 + t)(3 + 2 t)) ≤ ∑_{i : Fin 4} Var_{t, V}(su2Coord (A * g⁻¹ * B) i)`. -/
theorem su2_haar_vmf_staple_traceVar_ge {t : ℝ} (ht : 0 ≤ t) (V A B : SUN 2) :
    let Z := ∫ g : SUN 2, Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)
    let μ_i : Fin 4 → ℝ := fun i =>
      (∫ g : SUN 2, su2Coord (A * g⁻¹ * B).1 i *
        Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) / Z
    (3 * (4 + 2 * t)) / ((4 + t) * (3 + 2 * t)) ≤
      ∑ i : Fin 4,
        ((∫ g : SUN 2, (su2Coord (A * g⁻¹ * B).1 i - μ_i i) ^ 2 *
          Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) / Z) := by
  intro Z μ_i
  have hZ_eq : Z = su2AxialZ t := su2VmfZ_eq_su2AxialZ t V
  have hZ : 0 < su2AxialZ t := su2AxialZ_pos t
  have hZ_pos : 0 < Z := hZ_eq ▸ hZ
  let R : ℝ := (∫ h : SUN 2, su2HalfReTr h * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) / su2AxialZ t
  let W₀ : SUN 2 := A * (V⁻¹ * B)
  -- Express `su2Coord (A * (V * h)⁻¹ * B).1 i` linearly in `su2Coord h.1`!
  have hcoord_rot : ∀ (h : SUN 2) (i : Fin 4),
      su2Coord (A * (V * h)⁻¹ * B).1 i =
        su2Coord h.1 0 * su2Coord W₀.1 i +
          ∑ a : Fin 3, (2 * su2Coord h.1 a.succ) *
            su2Coord (A.1 * su2Gen a * (V⁻¹ * B).1) i := by
    intro h i
    have hmul_inv : (A * (V * h)⁻¹ * B).1 = A.1 * (h⁻¹).1 * (V⁻¹ * B).1 := by
      rw [_root_.mul_inv_rev]; simp [Matrix.mul_assoc]
    rw [hmul_inv, su2_inv_val_eq_coord h]
    rw [Matrix.mul_add, Matrix.add_mul, su2Coord_add]
    congr 1
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, su2Coord_real_smul]
      rfl
    · rw [Matrix.mul_sum, Matrix.sum_mul]
      have hsmul : (∑ x : Fin 3, A.1 * (((2 * su2Coord h.1 x.succ : ℝ) : ℂ) • su2Gen x) * (V⁻¹ * B).1) =
          ∑ x : Fin 3, ((2 * su2Coord h.1 x.succ : ℝ) : ℂ) • (A.1 * su2Gen x * (V⁻¹ * B).1) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsmul, su2Coord_finsetSum]
  have hμ_i_eq : ∀ i : Fin 4, μ_i i = R * su2Coord W₀.1 i := by
    intro i
    dsimp only [μ_i]
    rw [hZ_eq]
    have hl := integral_mul_left_eq_self (μ := sunHaar 2)
      (fun g : SUN 2 => su2Coord (A * g⁻¹ * B).1 i * Real.exp (t * su2HalfReTr (g * V⁻¹))) V
    simp_rw [su2HalfReTr_conj_cancel V, hcoord_rot _ i] at hl
    rw [← hl]
    have hi_q (j : Fin 4) : Integrable (fun h : SUN 2 =>
        su2Coord h.1 j * Real.exp (t * su2Coord h.1 0)) (sunHaar 2) :=
      ((continuous_su2Coord_sun j).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_su2Coord_sun 0)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : (fun h : SUN 2 =>
        (su2Coord h.1 0 * su2Coord W₀.1 i +
          ∑ a : Fin 3, (2 * su2Coord h.1 a.succ) *
            su2Coord (A.1 * su2Gen a * (V⁻¹ * B).1) i) *
          Real.exp (t * su2HalfReTr h)) =
        fun h => su2Coord W₀.1 i * (su2Coord h.1 0 * Real.exp (t * su2Coord h.1 0)) +
          ∑ a : Fin 3, (2 * su2Coord (A.1 * su2Gen a * (V⁻¹ * B).1) i) *
            (su2Coord h.1 a.succ * Real.exp (t * su2Coord h.1 0)) := by
      funext h
      rw [ ← su2Coord_sun_zero h]
      ring_nf
      rw [Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => by ring
    have hi_sum : Integrable (fun h : SUN 2 =>
        ∑ a : Fin 3, (2 * su2Coord (A.1 * su2Gen a * (V⁻¹ * B).1) i) *
          (su2Coord h.1 a.succ * Real.exp (t * su2Coord h.1 0))) (sunHaar 2) :=
      integrable_finsetSum Finset.univ fun a _ => (hi_q a.succ).const_mul _
    rw [hpt, integral_add ((hi_q 0).const_mul _) hi_sum,
      integral_finsetSum Finset.univ fun a _ => (hi_q a.succ).const_mul _,
      Fin.sum_univ_three]
    simp only [integral_const_mul,
      su2Axial_coord_mean_zero t 0, su2Axial_coord_mean_zero t 1, su2Axial_coord_mean_zero t 2,
      mul_zero, add_zero]
    dsimp only [R]
    change (su2Coord W₀.1 i * ∫ h : SUN 2, su2HalfReTr h * Real.exp (t * su2HalfReTr h) ∂sunHaar 2) /
        su2AxialZ t = _
    ring
  -- Compute `∑ i, Var(su2Coord (A * g⁻¹ * B).1 i) = 1 - ∑ i, (μ_i i)² = 1 - R²`!
  have hc_S (i : Fin 4) : Continuous (fun g : SUN 2 => su2Coord (A * g⁻¹ * B).1 i) :=
    (continuous_su2Coord_sun i).comp ((continuous_const.mul continuous_inv).mul continuous_const)
  have hw_c : Continuous (fun g : SUN 2 => Real.exp (t * su2HalfReTr (g * V⁻¹))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_su2HalfReTr.comp (continuous_mul_const V⁻¹)))
  have hvar_i (i : Fin 4) :
      (∫ g : SUN 2, (su2Coord (A * g⁻¹ * B).1 i - μ_i i) ^ 2 *
        Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) / Z =
      (∫ g : SUN 2, (su2Coord (A * g⁻¹ * B).1 i) ^ 2 *
        Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) / Z - (μ_i i) ^ 2 := by
    have hi2 : Integrable (fun g : SUN 2 => (su2Coord (A * g⁻¹ * B).1 i) ^ 2 *
        Real.exp (t * su2HalfReTr (g * V⁻¹))) (sunHaar 2) :=
      (((hc_S i).pow 2).mul hw_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable (fun g : SUN 2 => su2Coord (A * g⁻¹ * B).1 i *
        Real.exp (t * su2HalfReTr (g * V⁻¹))) (sunHaar 2) :=
      ((hc_S i).mul hw_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi0 : Integrable (fun g : SUN 2 => Real.exp (t * su2HalfReTr (g * V⁻¹))) (sunHaar 2) :=
      hw_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi21 : Integrable (fun g : SUN 2 =>
        (su2Coord (A * g⁻¹ * B).1 i) ^ 2 * Real.exp (t * su2HalfReTr (g * V⁻¹)) -
          (2 * μ_i i) * (su2Coord (A * g⁻¹ * B).1 i * Real.exp (t * su2HalfReTr (g * V⁻¹))))
        (sunHaar 2) := hi2.sub (hi1.const_mul (2 * μ_i i))
    have hpt : (fun g : SUN 2 => (su2Coord (A * g⁻¹ * B).1 i - μ_i i) ^ 2 *
        Real.exp (t * su2HalfReTr (g * V⁻¹))) =
        fun g => ((su2Coord (A * g⁻¹ * B).1 i) ^ 2 * Real.exp (t * su2HalfReTr (g * V⁻¹)) -
          (2 * μ_i i) * (su2Coord (A * g⁻¹ * B).1 i * Real.exp (t * su2HalfReTr (g * V⁻¹)))) +
          (μ_i i) ^ 2 * Real.exp (t * su2HalfReTr (g * V⁻¹)) := by funext g; ring
    rw [hpt, integral_add hi21 (hi0.const_mul ((μ_i i) ^ 2)),
      integral_sub hi2 (hi1.const_mul (2 * μ_i i)), integral_const_mul, integral_const_mul]
    have hmean : ∫ g : SUN 2, su2Coord (A * g⁻¹ * B).1 i *
        Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2) = μ_i i * Z :=
      (div_mul_cancel₀ _ hZ_pos.ne').symm
    have hZ_int : ∫ g : SUN 2, Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2) = Z := rfl
    rw [hmean, hZ_int]
    field_simp [hZ_pos.ne']
    ring
  have hsum_var : (∑ i : Fin 4,
      ((∫ g : SUN 2, (su2Coord (A * g⁻¹ * B).1 i - μ_i i) ^ 2 *
        Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) / Z)) = 1 - R ^ 2 := by
    simp_rw [hvar_i]
    have hi_sq_S (i : Fin 4) : Integrable (fun g : SUN 2 =>
        (su2Coord (A * g⁻¹ * B).1 i) ^ 2 * Real.exp (t * su2HalfReTr (g * V⁻¹))) (sunHaar 2) :=
      (((hc_S i).pow 2).mul hw_c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [Finset.sum_sub_distrib, ← Finset.sum_div,
      ← integral_finsetSum Finset.univ fun i _ => hi_sq_S i]
    have hunit : (fun g : SUN 2 => ∑ i : Fin 4,
        (su2Coord (A * g⁻¹ * B).1 i) ^ 2 * Real.exp (t * su2HalfReTr (g * V⁻¹))) =
        fun g => Real.exp (t * su2HalfReTr (g * V⁻¹)) := by
      funext g
      rw [← Finset.sum_mul, su2Coord_sun_sq_sum (A * g⁻¹ * B), one_mul]
    have hμ_sq : (∑ i : Fin 4, (μ_i i) ^ 2) = R ^ 2 := by
      simp_rw [hμ_i_eq]
      have hfac : (∑ i : Fin 4, (R * su2Coord W₀.1 i) ^ 2) =
          R ^ 2 * ∑ i : Fin 4, (su2Coord W₀.1 i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfac, su2Coord_sun_sq_sum W₀, mul_one]
    rw [hunit, show (∫ g : SUN 2, Real.exp (t * su2HalfReTr (g * V⁻¹)) ∂sunHaar 2) = Z from rfl,
      div_self hZ_pos.ne', hμ_sq]
  rw [hsum_var]
  -- Bound `1 - R² = E_t[1 - u²] + Var_t(u) ≥ (3 / (4 + t)) * (1 + 1 / (3 + 2 t))`:
  have h1_sub_R2 : 1 - R ^ 2 =
      (∫ h : SUN 2, (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) /
        su2AxialZ t +
      (∫ h : SUN 2, (su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) /
        su2AxialZ t := by
    have hi_z : Integrable (fun h : SUN 2 => Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_u : Integrable (fun h : SUN 2 =>
        su2HalfReTr h * Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
      (continuous_su2HalfReTr.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_m : Integrable (fun h : SUN 2 =>
        (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
      ((continuous_const.sub (continuous_su2HalfReTr.pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_v : Integrable (fun h : SUN 2 =>
        (su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h)) (sunHaar 2) :=
      (((continuous_su2HalfReTr.sub continuous_const).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su2HalfReTr))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← add_div, ← integral_add hi_m hi_v]
    have hpt : (fun h : SUN 2 =>
        (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h) +
          (su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h)) =
        fun h => (1 + R ^ 2) * Real.exp (t * su2HalfReTr h) -
          (2 * R) * (su2HalfReTr h * Real.exp (t * su2HalfReTr h)) := by funext h; ring
    rw [hpt, integral_sub (hi_z.const_mul _) (hi_u.const_mul _),
      integral_const_mul, integral_const_mul]
    have hRZ : ∫ h : SUN 2, su2HalfReTr h * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2) =
        R * su2AxialZ t := (div_mul_cancel₀ _ hZ.ne').symm
    have hZZ : ∫ h : SUN 2, Real.exp (t * su2HalfReTr h) ∂(sunHaar 2) = su2AxialZ t := rfl
    rw [hRZ, hZZ]
    field_simp [hZ.ne']
    ring
  rw [h1_sub_R2]
  have hm_ge : 3 / (4 + t) ≤
      (∫ h : SUN 2, (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) /
        su2AxialZ t := by
    rw [le_div_iff₀ hZ]
    exact su2Axial_one_sub_sq_ge ht
  have hv_ge := su2Axial_var_u_ge ht
  dsimp only at hv_ge
  have hpos3 : 0 < 3 + 2 * t := by linarith
  have hpos4 : 0 < 4 + t := by linarith
  rw [div_le_iff₀ (mul_pos hpos4 hpos3)]
  have hm_mul : 3 * (3 + 2 * t) ≤
      ((∫ h : SUN 2, (1 - (su2HalfReTr h) ^ 2) * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) /
        su2AxialZ t) * ((4 + t) * (3 + 2 * t)) := by
    have h1 := mul_le_mul_of_nonneg_right hm_ge (mul_pos hpos4 hpos3).le
    have h2 : (3 / (4 + t)) * ((4 + t) * (3 + 2 * t)) = 3 * (3 + 2 * t) := by
      field_simp [hpos4.ne']
    linarith
  have hv_mul : 3 ≤
      ((∫ h : SUN 2, (su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) /
        su2AxialZ t) * ((4 + t) * (3 + 2 * t)) := by
    have h1 : 3 / (4 + t) ≤ (3 + 2 * t) *
        ((∫ h : SUN 2, (su2HalfReTr h - R) ^ 2 * Real.exp (t * su2HalfReTr h) ∂(sunHaar 2)) /
          su2AxialZ t) := le_trans hm_ge hv_ge
    have h2 := mul_le_mul_of_nonneg_right h1 hpos4.le
    have h3 : (3 / (4 + t)) * (4 + t) = 3 := div_mul_cancel₀ 3 hpos4.ne'
    linarith
  nlinarith

end SU2QuaternionVarianceFloor

/-! ## Section 2: Multi-Block Conditional Variance Additivity & Rao–Blackwell Covariance Preservation -/

section RaoBlackwellAndMultiBlockVariance

theorem blockHeatBath_congr (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F₁ F₂ : GaugeConfig N L → ℝ} (U : GaugeConfig N L)
    (h : ∀ W : GaugeConfig N L, F₁ (spliceConfig B W U) = F₂ (spliceConfig B W U)) :
    blockHeatBath N β B F₁ U = blockHeatBath N β B F₂ U := by
  unfold blockHeatBath
  refine congrArg (· / blockPartition N β B U)
    (integral_congr_ae (Eventually.of_forall fun W => ?_))
  exact congrArg (boltzmannWeight β (spliceConfig B W U) * ·) (h W)

/-- Pointwise conditional variance identity for `blockHeatBath`:
`Π_B((F - Π_B F)²) U = Π_B(F²) U - (Π_B F U)²`. -/
theorem blockHeatBath_condVar_eq (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F : GaugeConfig N L → ℝ} (hF : Continuous F)
    (U : GaugeConfig N L) :
    blockHeatBath N β B (fun X => (F X - blockHeatBath N β B F X) ^ 2) U =
      blockHeatBath N β B (fun X => (F X) ^ 2) U - (blockHeatBath N β B F U) ^ 2 := by
  let m : ℝ := blockHeatBath N β B F U
  have hconst_m : blockHeatBath N β B (fun X => (F X - blockHeatBath N β B F X) ^ 2) U =
      blockHeatBath N β B (fun X => (F X - m) ^ 2) U :=
    blockHeatBath_congr N β B U fun W => by
      dsimp only [m]
      rw [blockHeatBath_spliceConfig_right N β B F W U]
  rw [hconst_m]
  have hf2 : Continuous (fun X : GaugeConfig N L => (F X) ^ 2) := hF.pow 2
  have h2mF : Continuous (fun X : GaugeConfig N L => (2 * m) * F X) := continuous_const.mul hF
  have hsub : Continuous (fun X : GaugeConfig N L => (F X) ^ 2 - (2 * m) * F X) := hf2.sub h2mF
  have hexp : (fun X : GaugeConfig N L => (F X - m) ^ 2) =
      fun X => ((F X) ^ 2 - (2 * m) * F X) + m ^ 2 := by
    funext X; ring
  have hstep1 := blockHeatBath_add N β B
    (F := fun X => (F X) ^ 2 - (2 * m) * F X) (G := fun _ => m ^ 2) hsub continuous_const U
  have hstep2 := blockHeatBath_sub N β B
    (F := fun X => (F X) ^ 2) (G := fun X => (2 * m) * F X) hf2 h2mF U
  have hstep3 := blockHeatBath_const_mul N β B (2 * m) F U
  have hstep4 := blockHeatBath_const N β B (m ^ 2) U
  rw [hexp, hstep1, hstep2, hstep3, hstep4]
  change blockHeatBath N β B (fun X => (F X) ^ 2) U - 2 * m * m + m ^ 2 =
    blockHeatBath N β B (fun X => (F X) ^ 2) U - m ^ 2
  ring

/-- **Exact Law of Total Variance on `wilsonMeasure N L β`**:
For every link block `B` and continuous observable `F`,
`Var_μ(F) = ∫ Π_B((F - Π_B F)²) ∂μ + Var_μ(Π_B F)`. -/
theorem wilsonMeasure_var_decomp_blockHeatBath (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    let μ := wilsonMeasure N L β
    let mF := ∫ V, F V ∂μ
    let mPF := ∫ V, blockHeatBath N β B F V ∂μ
    (∫ U, (F U - mF) ^ 2 ∂μ) =
      (∫ U, blockHeatBath N β B (fun X => (F X - blockHeatBath N β B F X) ^ 2) U ∂μ) +
        (∫ U, (blockHeatBath N β B F U - mPF) ^ 2 ∂μ) := by
  intro μ mF mPF
  have hm_eq : mPF = mF := integral_wilsonMeasure_blockHeatBath N β B hF
  have hPF_c : Continuous (blockHeatBath N β B F) := continuous_blockHeatBath N β B hF
  have hF2_eq : (∫ U, blockHeatBath N β B (fun X => (F X) ^ 2) U ∂μ) =
      ∫ U, (F U) ^ 2 ∂μ :=
    integral_wilsonMeasure_blockHeatBath N β B (hF.pow 2)
  have hi_BF2 : Integrable (blockHeatBath N β B (fun X => (F X) ^ 2)) μ :=
    (continuous_blockHeatBath N β B (hF.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_PF2 : Integrable (fun U => (blockHeatBath N β B F U) ^ 2) μ :=
    (hPF_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcond_int : (∫ U, blockHeatBath N β B
        (fun X => (F X - blockHeatBath N β B F X) ^ 2) U ∂μ) =
      (∫ U, (F U) ^ 2 ∂μ) - ∫ U, (blockHeatBath N β B F U) ^ 2 ∂μ := by
    simp_rw [blockHeatBath_condVar_eq N β B hF]
    rw [integral_sub hi_BF2 hi_PF2, hF2_eq]
  have hvar_exp (G : GaugeConfig N L → ℝ) (hG : Continuous G) (c : ℝ)
      (hc : c = ∫ V, G V ∂μ) :
      (∫ U, (G U - c) ^ 2 ∂μ) = (∫ U, (G U) ^ 2 ∂μ) - c ^ 2 := by
    have hi2 : Integrable (fun U => (G U) ^ 2) μ :=
      (hG.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable G μ :=
      hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi21 : Integrable (fun U => (G U) ^ 2 - (2 * c) * G U) μ :=
      hi2.sub (hi1.const_mul (2 * c))
    have hpt : (fun U => (G U - c) ^ 2) =
        fun U => ((G U) ^ 2 - (2 * c) * G U) + c ^ 2 := by funext U; ring
    rw [hpt, integral_add hi21 (integrable_const (c ^ 2)),
      integral_sub hi2 (hi1.const_mul (2 * c)), integral_const_mul, ← hc]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul]
    ring
  rw [hcond_int, hvar_exp F hF mF rfl, hvar_exp (blockHeatBath N β B F) hPF_c mPF rfl, hm_eq]
  ring

private theorem plaquetteSeparated_subsets_of_pairwise {L : Fin 4 → ℕ}
    {B B₁ B₂ : Finset (Link4D L)}
    (hB : ∀ e₁ ∈ B, ∀ e₂ ∈ B, e₁ ≠ e₂ → PlaquetteSeparated {e₁} {e₂})
    (h1 : B₁ ⊆ B) (h2 : B₂ ⊆ B) (hd : Disjoint B₁ B₂) :
    PlaquetteSeparated B₁ B₂ := by
  refine ⟨hd, fun p => ?_⟩
  by_cases hA : Disjoint (plaquetteEdgeSet p) B₁
  · exact Or.inl hA
  · right
    rw [Finset.not_disjoint_iff] at hA
    obtain ⟨e₁, hp1, he1⟩ := hA
    rw [Finset.disjoint_left]
    intro e₂ hp2 he2
    have hne : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hd he1 (h ▸ he2)
    have hsep := hB e₁ (h1 he1) e₂ (h2 he2) hne
    rcases hsep.2 p with hdis1 | hdis2
    · exact Finset.disjoint_left.mp hdis1 hp1 (Finset.mem_singleton_self e₁)
    · exact Finset.disjoint_left.mp hdis2 hp2 (Finset.mem_singleton_self e₂)

/-- **Rao–Blackwell Conditional Factorization & Antipodal Covariance Preservation**:
Let `B` be any set of pairwise `PlaquetteSeparated` links (such as `parityStarLinks L`). Whenever two
continuous observables `Φ, Ψ` depend on link sets `E_Φ, E_Ψ` sharing no link in `B`
(`Disjoint (B ∩ E_Φ) (B ∩ E_Ψ)`),
1. `Π_B(Φ * Ψ) = (Π_B Φ) * (Π_B Ψ)` pointwise everywhere;
2. `Cov_μ(Φ, Ψ) = Cov_μ(Π_B Φ, Π_B Ψ)` under `wilsonMeasure N L β`. -/
theorem wilsonMeasure_cov_eq_blockHeatBath_of_disjoint (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {B E_Φ E_Ψ : Finset (Link4D L)}
    (hB : ∀ e₁ ∈ B, ∀ e₂ ∈ B, e₁ ≠ e₂ → PlaquetteSeparated {e₁} {e₂})
    (hdisj : Disjoint (B ∩ E_Φ) (B ∩ E_Ψ))
    {Φ Ψ : GaugeConfig N L → ℝ} (hΦ_cont : Continuous Φ) (hΨ_cont : Continuous Ψ)
    (hΦ_dep : DependsOn Φ E_Φ) (hΨ_dep : DependsOn Ψ E_Ψ) :
    (∀ U : GaugeConfig N L,
      blockHeatBath N β B (fun X => Φ X * Ψ X) U =
        blockHeatBath N β B Φ U * blockHeatBath N β B Ψ U) ∧
    (let μ := wilsonMeasure N L β
     (∫ U, (Φ U - ∫ V, Φ V ∂μ) * (Ψ U - ∫ V, Ψ V ∂μ) ∂μ) =
       ∫ U, (blockHeatBath N β B Φ U - ∫ V, blockHeatBath N β B Φ V ∂μ) *
         (blockHeatBath N β B Ψ U - ∫ V, blockHeatBath N β B Ψ V ∂μ) ∂μ) := by
  let B₁ := B ∩ E_Φ
  let B₂ := B \ B₁
  have hB_union : B₁ ∪ B₂ = B := Finset.union_sdiff_of_subset Finset.inter_subset_left
  have hB12_disj : Disjoint B₁ B₂ := Finset.disjoint_sdiff
  have hsep : PlaquetteSeparated B₁ B₂ :=
    plaquetteSeparated_subsets_of_pairwise hB Finset.inter_subset_left Finset.sdiff_subset hB12_disj
  have hΦ_B2 : ∀ W X : GaugeConfig N L, Φ (spliceConfig B₂ W X) = Φ X := by
    intro W X
    apply hΦ_dep
    intro e he
    have hnot : e ∉ B₂ := by
      intro hb2
      rw [Finset.mem_sdiff] at hb2
      exact hb2.2 (Finset.mem_inter.mpr ⟨hb2.1, he⟩)
    simp [spliceConfig, hnot]
  have hΨ_B1 : ∀ W X : GaugeConfig N L, Ψ (spliceConfig B₁ W X) = Ψ X := by
    intro W X
    apply hΨ_dep
    intro e he
    have hnot : e ∉ B₁ := by
      intro hb1
      exact Finset.disjoint_left.mp hdisj hb1 (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hb1).1, he⟩)
    simp [spliceConfig, hnot]
  have hpt : ∀ U : GaugeConfig N L,
      blockHeatBath N β B (fun X => Φ X * Ψ X) U =
        blockHeatBath N β B Φ U * blockHeatBath N β B Ψ U := by
    intro U
    rw [← hB_union]
    exact blockHeatBath_union_mul_of_plaquetteSeparated N β hsep hΦ_cont hΨ_cont hΦ_B2 hΨ_B1 U
  refine ⟨hpt, ?_⟩
  intro μ
  set mΦ := ∫ V, Φ V ∂μ
  set mΨ := ∫ V, Ψ V ∂μ
  have hmΦ : (∫ V, blockHeatBath N β B Φ V ∂μ) = mΦ :=
    integral_wilsonMeasure_blockHeatBath N β B hΦ_cont
  have hmΨ : (∫ V, blockHeatBath N β B Ψ V ∂μ) = mΨ :=
    integral_wilsonMeasure_blockHeatBath N β B hΨ_cont
  rw [hmΦ, hmΨ]
  let Φc : GaugeConfig N L → ℝ := fun X => Φ X - mΦ
  let Ψc : GaugeConfig N L → ℝ := fun X => Ψ X - mΨ
  have hΦc_cont : Continuous Φc := hΦ_cont.sub continuous_const
  have hΨc_cont : Continuous Ψc := hΨ_cont.sub continuous_const
  have hΦc_B2 : ∀ W X : GaugeConfig N L, Φc (spliceConfig B₂ W X) = Φc X :=
    fun W X => by dsimp only [Φc]; rw [hΦ_B2]
  have hΨc_B1 : ∀ W X : GaugeConfig N L, Ψc (spliceConfig B₁ W X) = Ψc X :=
    fun W X => by dsimp only [Ψc]; rw [hΨ_B1]
  have hPΦc : ∀ U : GaugeConfig N L, blockHeatBath N β B Φc U = blockHeatBath N β B Φ U - mΦ := by
    intro U
    dsimp only [Φc]
    rw [blockHeatBath_sub N β B hΦ_cont continuous_const U, blockHeatBath_const N β B mΦ U]
  have hPΨc : ∀ U : GaugeConfig N L, blockHeatBath N β B Ψc U = blockHeatBath N β B Ψ U - mΨ := by
    intro U
    dsimp only [Ψc]
    rw [blockHeatBath_sub N β B hΨ_cont continuous_const U, blockHeatBath_const N β B mΨ U]
  have hpt_c : (fun U => blockHeatBath N β B (fun X => Φc X * Ψc X) U) =
      fun U => (blockHeatBath N β B Φ U - mΦ) * (blockHeatBath N β B Ψ U - mΨ) := by
    funext U
    rw [← hPΦc U, ← hPΨc U, ← hB_union]
    exact blockHeatBath_union_mul_of_plaquetteSeparated N β hsep hΦc_cont hΨc_cont hΦc_B2 hΨc_B1 U
  calc
    (∫ U, (Φ U - mΦ) * (Ψ U - mΨ) ∂μ)
        = ∫ U, blockHeatBath N β B (fun X => Φc X * Ψc X) U ∂μ :=
          (integral_wilsonMeasure_blockHeatBath N β B (hΦc_cont.mul hΨc_cont)).symm
    _ = ∫ U, (blockHeatBath N β B Φ U - mΦ) * (blockHeatBath N β B Ψ U - mΨ) ∂μ := by
          rw [hpt_c]

private theorem plaquetteSeparated_biUnion_left {ι : Type*} [DecidableEq ι]
    {L : Fin 4 → ℕ} {s : Finset ι} {B : ι → Finset (Link4D L)} {C : Finset (Link4D L)}
    (h : ∀ i ∈ s, PlaquetteSeparated (B i) C) :
    PlaquetteSeparated (s.biUnion B) C := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun _ => Or.inl (by simp)⟩
  | @insert a s ha ih =>
    have h1 : PlaquetteSeparated (B a) C := h a (Finset.mem_insert_self a s)
    have h2 : PlaquetteSeparated (s.biUnion B) C :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.biUnion_insert]
    refine ⟨Finset.disjoint_union_left.mpr ⟨h1.1, h2.1⟩, fun p => ?_⟩
    rcases h1.2 p with hd1 | hdC
    · rcases h2.2 p with hd2 | hdC'
      · exact Or.inl (Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩)
      · exact Or.inr hdC'
    · exact Or.inr hdC

/-- **Multi-Block Conditional Variance Additivity for Pairwise `PlaquetteSeparated` Blocks**:
If `{B_i}_{i ∈ s}` are pairwise `PlaquetteSeparated` and each continuous `g i` is invariant under
`spliceConfig (B j)` for all `j ∈ s` with `j ≠ i`, then
`Π_{⋃_{i ∈ s} B_i}((∑_{i ∈ s} g_i - Π_{⋃ B_i}(∑ g_i))²) U = ∑_{i ∈ s} Π_{B_i}((g_i - Π_{B_i} g_i)²) U`. -/
theorem blockHeatBath_biUnion_condVar_sum {ι : Type*} [DecidableEq ι]
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (s : Finset ι) (B : ι → Finset (Link4D L))
    (g : ι → GaugeConfig N L → ℝ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → PlaquetteSeparated (B i) (B j))
    (hcont : ∀ i ∈ s, Continuous (g i))
    (hindep : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ∀ W X : GaugeConfig N L,
      g i (spliceConfig (B j) W X) = g i X)
    (U : GaugeConfig N L) :
    blockHeatBath N β (s.biUnion B)
      (fun X => ((∑ i ∈ s, g i X) -
        blockHeatBath N β (s.biUnion B) (fun Y => ∑ i ∈ s, g i Y) X) ^ 2) U =
      ∑ i ∈ s, blockHeatBath N β (B i)
        (fun X => (g i X - blockHeatBath N β (B i) (g i) X) ^ 2) U := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    simp [blockHeatBath_const]
  | @insert a s ha ih =>
    have hsep_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → PlaquetteSeparated (B i) (B j) :=
      fun i hi j hj hij => hsep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hcont_s : ∀ i ∈ s, Continuous (g i) :=
      fun i hi => hcont i (Finset.mem_insert_of_mem hi)
    have hindep_s : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ∀ W X : GaugeConfig N L,
        g i (spliceConfig (B j) W X) = g i X :=
      fun i hi j hj hij => hindep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hsep_a : PlaquetteSeparated (B a) (s.biUnion B) :=
      (plaquetteSeparated_biUnion_left fun i hi =>
        hsep i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s)
          (fun hia => ha (hia ▸ hi))).symm
    have hga_s : ∀ W X : GaugeConfig N L, g a (spliceConfig (s.biUnion B) W X) = g a X := by
      -- Prove by sub-induction over any subset `t ⊆ s`!
      have hsub : ∀ t : Finset ι, t ⊆ s → ∀ W X : GaugeConfig N L,
          g a (spliceConfig (t.biUnion B) W X) = g a X := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro _ W X
          have h0 : spliceConfig (∅ : Finset (Link4D L)) W X = X := by
            funext e; simp [spliceConfig]
          simp [h0]
        | @insert b t hb iht =>
          intro hts W X
          have hbs : b ∈ s := hts (Finset.mem_insert_self b t)
          have hne : a ≠ b := fun hab => ha (hab ▸ hbs)
          have hsplit : spliceConfig (B b ∪ t.biUnion B) W X =
              spliceConfig (B b) W (spliceConfig (t.biUnion B) W X) := by
            funext e
            by_cases heb : e ∈ B b
            · simp [spliceConfig, heb]
            · simp [spliceConfig, heb]
          rw [Finset.biUnion_insert, hsplit,
            hindep a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hbs) hne.symm,
            iht (Finset.Subset.trans (Finset.subset_insert b t) hts)]
      exact hsub s Finset.Subset.rfl
    let Gs : GaugeConfig N L → ℝ := fun X => ∑ i ∈ s, g i X
    have hGs_cont : Continuous Gs := continuous_finsetSum s fun i hi => hcont_s i hi
    have hga_cont : Continuous (g a) := hcont a (Finset.mem_insert_self a s)
    have hGs_Ba : ∀ W X : GaugeConfig N L, Gs (spliceConfig (B a) W X) = Gs X := by
      intro W X
      dsimp only [Gs]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact hindep i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s)
        (fun hia => ha (hia ▸ hi)) W X
    -- `Π_{B a ∪ Bs} (g a + Gs) = Π_{B a} (g a) + Π_{Bs} Gs`:
    have hmean_sum : ∀ X : GaugeConfig N L,
        blockHeatBath N β ((insert a s).biUnion B)
          (fun Y => ∑ i ∈ insert a s, g i Y) X =
        blockHeatBath N β (B a) (g a) X + blockHeatBath N β (s.biUnion B) Gs X := by
      intro X
      rw [Finset.biUnion_insert]
      have hfn : (fun Y : GaugeConfig N L => ∑ i ∈ insert a s, g i Y) =
          fun Y => g a Y + Gs Y := by
        funext Y; exact Finset.sum_insert ha
      rw [hfn, blockHeatBath_add N β (B a ∪ s.biUnion B) hga_cont hGs_cont X,
        blockHeatBath_union_of_indep_right N β hsep_a hga_cont hga_s X,
        blockHeatBath_union_of_indep_left N β hsep_a hGs_cont hGs_Ba X]
    let da : GaugeConfig N L → ℝ := fun X => g a X - blockHeatBath N β (B a) (g a) X
    let ds : GaugeConfig N L → ℝ := fun X => Gs X - blockHeatBath N β (s.biUnion B) Gs X
    have hda_cont : Continuous da := hga_cont.sub (continuous_blockHeatBath N β (B a) hga_cont)
    have hds_cont : Continuous ds := hGs_cont.sub (continuous_blockHeatBath N β (s.biUnion B) hGs_cont)
    have hda_s : ∀ W X : GaugeConfig N L, da (spliceConfig (s.biUnion B) W X) = da X := by
      intro W X
      dsimp only [da]
      rw [hga_s W X, blockHeatBath_comp_spliceConfig_of_plaquetteSeparated N β hsep_a.symm (g a) W X]
      congr 1
      exact blockHeatBath_congr N β (B a)
        (F₁ := fun Y => g a (spliceConfig (s.biUnion B) W Y)) (F₂ := g a)
        X fun W₁ => hga_s W (spliceConfig (B a) W₁ X)
    have hds_Ba : ∀ W X : GaugeConfig N L, ds (spliceConfig (B a) W X) = ds X := by
      intro W X
      dsimp only [ds]
      rw [hGs_Ba W X, blockHeatBath_comp_spliceConfig_of_plaquetteSeparated N β hsep_a Gs W X]
      congr 1
      exact blockHeatBath_congr N β (s.biUnion B)
        (F₁ := fun Y => Gs (spliceConfig (B a) W Y)) (F₂ := Gs)
        X fun W₂ => hGs_Ba W (spliceConfig (s.biUnion B) W₂ X)
    have hsq_pt : (fun X : GaugeConfig N L =>
        ((∑ i ∈ insert a s, g i X) -
          blockHeatBath N β ((insert a s).biUnion B) (fun Y => ∑ i ∈ insert a s, g i Y) X) ^ 2) =
        fun X => (da X ^ 2 + ds X ^ 2) + 2 * (da X * ds X) := by
      funext X
      rw [Finset.sum_insert ha, hmean_sum X]
      dsimp only [da, ds, Gs]
      ring
    have hadd1 := blockHeatBath_add N β (B a ∪ s.biUnion B)
      (F := fun X => da X ^ 2 + ds X ^ 2) (G := fun X => 2 * (da X * ds X))
      ((hda_cont.pow 2).add (hds_cont.pow 2)) (continuous_const.mul (hda_cont.mul hds_cont)) U
    have hadd2 := blockHeatBath_add N β (B a ∪ s.biUnion B)
      (F := fun X => da X ^ 2) (G := fun X => ds X ^ 2) (hda_cont.pow 2) (hds_cont.pow 2) U
    have hcmul := blockHeatBath_const_mul N β (B a ∪ s.biUnion B) 2 (fun X => da X * ds X) U
    have humul := blockHeatBath_union_mul_of_plaquetteSeparated N β hsep_a
      hda_cont hds_cont hda_s hds_Ba U
    have hind_a2 := blockHeatBath_union_of_indep_right N β hsep_a
      (Φ := fun X => da X ^ 2) (hda_cont.pow 2) (fun W X => congrArg (· ^ 2) (hda_s W X)) U
    have hind_s2 := blockHeatBath_union_of_indep_left N β hsep_a
      (Ψ := fun X => ds X ^ 2) (hds_cont.pow 2) (fun W X => congrArg (· ^ 2) (hds_Ba W X)) U
    have hind_a1 := blockHeatBath_union_of_indep_right N β hsep_a hda_cont hda_s U
    rw [hsq_pt, Finset.biUnion_insert, Finset.sum_insert ha,
      hadd1, hadd2, hcmul, humul, hind_a2, hind_s2, hind_a1]
    have hda_mean_zero : blockHeatBath N β (B a) da U = 0 := by
      dsimp only [da]
      rw [blockHeatBath_sub N β (B a) hga_cont (continuous_blockHeatBath N β (B a) hga_cont) U,
        blockHeatBath_idem N β (B a) (g a) U, sub_self]
    rw [hda_mean_zero, zero_mul, mul_zero, add_zero, ih hsep_s hcont_s hindep_s U]

/-- Conditional second moment of a sum over pairwise `PlaquetteSeparated` blocks dominates the sum
of individual conditional variances. -/
theorem blockHeatBath_biUnion_sq_sum_ge_condVar {ι : Type*} [DecidableEq ι]
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (s : Finset ι) (B : ι → Finset (Link4D L))
    (g : ι → GaugeConfig N L → ℝ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → PlaquetteSeparated (B i) (B j))
    (hcont : ∀ i ∈ s, Continuous (g i))
    (hindep : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ∀ W X : GaugeConfig N L,
      g i (spliceConfig (B j) W X) = g i X)
    (U : GaugeConfig N L) :
    (∑ i ∈ s, blockHeatBath N β (B i)
        (fun X => (g i X - blockHeatBath N β (B i) (g i) X) ^ 2) U) ≤
      blockHeatBath N β (s.biUnion B) (fun X => (∑ i ∈ s, g i X) ^ 2) U := by
  have hsum_c : Continuous (fun X : GaugeConfig N L => ∑ i ∈ s, g i X) :=
    continuous_finsetSum s fun i hi => hcont i hi
  rw [← blockHeatBath_biUnion_condVar_sum N β s B g hsep hcont hindep U,
    blockHeatBath_condVar_eq N β (s.biUnion B) hsum_c U]
  linarith [sq_nonneg (blockHeatBath N β (s.biUnion B) (fun X => ∑ i ∈ s, g i X) U)]

end RaoBlackwellAndMultiBlockVariance

/-! ## Section 3: 16-Vertex Parity Star Cover & Unconditional Polynomial All-Mode Plaquette Covariance Floor -/

section ParityStarCoverAndAllModeFloor

/-- Exact 16-vertex parity star direction table `[0,0,2,3,3,1,2,1,1,2,1,3,3,2,0,0]` on `(ℤ/2ℤ)⁴`. -/
def parityStarTable : Fin 16 → Fin 4 :=
  ![0, 0, 2, 3, 3, 1, 2, 1, 1, 2, 1, 3, 3, 2, 0, 0]

/-- Binary index `v₀ + 2 v₁ + 4 v₂ + 8 v₃ ∈ Fin 16` of a 4D parity vector `v : Fin 4 → ZMod 2`. -/
def parityIdx (v : Fin 4 → ZMod 2) : Fin 16 :=
  ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val, by
    have h0 := ZMod.val_lt (v 0)
    have h1 := ZMod.val_lt (v 1)
    have h2 := ZMod.val_lt (v 2)
    have h3 := ZMod.val_lt (v 3)
    omega⟩

private theorem parityStarTable_exact_cover :
    ∀ (v : Fin 4 → ZMod 2) (α γ : Fin 4), α < γ →
      (if α = parityStarTable (parityIdx v) then (1 : ℕ) else 0) +
      (if γ = parityStarTable (parityIdx (Function.update v α (v α + 1))) then 1 else 0) +
      (if α = parityStarTable (parityIdx (Function.update v γ (v γ + 1))) then 1 else 0) +
      (if γ = parityStarTable (parityIdx v) then 1 else 0) = 1 := by
  decide

/-- Coordinate-wise parity vector `(x μ mod 2)_{μ ∈ Fin 4}` of a 4D site `x : Site4D L`. -/
def siteParity {L : Fin 4 → ℕ} (x : Site4D L) : Fin 4 → ZMod 2 :=
  fun μ => ((x μ).val : ZMod 2)

theorem siteParity_shiftSite {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hEven : ∀ μ, Even (L μ)) (x : Site4D L) (α : Fin 4) :
    siteParity (shiftSite x α) = Function.update (siteParity x) α (siteParity x α + 1) := by
  funext μ
  by_cases h : μ = α
  · subst h
    simp only [siteParity, shiftSite, Function.update_self]
    have hcast : (x μ + 1 : ZMod (L μ)) = (((x μ).val + 1 : ℕ) : ZMod (L μ)) := by simp
    rw [hcast, ZMod.val_natCast]
    obtain ⟨k, hk⟩ := hEven μ
    have hdvd : 2 ∣ L μ := ⟨k, by omega⟩
    have hmod : (((x μ).val + 1) % L μ : ZMod 2) = (((x μ).val + 1 : ℕ) : ZMod 2) := by
      apply ZMod.val_injective
      simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd]
    rw [hmod, Nat.cast_add, Nat.cast_one]
  · simp [siteParity, shiftSite, h]

/-- Outgoing link direction selected at site `x : Site4D L` by the 16-vertex parity star cover. -/
def parityStarDir {L : Fin 4 → ℕ} (x : Site4D L) : Fin 4 :=
  parityStarTable (parityIdx (siteParity x))

/-- The `|Λ|` selected links `{(x, parityStarDir x) | x ∈ Site4D L}` of the 16-vertex parity star cover. -/
def parityStarLinks (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Finset (Link4D L) :=
  Finset.univ.image (fun x : Site4D L => (x, parityStarDir x))

theorem mem_parityStarLinks_iff {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {e : Link4D L} :
    e ∈ parityStarLinks L ↔ e.2 = parityStarDir e.1 := by
  unfold parityStarLinks
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx⟩; rw [← hx]
  · intro h; exact ⟨e.1, Prod.ext rfl h.symm⟩

theorem card_parityStarLinks_eq (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    (parityStarLinks L).card = Fintype.card (Site4D L) := by
  unfold parityStarLinks
  rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Finset.card_univ]

/-- **Exact Single-Link Plaquette Cover Property**:
On every even 4D periodic torus (`∀ μ, Even (L μ)` and `∀ μ, 2 ≤ L μ`), every elementary 4D plaquette
contains **uniquely one** link of `parityStarLinks L`. -/
theorem card_plaquetteEdgeSet_inter_parityStarLinks_eq_one {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hEven : ∀ μ, Even (L μ)) (hge2 : ∀ μ, 2 ≤ L μ) (p : Plaquette4D L) :
    (plaquetteEdgeSet p ∩ parityStarLinks L).card = 1 := by
  rcases p with ⟨⟨z, α, γ⟩, hlt⟩
  have hαγ : α ≠ γ := ne_of_lt hlt
  have hsh_α : shiftSite z α ≠ z := fun h => by
    have h1 := congrFun h α
    simp only [shiftSite, Function.update_self] at h1
    have h0 : (1 : ZMod (L α)) = 0 := by linear_combination h1
    have hv := congrArg ZMod.val h0
    have hlt1 : 1 < L α := lt_of_lt_of_le (by decide : 1 < 2) (hge2 α)
    rw [ZMod.val_one'' (ne_of_gt hlt1), ZMod.val_zero] at hv
    omega
  have hsh_γ : shiftSite z γ ≠ z := fun h => by
    have h1 := congrFun h γ
    simp only [shiftSite, Function.update_self] at h1
    have h0 : (1 : ZMod (L γ)) = 0 := by linear_combination h1
    have hv := congrArg ZMod.val h0
    have hlt1 : 1 < L γ := lt_of_lt_of_le (by decide : 1 < 2) (hge2 γ)
    rw [ZMod.val_one'' (ne_of_gt hlt1), ZMod.val_zero] at hv
    omega
  have h12 : ((z, α) : Link4D L) ≠ (shiftSite z α, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h13 : ((z, α) : Link4D L) ≠ (shiftSite z γ, α) := fun h => hsh_γ (Prod.mk.inj h).1.symm
  have h14 : ((z, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h23 : ((shiftSite z α, γ) : Link4D L) ≠ (shiftSite z γ, α) :=
    fun h => hαγ.symm (Prod.mk.inj h).2
  have h24 : ((shiftSite z α, γ) : Link4D L) ≠ (z, γ) := fun h => hsh_α (Prod.mk.inj h).1
  have h34 : ((shiftSite z γ, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have hfeq : plaquetteEdgeSet ⟨(z, α, γ), hlt⟩ ∩ parityStarLinks L =
      (plaquetteEdgeSet ⟨(z, α, γ), hlt⟩).filter (fun e => e ∈ parityStarLinks L) := by
    ext e; simp
  rw [hfeq, Finset.card_filter]
  unfold plaquetteEdgeSet
  dsimp only
  have nm1 : ((z, α) : Link4D L) ∉
      ({(shiftSite z α, γ), (shiftSite z γ, α), (z, γ)} : Finset (Link4D L)) := by
    simp [h12, h13, h14]
  have nm2 : ((shiftSite z α, γ) : Link4D L) ∉
      ({(shiftSite z γ, α), (z, γ)} : Finset (Link4D L)) := by
    simp [h23, h24]
  have nm3 : ((shiftSite z γ, α) : Link4D L) ∉ ({(z, γ)} : Finset (Link4D L)) := by
    simp [h34]
  rw [Finset.sum_insert nm1, Finset.sum_insert nm2, Finset.sum_insert nm3, Finset.sum_singleton]
  simp only [mem_parityStarLinks_iff, parityStarDir, siteParity_shiftSite hEven]
  have hcov := parityStarTable_exact_cover (siteParity z) α γ hlt
  omega

/-- Distinct links in `parityStarLinks L` are automatically `PlaquetteSeparated`. -/
theorem plaquetteSeparated_singleton_of_mem_parityStarLinks {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hEven : ∀ μ, Even (L μ)) (hge2 : ∀ μ, 2 ≤ L μ)
    {e₁ e₂ : Link4D L} (he₁ : e₁ ∈ parityStarLinks L) (he₂ : e₂ ∈ parityStarLinks L)
    (hne : e₁ ≠ e₂) :
    PlaquetteSeparated {e₁} {e₂} := by
  refine ⟨Finset.disjoint_singleton.mpr hne, fun p => ?_⟩
  by_cases h1 : e₁ ∈ plaquetteEdgeSet p
  · right
    rw [Finset.disjoint_singleton_right]
    intro h2
    have hsub : ({e₁, e₂} : Finset (Link4D L)) ⊆ plaquetteEdgeSet p ∩ parityStarLinks L := by
      intro e he
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1, he₁⟩
      · exact Finset.mem_inter.mpr ⟨h2, he₂⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne, card_plaquetteEdgeSet_inter_parityStarLinks_eq_one hEven hge2 p] at hle
    omega
  · exact Or.inl (Finset.disjoint_singleton_right.mpr h1)

/-- Partition of any sum over `Plaquette4D L` into incident-plaquette sums over `parityStarLinks L`. -/
theorem sum_plaquettes_eq_sum_parityStarLinks {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hEven : ∀ μ, Even (L μ)) (hge2 : ∀ μ, 2 ≤ L μ) (w : Plaquette4D L → ℝ) :
    (∑ p : Plaquette4D L, w p) =
      ∑ e ∈ parityStarLinks L, ∑ p ∈ incidentPlaquettes e, w p := by
  have hrew : ∀ e ∈ parityStarLinks L,
      (∑ p ∈ incidentPlaquettes e, w p) =
        ∑ p : Plaquette4D L, if e ∈ plaquetteEdgeSet p then w p else 0 := by
    intro e _
    unfold incidentPlaquettes
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter]
  have hfeq : (parityStarLinks L).filter (fun e => e ∈ plaquetteEdgeSet p) =
      plaquetteEdgeSet p ∩ parityStarLinks L := by
    ext e; simp [and_comm]
  rw [hfeq, Finset.sum_const, card_plaquetteEdgeSet_inter_parityStarLinks_eq_one hEven hge2 p,
    one_smul]

theorem card_plaquette4D_eq_six_mul_site4D (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (Plaquette4D L) = 6 * Fintype.card (Site4D L) := by
  let e : Plaquette4D L ≃ Site4D L × { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun p => by rcases p with ⟨⟨_, _, _⟩, _⟩; rfl
      right_inv := fun q => by rcases q with ⟨_, ⟨⟨_, _⟩, _⟩⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]
  have h6 : Fintype.card { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } = 6 := by decide
  rw [h6, mul_comm]

/-- Single-link `blockHeatBath 2 β {e}` representation on `sunHaar 2` as an `SU(2)` von Mises–Fisher
expectation with concentration `0 ≤ κ ≤ 6`. -/
theorem su2_singleton_blockHeatBath_eq_vmf {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ) (e : Link4D L) (U : GaugeConfig 2 L) :
    ∃ (κ : ℝ) (V_mode : SUN 2), 0 ≤ κ ∧ κ ≤ 6 ∧
      ∀ {φ : SUN 2 → ℝ}, Continuous φ →
        blockHeatBath 2 β {e} (fun X => φ (X e)) U =
          (∫ g : SUN 2, φ g * Real.exp ((β * κ) * su2HalfReTr (g * V_mode⁻¹)) ∂(sunHaar 2)) /
            (∫ g : SUN 2, Real.exp ((β * κ) * su2HalfReTr (g * V_mode⁻¹)) ∂(sunHaar 2)) := by
  obtain ⟨κ, M_dir, hκ_nn, hκ_card, hstaple_sum⟩ :=
    su2_sum_eq_norm_smul (incidentPlaquettes e) (stapleOfPlaquette U e)
  have hκ_le6 : κ ≤ 6 := hκ_card.trans (Nat.cast_le.mpr (card_incidentPlaquettes_le_six e))
  let V_mode : SUN 2 := M_dir⁻¹
  refine ⟨κ, V_mode, hκ_nn, hκ_le6, ?_⟩
  intro φ hφ_c
  let S_ext : ℝ := -β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e),
    (1 - su2HalfReTr (plaquetteHolonomy U p)) - β * ((incidentPlaquettes e).card : ℝ)
  have hsplice_eq : ∀ W : GaugeConfig 2 L, spliceConfig {e} W U = Function.update U e (W e) := by
    intro W; funext e'
    by_cases h : e' = e
    · subst h; simp [spliceConfig]
    · simp [spliceConfig, h]
  have hboltz : ∀ g : SUN 2,
      boltzmannWeight β (Function.update U e g) =
        Real.exp S_ext * Real.exp ((β * κ) * su2HalfReTr (g * V_mode⁻¹)) := by
    intro g
    have hw_mul : wilsonAction β (Function.update U e g) =
        β * wilsonAction 1 (Function.update U e g) := by
      unfold wilsonAction; simp [one_mul]
    unfold boltzmannWeight
    rw [hw_mul, wilsonAction_one_eq_card_sub_totalPlaquetteTrace]
    unfold totalPlaquetteTrace
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Plaquette4D L)))
      (p := fun p => p ∈ incidentPlaquettes e)
      (f := fun p => su2HalfReTr (plaquetteHolonomy (Function.update U e g) p))).symm
    have hfilt : Finset.univ.filter (fun p => p ∈ incidentPlaquettes e) = incidentPlaquettes e := by
      ext p; simp
    rw [hfilt] at hsplit
    have hnon_inc : ∑ p ∈ Finset.univ.filter (fun p => p ∉ incidentPlaquettes e),
        su2HalfReTr (plaquetteHolonomy (Function.update U e g) p) =
        ∑ p ∈ Finset.univ.filter (fun p => p ∉ incidentPlaquettes e),
          su2HalfReTr (plaquetteHolonomy U p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hnot : e ∉ plaquetteEdgeSet p := fun he =>
        hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, he⟩)
      rw [plaquetteHolonomy_congr (U := Function.update U e g) (V := U) p fun e' he' => by
        have hne : e' ≠ e := fun h => hnot (h ▸ he')
        exact Function.update_of_ne hne g U]
    have hinc : ∑ p ∈ incidentPlaquettes e,
        su2HalfReTr (plaquetteHolonomy (Function.update U e g) p) =
        κ * su2HalfReTr (g * V_mode⁻¹) := by
      unfold su2HalfReTr
      rw [← Finset.sum_div]
      have hrew : (∑ p ∈ incidentPlaquettes e,
          (plaquetteHolonomy (Function.update U e g) p).1.trace.re) =
          ∑ p ∈ incidentPlaquettes e, (g.1 * (stapleOfPlaquette U e p).1).trace.re :=
        Finset.sum_congr rfl fun p hp => trace_re_plaquetteHolonomy_update hge2 U e g hp
      rw [hrew]
      have htr_sum : (∑ p ∈ incidentPlaquettes e, (g.1 * (stapleOfPlaquette U e p).1).trace.re) =
          (g.1 * ∑ p ∈ incidentPlaquettes e, (stapleOfPlaquette U e p).1).trace.re := by
        rw [Matrix.mul_sum]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Complex.re_sum]
        rw [Finset.sum_comm]
      rw [htr_sum, hstaple_sum]
      have hvm : M_dir = V_mode⁻¹ := by simp [V_mode]
      rw [hvm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      change (κ * (g.1 * (V_mode⁻¹).1).trace.re) / 2 = κ * ((g.1 * (V_mode⁻¹).1).trace.re / 2)
      ring
    have hcard_split : (Fintype.card (Plaquette4D L) : ℝ) =
        ((incidentPlaquettes e).card : ℝ) +
          ((Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e)).card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Plaquette4D L))) (p := fun p => p ∈ incidentPlaquettes e)
      rw [hfilt, Finset.card_univ] at h
      exact_mod_cast h.symm
    rw [hsplit, hnon_inc, hinc, ← Real.exp_add]
    congr 1
    dsimp only [S_ext]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_split]
    ring
  have hmp_ev : MeasurePreserving (fun W : GaugeConfig 2 L => W e) (configHaar 2 L) (sunHaar 2) :=
    MeasureTheory.measurePreserving_eval (fun _ : Link4D L => sunHaar 2) e
  have hw_c : Continuous (fun g : SUN 2 => Real.exp ((β * κ) * su2HalfReTr (g * V_mode⁻¹))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_su2HalfReTr.comp (continuous_mul_const V_mode⁻¹)))
  unfold blockHeatBath blockPartition
  simp_rw [hsplice_eq, Function.update_self, hboltz]
  have hnum_pt : (fun W : GaugeConfig 2 L =>
      (Real.exp S_ext * Real.exp ((β * κ) * su2HalfReTr (W e * V_mode⁻¹))) * φ (W e)) =
      fun W => Real.exp S_ext * (φ (W e) * Real.exp ((β * κ) * su2HalfReTr (W e * V_mode⁻¹))) := by
    funext W; ring
  rw [hnum_pt, integral_const_mul, integral_const_mul,
    mul_div_mul_left _ _ (Real.exp_pos S_ext).ne']
  have hnum_ev : (∫ W : GaugeConfig 2 L,
      φ (W e) * Real.exp ((β * κ) * su2HalfReTr (W e * V_mode⁻¹)) ∂(configHaar 2 L)) =
      ∫ g : SUN 2, φ g * Real.exp ((β * κ) * su2HalfReTr (g * V_mode⁻¹)) ∂(sunHaar 2) := by
    rw [← hmp_ev.map_eq,
      integral_map (measurable_pi_apply e).aemeasurable (hφ_c.mul hw_c).aestronglyMeasurable]
  have hden_ev : (∫ W : GaugeConfig 2 L,
      Real.exp ((β * κ) * su2HalfReTr (W e * V_mode⁻¹)) ∂(configHaar 2 L)) =
      ∫ g : SUN 2, Real.exp ((β * κ) * su2HalfReTr (g * V_mode⁻¹)) ∂(sunHaar 2) := by
    rw [← hmp_ev.map_eq,
      integral_map (measurable_pi_apply e).aemeasurable hw_c.aestronglyMeasurable]
  rw [hnum_ev, hden_ev]

/-- Backward unit lattice shift `x - e_ν` on `Site4D L`. -/
def unshiftSite {L : Fin 4 → ℕ} (x : Site4D L) (ν : Fin 4) : Site4D L :=
  Function.update x ν (x ν - 1)

/-- The opposite parallel link of `e` inside plaquette `p` (matching the 4 branches of
`stapleOfPlaquette`). -/
def oppLink {L : Fin 4 → ℕ} (e : Link4D L) (p : Plaquette4D L) : Link4D L :=
  let z := p.1.1; let α := p.1.2.1; let γ := p.1.2.2
  if e = (z, α) then
    (shiftSite z γ, α)
  else if e = (shiftSite z α, γ) then
    (z, γ)
  else if e = (shiftSite z γ, α) then
    (z, α)
  else
    (shiftSite z α, γ)

/-- Every branch of `stapleOfPlaquette X e p` (`p ∈ incidentPlaquettes e`) has the uniform form
`A_p X * (X (oppLink e p))⁻¹ * B_p X` where `(oppLink e p).2 = e.2` and `A_p, B_p` depend only on
perpendicular links of direction `≠ e.2`. -/
private theorem stapleOfPlaquette_decomp_oppLink {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (e : Link4D L) {p : Plaquette4D L} (hp : p ∈ incidentPlaquettes e) :
    (oppLink e p).2 = e.2 ∧
    ∃ (A B : GaugeConfig 2 L → SUN 2),
      Continuous A ∧ Continuous B ∧
      (∀ W X : GaugeConfig 2 L, (∀ d : Link4D L, d.2 ≠ e.2 → W d = X d) →
        A W = A X ∧ B W = B X) ∧
      (∀ X : GaugeConfig 2 L,
        stapleOfPlaquette X e p = A X * (X (oppLink e p))⁻¹ * B X) := by
  rw [incidentPlaquettes, Finset.mem_filter] at hp
  have hp_mem := hp.2
  rcases p with ⟨⟨z, α, γ⟩, hlt⟩
  have hαγ : α ≠ γ := ne_of_lt hlt
  have hsh_α : shiftSite z α ≠ z := fun h => by
    have h1 := congrFun h α; simp only [shiftSite, Function.update_self] at h1
    have h0 : (1 : ZMod (L α)) = 0 := by linear_combination h1
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_one'' (ne_of_gt (lt_of_lt_of_le (by decide : 1 < 2) (hge2 α))),
      ZMod.val_zero] at hv; omega
  have hsh_γ : shiftSite z γ ≠ z := fun h => by
    have h1 := congrFun h γ; simp only [shiftSite, Function.update_self] at h1
    have h0 : (1 : ZMod (L γ)) = 0 := by linear_combination h1
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_one'' (ne_of_gt (lt_of_lt_of_le (by decide : 1 < 2) (hge2 γ))),
      ZMod.val_zero] at hv; omega
  have h12 : ((z, α) : Link4D L) ≠ (shiftSite z α, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h13 : ((z, α) : Link4D L) ≠ (shiftSite z γ, α) := fun h => hsh_γ (Prod.mk.inj h).1.symm
  have h14 : ((z, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h23 : ((shiftSite z α, γ) : Link4D L) ≠ (shiftSite z γ, α) :=
    fun h => hαγ.symm (Prod.mk.inj h).2
  have h24 : ((shiftSite z α, γ) : Link4D L) ≠ (z, γ) := fun h => hsh_α (Prod.mk.inj h).1
  have h34 : ((shiftSite z γ, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have hce (d : Link4D L) : Continuous (fun X : GaugeConfig 2 L => X d) := by
    change Continuous (fun X : Link4D L → SUN 2 => X d); exact continuous_apply d
  unfold plaquetteEdgeSet at hp_mem
  dsimp only at hp_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl
  · refine ⟨by simp [oppLink], fun X => X (shiftSite z α, γ), fun X => (X (z, γ))⁻¹,
      hce _, (hce _).inv, fun W X h => ⟨h _ hαγ.symm, by dsimp only; rw [h _ hαγ.symm]⟩, fun X => ?_⟩
    simp [stapleOfPlaquette, oppLink]
  · refine ⟨by simp [oppLink, h12.symm], fun X => (X (shiftSite z γ, α))⁻¹, fun X => X (z, α),
      (hce _).inv, hce _, fun W X h => ⟨by dsimp only; rw [h _ hαγ], h _ hαγ⟩, fun X => ?_⟩
    simp [stapleOfPlaquette, oppLink, h12.symm]
  · refine ⟨by simp [oppLink, h13.symm, h23.symm],
      fun X => (X (shiftSite z α, γ))⁻¹, fun X => X (z, γ),
      (hce _).inv, hce _, fun W X h => ⟨by dsimp only; rw [h _ hαγ.symm], h _ hαγ.symm⟩, fun X => ?_⟩
    simp [stapleOfPlaquette, oppLink, h13.symm, h23.symm]
  · refine ⟨by simp [oppLink, h14.symm, h24.symm, h34.symm],
      fun X => X (shiftSite z γ, α), fun X => (X (z, α))⁻¹,
      hce _, (hce _).inv, fun W X h => ⟨h _ hαγ, by dsimp only; rw [h _ hαγ]⟩, fun X => ?_⟩
    simp [stapleOfPlaquette, oppLink, h14.symm, h24.symm, h34.symm]

private theorem zmod_ne_zero_of_lt {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : k < n) :
    ((k : ℕ) : ZMod n) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hkn, ZMod.val_zero] at hv
  omega

/-- Geometric characterization of `oppLink e p` for `p ∈ incidentPlaquettes e`:
writing `e = (x, μ)`, there is a unique `(ν, b) ∈ {ν ≠ μ} × Bool` determining `p`, and
`oppLink e p = (if b then shiftSite x ν else unshiftSite x ν, μ)`. -/
private theorem oppLink_signature {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (e : Link4D L) {p : Plaquette4D L} (hp : p ∈ incidentPlaquettes e) :
    let ν : Fin 4 := if p.1.2.1 = e.2 then p.1.2.2 else p.1.2.1
    let b : Bool := decide (e = (p.1.1, p.1.2.1) ∨ e = (p.1.1, p.1.2.2))
    ν ≠ e.2 ∧
    p.1.1 = (if b then e.1 else unshiftSite e.1 ν) ∧
    oppLink e p = ((if b then shiftSite e.1 ν else unshiftSite e.1 ν), e.2) := by
  rw [incidentPlaquettes, Finset.mem_filter] at hp
  have hp_mem := hp.2
  rcases p with ⟨⟨z, α, γ⟩, hlt⟩
  have hαγ : α ≠ γ := ne_of_lt hlt
  have hsh_α : shiftSite z α ≠ z := fun h => by
    have h1 := congrFun h α; simp only [shiftSite, Function.update_self] at h1
    have h0 : ((1 : ℕ) : ZMod (L α)) = 0 := by push_cast; linear_combination h1
    exact zmod_ne_zero_of_lt (by decide) (lt_of_lt_of_le (by decide : 1 < 2) (hge2 α)) h0
  have hsh_γ : shiftSite z γ ≠ z := fun h => by
    have h1 := congrFun h γ; simp only [shiftSite, Function.update_self] at h1
    have h0 : ((1 : ℕ) : ZMod (L γ)) = 0 := by push_cast; linear_combination h1
    exact zmod_ne_zero_of_lt (by decide) (lt_of_lt_of_le (by decide : 1 < 2) (hge2 γ)) h0
  have h12 : ((z, α) : Link4D L) ≠ (shiftSite z α, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h13 : ((z, α) : Link4D L) ≠ (shiftSite z γ, α) := fun h => hsh_γ (Prod.mk.inj h).1.symm
  have h14 : ((z, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h23 : ((shiftSite z α, γ) : Link4D L) ≠ (shiftSite z γ, α) :=
    fun h => hαγ.symm (Prod.mk.inj h).2
  have h24 : ((shiftSite z α, γ) : Link4D L) ≠ (z, γ) := fun h => hsh_α (Prod.mk.inj h).1
  have h34 : ((shiftSite z γ, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have hunshift_shift (y : Site4D L) (ρ : Fin 4) : unshiftSite (shiftSite y ρ) ρ = y := by
    funext τ
    by_cases h : τ = ρ
    · subst h; simp [unshiftSite, shiftSite]
    · simp [unshiftSite, shiftSite, h]
  unfold plaquetteEdgeSet at hp_mem
  dsimp only at hp_mem ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl
  · simp [oppLink, hαγ.symm]
  · simp [oppLink, hαγ, h12.symm, h24, hunshift_shift]
  · simp [oppLink, hαγ.symm, h13.symm, h23.symm, h34, hunshift_shift]
  · simp [oppLink, hαγ, h14.symm, h24.symm, h34.symm]

/-- When `∀ μ, 4 ≤ L μ`, the `6` opposite parallel links `{oppLink e p | p ∈ incidentPlaquettes e}`
are pairwise distinct and pairwise `PlaquetteSeparated`. -/
private theorem oppLink_ne_and_plaquetteSeparated {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge4 : ∀ μ, 4 ≤ L μ) (e : Link4D L)
    {p₁ p₂ : Plaquette4D L} (hp₁ : p₁ ∈ incidentPlaquettes e) (hp₂ : p₂ ∈ incidentPlaquettes e)
    (hne : p₁ ≠ p₂) :
    oppLink e p₁ ≠ oppLink e p₂ ∧ PlaquetteSeparated {oppLink e p₁} {oppLink e p₂} := by
  have hge2 : ∀ μ, 2 ≤ L μ := fun μ => le_trans (by decide : 2 ≤ 4) (hge4 μ)
  obtain ⟨hν₁, hz₁, ho₁⟩ := oppLink_signature hge2 e hp₁
  obtain ⟨hν₂, hz₂, ho₂⟩ := oppLink_signature hge2 e hp₂
  set ν₁ : Fin 4 := if p₁.1.2.1 = e.2 then p₁.1.2.2 else p₁.1.2.1
  set b₁ : Bool := decide (e = (p₁.1.1, p₁.1.2.1) ∨ e = (p₁.1.1, p₁.1.2.2))
  set ν₂ : Fin 4 := if p₂.1.2.1 = e.2 then p₂.1.2.2 else p₂.1.2.1
  set b₂ : Bool := decide (e = (p₂.1.1, p₂.1.2.1) ∨ e = (p₂.1.1, p₂.1.2.2))
  -- First show `(ν₁, b₁) ≠ (ν₂, b₂)` because `(ν, b)` uniquely reconstructs `p`:
  have hsig_ne : ν₁ ≠ ν₂ ∨ b₁ ≠ b₂ := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hν_eq, hb_eq⟩
    apply hne
    apply Subtype.ext
    have hz_eq : p₁.1.1 = p₂.1.1 := by rw [hz₁, hz₂, hν_eq, hb_eq]
    have hpair1 : (p₁.1.2.1 = e.2 ∧ p₁.1.2.2 = ν₁) ∨ (p₁.1.2.1 = ν₁ ∧ p₁.1.2.2 = e.2) := by
      rw [incidentPlaquettes, Finset.mem_filter] at hp₁
      rcases p₁ with ⟨⟨z, α, γ⟩, hlt⟩
      unfold plaquetteEdgeSet at hp₁
      dsimp only [ν₁] at hp₁ ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁
      rcases hp₁.2 with h | h | h | h <;>
        [have hd := (Prod.mk.inj h).2.symm; have hd := (Prod.mk.inj h).2.symm;
         have hd := (Prod.mk.inj h).2.symm; have hd := (Prod.mk.inj h).2.symm]
      · left; simp [hd]
      · right; simp [hd]
      · left; simp [hd]
      · right; simp [hd]
    have hpair2 : (p₂.1.2.1 = e.2 ∧ p₂.1.2.2 = ν₁) ∨ (p₂.1.2.1 = ν₁ ∧ p₂.1.2.2 = e.2) := by
      rw [hν_eq]
      rw [incidentPlaquettes, Finset.mem_filter] at hp₂
      rcases p₂ with ⟨⟨z, α, γ⟩, hlt⟩
      unfold plaquetteEdgeSet at hp₂
      dsimp only [ν₂] at hp₂ ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₂
      rcases hp₂.2 with h | h | h | h <;>
        [have hd := (Prod.mk.inj h).2.symm; have hd := (Prod.mk.inj h).2.symm;
         have hd := (Prod.mk.inj h).2.symm; have hd := (Prod.mk.inj h).2.symm]
      · left; simp [hd]
      · right; simp [hd]
      · left; simp [hd]
      · right; simp [hd]
    have hpair_eq : p₁.1.2 = p₂.1.2 := by
      rcases hpair1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
        rcases hpair2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · exact Prod.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
      · exfalso; exact lt_asymm (ha1 ▸ hb1 ▸ p₁.2) (ha2 ▸ hb2 ▸ p₂.2)
      · exfalso; exact lt_asymm (ha1 ▸ hb1 ▸ p₁.2) (ha2 ▸ hb2 ▸ p₂.2)
      · exact Prod.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)
    exact Prod.ext hz_eq hpair_eq
  set y₁ : Site4D L := if b₁ then shiftSite e.1 ν₁ else unshiftSite e.1 ν₁
  set y₂ : Site4D L := if b₂ then shiftSite e.1 ν₂ else unshiftSite e.1 ν₂
  have h1_ne_0 (ρ : Fin 4) : (1 : ZMod (L ρ)) ≠ 0 := by
    simpa using zmod_ne_zero_of_lt (by decide) (lt_of_lt_of_le (by decide : 1 < 4) (hge4 ρ))
  have h2_ne_0 (ρ : Fin 4) : ((2 : ℕ) : ZMod (L ρ)) ≠ 0 :=
    zmod_ne_zero_of_lt (by decide) (lt_of_lt_of_le (by decide : 2 < 4) (hge4 ρ))
  have h3_ne_0 (ρ : Fin 4) : ((3 : ℕ) : ZMod (L ρ)) ≠ 0 :=
    zmod_ne_zero_of_lt (by decide) (lt_of_lt_of_le (by decide : 3 < 4) (hge4 ρ))
  -- Show `y₁ ≠ y₂` AND for every `ρ : Fin 4`, `y₂ ≠ shiftSite y₁ ρ` and `y₁ ≠ shiftSite y₂ ρ`:
  have hy_ne : y₁ ≠ y₂ := by
    intro hy
    rcases hsig_ne with hν | hb
    · have hc := congrFun hy ν₁
      dsimp only [y₁, y₂] at hc
      cases hb1 : b₁ <;> cases hb2 : b₂ <;>
        (rw [hb1, hb2] at hc;
         simp only [shiftSite, unshiftSite, Function.update_self,
           Function.update_of_ne hν, Bool.false_eq_true, ↓reduceIte] at hc)
      · exact h1_ne_0 ν₁ (by linear_combination -hc)
      · exact h1_ne_0 ν₁ (by linear_combination -hc)
      · exact h1_ne_0 ν₁ (by linear_combination hc)
      · exact h1_ne_0 ν₁ (by linear_combination hc)
    · have hν : ν₁ = ν₂ := by
        by_contra hν_ne
        have hc := congrFun hy ν₁
        dsimp only [y₁, y₂] at hc
        cases hb1 : b₁ <;> cases hb2 : b₂ <;>
          (rw [hb1, hb2] at hc;
           simp only [shiftSite, unshiftSite, Function.update_self,
             Function.update_of_ne hν_ne, Bool.false_eq_true, ↓reduceIte] at hc)
        · exact h1_ne_0 ν₁ (by linear_combination -hc)
        · exact h1_ne_0 ν₁ (by linear_combination -hc)
        · exact h1_ne_0 ν₁ (by linear_combination hc)
        · exact h1_ne_0 ν₁ (by linear_combination hc)
      have hc := congrFun hy ν₁
      dsimp only [y₁, y₂] at hc
      rw [← hν] at hc
      cases hb1 : b₁ <;> cases hb2 : b₂
      · exact hb (hb1.trans hb2.symm)
      · rw [hb1, hb2] at hc
        simp only [shiftSite, unshiftSite, Function.update_self, Bool.false_eq_true, ↓reduceIte] at hc
        exact h2_ne_0 ν₁ (by push_cast; linear_combination -hc)
      · rw [hb1, hb2] at hc
        simp only [shiftSite, unshiftSite, Function.update_self, Bool.false_eq_true, ↓reduceIte] at hc
        exact h2_ne_0 ν₁ (by push_cast; linear_combination hc)
      · exact hb (hb1.trans hb2.symm)
  have hy_noadj : ∀ (u v : Site4D L),
      ((u = y₁ ∧ v = y₂) ∨ (u = y₂ ∧ v = y₁)) → ∀ ρ : Fin 4, v ≠ shiftSite u ρ := by
    have hdir (ρ : Fin 4) : y₂ ≠ shiftSite y₁ ρ ∧ y₁ ≠ shiftSite y₂ ρ := by
      rcases hsig_ne with hν | hb
      · -- `y₁` and `y₂` differ from `e.1` at two distinct coordinates `ν₁ ≠ ν₂`,
        -- whereas `shiftSite` modifies only one coordinate `ρ` (`either ρ ≠ ν₁ or ρ ≠ ν₂`)!
        have hρ : ρ ≠ ν₁ ∨ ρ ≠ ν₂ := by
          by_cases h : ρ = ν₁
          · exact Or.inr (h ▸ hν)
          · exact Or.inl h
        constructor <;> intro hadj
        · rcases hρ with hρ1 | hρ2
          · have hc := congrFun hadj ν₁
            rw [shiftSite, Function.update_of_ne hρ1.symm] at hc
            dsimp only [y₁, y₂] at hc
            cases hb1 : b₁ <;> cases hb2 : b₂ <;>
              (rw [hb1, hb2] at hc;
               simp only [shiftSite, unshiftSite, Function.update_self,
                 Function.update_of_ne hν, Bool.false_eq_true, ↓reduceIte] at hc)
            · exact h1_ne_0 ν₁ (by linear_combination hc)
            · exact h1_ne_0 ν₁ (by linear_combination hc)
            · exact h1_ne_0 ν₁ (by linear_combination -hc)
            · exact h1_ne_0 ν₁ (by linear_combination -hc)
          · have hc := congrFun hadj ν₂
            rw [shiftSite, Function.update_of_ne hρ2.symm] at hc
            dsimp only [y₁, y₂] at hc
            cases hb1 : b₁ <;> cases hb2 : b₂ <;>
              (rw [hb1, hb2] at hc;
               simp only [shiftSite, unshiftSite, Function.update_self,
                 Function.update_of_ne hν.symm, Bool.false_eq_true, ↓reduceIte] at hc)
            · exact h1_ne_0 ν₂ (by linear_combination -hc)
            · exact h1_ne_0 ν₂ (by linear_combination hc)
            · exact h1_ne_0 ν₂ (by linear_combination -hc)
            · exact h1_ne_0 ν₂ (by linear_combination hc)
        · rcases hρ with hρ1 | hρ2
          · have hc := congrFun hadj ν₁
            rw [shiftSite, Function.update_of_ne hρ1.symm] at hc
            dsimp only [y₁, y₂] at hc
            cases hb1 : b₁ <;> cases hb2 : b₂ <;>
              (rw [hb1, hb2] at hc;
               simp only [shiftSite, unshiftSite, Function.update_self,
                 Function.update_of_ne hν, Bool.false_eq_true, ↓reduceIte] at hc)
            · exact h1_ne_0 ν₁ (by linear_combination -hc)
            · exact h1_ne_0 ν₁ (by linear_combination -hc)
            · exact h1_ne_0 ν₁ (by linear_combination hc)
            · exact h1_ne_0 ν₁ (by linear_combination hc)
          · have hc := congrFun hadj ν₂
            rw [shiftSite, Function.update_of_ne hρ2.symm] at hc
            dsimp only [y₁, y₂] at hc
            cases hb1 : b₁ <;> cases hb2 : b₂ <;>
              (rw [hb1, hb2] at hc;
               simp only [shiftSite, unshiftSite, Function.update_self,
                 Function.update_of_ne hν.symm, Bool.false_eq_true, ↓reduceIte] at hc)
            · exact h1_ne_0 ν₂ (by linear_combination hc)
            · exact h1_ne_0 ν₂ (by linear_combination -hc)
            · exact h1_ne_0 ν₂ (by linear_combination hc)
            · exact h1_ne_0 ν₂ (by linear_combination -hc)
      · -- `ν₁ = ν₂` (otherwise the previous case applies; check `by_cases hν : ν₁ = ν₂`):
        by_cases hν : ν₁ = ν₂
        · constructor <;> intro hadj
          · by_cases hρ : ρ = ν₁
            · have hc := congrFun hadj ν₁
              rw [hρ, shiftSite, Function.update_self] at hc
              dsimp only [y₁, y₂] at hc
              rw [← hν] at hc
              cases hb1 : b₁ <;> cases hb2 : b₂
              · exact hb (hb1.trans hb2.symm)
              · rw [hb1, hb2] at hc
                simp only [shiftSite, unshiftSite, Function.update_self,
                  Bool.false_eq_true, ↓reduceIte] at hc
                exact h1_ne_0 ν₁ (by linear_combination hc)
              · rw [hb1, hb2] at hc
                simp only [shiftSite, unshiftSite, Function.update_self,
                  Bool.false_eq_true, ↓reduceIte] at hc
                exact h3_ne_0 ν₁ (by push_cast; linear_combination -hc)
              · exact hb (hb1.trans hb2.symm)
            · have hc := congrFun hadj ν₁
              rw [shiftSite, Function.update_of_ne (Ne.symm hρ)] at hc
              dsimp only [y₁, y₂] at hc
              rw [← hν] at hc
              cases hb1 : b₁ <;> cases hb2 : b₂
              · exact hb (hb1.trans hb2.symm)
              · rw [hb1, hb2] at hc
                simp only [shiftSite, unshiftSite, Function.update_self,
                  Bool.false_eq_true, ↓reduceIte] at hc
                exact h2_ne_0 ν₁ (by push_cast; linear_combination hc)
              · rw [hb1, hb2] at hc
                simp only [shiftSite, unshiftSite, Function.update_self,
                  Bool.false_eq_true, ↓reduceIte] at hc
                exact h2_ne_0 ν₁ (by push_cast; linear_combination -hc)
              · exact hb (hb1.trans hb2.symm)
          · by_cases hρ : ρ = ν₁
            · have hc := congrFun hadj ν₁
              rw [hρ, shiftSite, Function.update_self] at hc
              dsimp only [y₁, y₂] at hc
              rw [← hν] at hc
              cases hb1 : b₁ <;> cases hb2 : b₂
              · exact hb (hb1.trans hb2.symm)
              · rw [hb1, hb2] at hc
                simp only [shiftSite, unshiftSite, Function.update_self,
                  Bool.false_eq_true, ↓reduceIte] at hc
                exact h3_ne_0 ν₁ (by push_cast; linear_combination -hc)
              · rw [hb1, hb2] at hc
                simp only [shiftSite, unshiftSite, Function.update_self,
                  Bool.false_eq_true, ↓reduceIte] at hc
                exact h1_ne_0 ν₁ (by linear_combination hc)
              · exact hb (hb1.trans hb2.symm)
            · have hc := congrFun hadj ν₁
              rw [shiftSite, Function.update_of_ne (Ne.symm hρ)] at hc
              dsimp only [y₁, y₂] at hc
              rw [← hν] at hc
              cases hb1 : b₁ <;> cases hb2 : b₂
              · exact hb (hb1.trans hb2.symm)
              · rw [hb1, hb2] at hc
                simp only [shiftSite, unshiftSite, Function.update_self,
                  Bool.false_eq_true, ↓reduceIte] at hc
                exact h2_ne_0 ν₁ (by push_cast; linear_combination -hc)
              · rw [hb1, hb2] at hc
                simp only [shiftSite, unshiftSite, Function.update_self,
                  Bool.false_eq_true, ↓reduceIte] at hc
                exact h2_ne_0 ν₁ (by push_cast; linear_combination hc)
              · exact hb (hb1.trans hb2.symm)
        · -- `ν₁ ≠ ν₂` handled identically:
          have hρ : ρ ≠ ν₁ ∨ ρ ≠ ν₂ := by
            by_cases h : ρ = ν₁
            · exact Or.inr (h ▸ hν)
            · exact Or.inl h
          constructor <;> intro hadj
          · rcases hρ with hρ1 | hρ2
            · have hc := congrFun hadj ν₁
              rw [shiftSite, Function.update_of_ne hρ1.symm] at hc
              dsimp only [y₁, y₂] at hc
              cases hb1 : b₁ <;> cases hb2 : b₂ <;>
                (rw [hb1, hb2] at hc;
                 simp only [shiftSite, unshiftSite, Function.update_self,
                   Function.update_of_ne hν, Bool.false_eq_true, ↓reduceIte] at hc)
              · exact h1_ne_0 ν₁ (by linear_combination hc)
              · exact h1_ne_0 ν₁ (by linear_combination hc)
              · exact h1_ne_0 ν₁ (by linear_combination -hc)
              · exact h1_ne_0 ν₁ (by linear_combination -hc)
            · have hc := congrFun hadj ν₂
              rw [shiftSite, Function.update_of_ne hρ2.symm] at hc
              dsimp only [y₁, y₂] at hc
              cases hb1 : b₁ <;> cases hb2 : b₂ <;>
                (rw [hb1, hb2] at hc;
                 simp only [shiftSite, unshiftSite, Function.update_self,
                   Function.update_of_ne (Ne.symm hν), Bool.false_eq_true, ↓reduceIte] at hc)
              · exact h1_ne_0 ν₂ (by linear_combination -hc)
              · exact h1_ne_0 ν₂ (by linear_combination hc)
              · exact h1_ne_0 ν₂ (by linear_combination -hc)
              · exact h1_ne_0 ν₂ (by linear_combination hc)
          · rcases hρ with hρ1 | hρ2
            · have hc := congrFun hadj ν₁
              rw [shiftSite, Function.update_of_ne hρ1.symm] at hc
              dsimp only [y₁, y₂] at hc
              cases hb1 : b₁ <;> cases hb2 : b₂ <;>
                (rw [hb1, hb2] at hc;
                 simp only [shiftSite, unshiftSite, Function.update_self,
                   Function.update_of_ne hν, Bool.false_eq_true, ↓reduceIte] at hc)
              · exact h1_ne_0 ν₁ (by linear_combination -hc)
              · exact h1_ne_0 ν₁ (by linear_combination -hc)
              · exact h1_ne_0 ν₁ (by linear_combination hc)
              · exact h1_ne_0 ν₁ (by linear_combination hc)
            · have hc := congrFun hadj ν₂
              rw [shiftSite, Function.update_of_ne hρ2.symm] at hc
              dsimp only [y₁, y₂] at hc
              cases hb1 : b₁ <;> cases hb2 : b₂ <;>
                (rw [hb1, hb2] at hc;
                 simp only [shiftSite, unshiftSite, Function.update_self,
                   Function.update_of_ne (Ne.symm hν), Bool.false_eq_true, ↓reduceIte] at hc)
              · exact h1_ne_0 ν₂ (by linear_combination hc)
              · exact h1_ne_0 ν₂ (by linear_combination -hc)
              · exact h1_ne_0 ν₂ (by linear_combination hc)
              · exact h1_ne_0 ν₂ (by linear_combination -hc)
    intro u v huv ρ
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hdir ρ).1
    · exact (hdir ρ).2
  have ho_ne : oppLink e p₁ ≠ oppLink e p₂ := by
    rw [ho₁, ho₂]; intro h; exact hy_ne (Prod.mk.inj h).1
  refine ⟨ho_ne, ⟨Finset.disjoint_singleton.mpr ho_ne, fun q => ?_⟩⟩
  by_cases hq1 : oppLink e p₁ ∈ plaquetteEdgeSet q
  · right
    rw [Finset.disjoint_singleton_right]
    intro hq2
    rw [ho₁] at hq1
    rw [ho₂] at hq2
    rcases q with ⟨⟨w, a, b⟩, hab⟩
    have hab_ne : a ≠ b := ne_of_lt hab
    unfold plaquetteEdgeSet at hq1 hq2
    dsimp only at hq1 hq2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq1 hq2
    rcases hq1 with ⟨hy1, hd1⟩ | ⟨hy1, hd1⟩ | ⟨hy1, hd1⟩ | ⟨hy1, hd1⟩ <;>
      rcases hq2 with ⟨hy2, hd2⟩ | ⟨hy2, hd2⟩ | ⟨hy2, hd2⟩ | ⟨hy2, hd2⟩
    · exact hy_ne (hy1.trans hy2.symm)
    · exact hab_ne (hd1.symm.trans hd2)
    · exact hy_noadj y₁ y₂ (Or.inl ⟨rfl, rfl⟩) b (by rw [hy2, ← hy1])
    · exact hab_ne (hd1.symm.trans hd2)
    · exact hab_ne (hd2.symm.trans hd1)
    · exact hy_ne (hy1.trans hy2.symm)
    · exact hab_ne (hd2.symm.trans hd1)
    · exact hy_noadj y₂ y₁ (Or.inr ⟨rfl, rfl⟩) a (by rw [hy1, ← hy2])
    · exact hy_noadj y₂ y₁ (Or.inr ⟨rfl, rfl⟩) b (by rw [hy1, ← hy2])
    · exact hab_ne (hd1.symm.trans hd2)
    · exact hy_ne (hy1.trans hy2.symm)
    · exact hab_ne (hd1.symm.trans hd2)
    · exact hab_ne (hd2.symm.trans hd1)
    · exact hy_noadj y₁ y₂ (Or.inl ⟨rfl, rfl⟩) a (by rw [hy2, ← hy1])
    · exact hab_ne (hd2.symm.trans hd1)
    · exact hy_ne (hy1.trans hy2.symm)
  · exact Or.inl (Finset.disjoint_singleton_right.mpr hq1)

/-- **Unconditional All-Mode Polynomial Plaquette Covariance Floor on `wilsonMeasure 2 L β`**:
On every even 4D periodic torus with `∀ μ, Even (L μ)` and `∀ μ, 4 ≤ L μ`, for every coupling
`β ≥ 0`, every real mode vector `c : Plaquette4D L → ℝ`, and every scalar shift `a : ℝ`,
`(9 * (4 + 12 * β)) / ((4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2) * ∑ p, (c p) ^ 2 ≤ Var_μ(∑ p, c p * u_p) ≤ ∫ (∑ p, c p * u_p - a) ^ 2 ∂μ`. -/
theorem su2_wilsonMeasure_allMode_plaquette_var_ge {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hEven : ∀ μ, Even (L μ)) (hge4 : ∀ μ, 4 ≤ L μ)
    {β : ℝ} (hβ : 0 ≤ β) (c : Plaquette4D L → ℝ) (a : ℝ) :
    let μ := wilsonMeasure 2 L β
    let F : GaugeConfig 2 L → ℝ :=
      fun U => ∑ p : Plaquette4D L, c p * su2HalfReTr (plaquetteHolonomy U p)
    let mF := ∫ V, F V ∂μ
    ((9 * (4 + 12 * β)) / ((4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2)) *
        (∑ p : Plaquette4D L, (c p) ^ 2) ≤ (∫ U, (F U - mF) ^ 2 ∂μ) ∧
    (∫ U, (F U - mF) ^ 2 ∂μ) ≤ ∫ U, (F U - a) ^ 2 ∂μ := by
  intro μ F mF
  have hge2 : ∀ μ, 2 ≤ L μ := fun μ => le_trans (by decide : 2 ≤ 4) (hge4 μ)
  have hF_c : Continuous F :=
    continuous_finsetSum Finset.univ fun p _ =>
      continuous_const.mul (continuous_su2HalfReTr.comp (continuous_plaquetteHolonomy p))
  -- Second assertion: variance minimizes second moment over all shifts `a : ℝ`:
  have hshift : (∫ U, (F U - mF) ^ 2 ∂μ) ≤ ∫ U, (F U - a) ^ 2 ∂μ := by
    have hi_var : Integrable (fun U => (F U - mF) ^ 2) μ :=
      ((hF_c.sub continuous_const).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_F : Integrable F μ :=
      hF_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_lin : Integrable (fun U => (2 * (mF - a)) * (F U - mF)) μ :=
      (hi_F.sub (integrable_const mF)).const_mul (2 * (mF - a))
    have hi_12 : Integrable (fun U => (F U - mF) ^ 2 + (2 * (mF - a)) * (F U - mF)) μ :=
      hi_var.add hi_lin
    have hpt : (fun U => (F U - a) ^ 2) =
        fun U => ((F U - mF) ^ 2 + (2 * (mF - a)) * (F U - mF)) + (mF - a) ^ 2 := by
      funext U; ring
    rw [hpt,
      integral_add hi_12 (integrable_const ((mF - a) ^ 2)),
      integral_add hi_var hi_lin,
      integral_const_mul, integral_sub hi_F (integrable_const mF)]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul]
    change (∫ U, (F U - mF) ^ 2 ∂μ) ≤
      ((∫ U, (F U - mF) ^ 2 ∂μ) + 2 * (mF - a) * (mF - mF)) + (mF - a) ^ 2
    nlinarith [sq_nonneg (mF - a)]
  refine ⟨?_, hshift⟩
  -- First assertion: condition on `parityStarLinks L` via `wilsonMeasure_var_decomp_blockHeatBath`!
  let S_star := parityStarLinks L
  let fe : Link4D L → GaugeConfig 2 L → ℝ := fun e U =>
    ∑ p ∈ incidentPlaquettes e, c p * su2HalfReTr (plaquetteHolonomy U p)
  have hfe_c (e : Link4D L) : Continuous (fe e) :=
    continuous_finsetSum (incidentPlaquettes e) fun p _ =>
      continuous_const.mul (continuous_su2HalfReTr.comp (continuous_plaquetteHolonomy p))
  have hF_eq : F = fun U => ∑ e ∈ S_star, fe e U := by
    funext U; exact sum_plaquettes_eq_sum_parityStarLinks hEven hge2 _
  have hsep_star : ∀ e₁ ∈ S_star, ∀ e₂ ∈ S_star, e₁ ≠ e₂ → PlaquetteSeparated {e₁} {e₂} :=
    fun e₁ he₁ e₂ he₂ hne => plaquetteSeparated_singleton_of_mem_parityStarLinks hEven hge2 he₁ he₂ hne
  have hfe_indep : ∀ e₁ ∈ S_star, ∀ e₂ ∈ S_star, e₁ ≠ e₂ →
      ∀ W X : GaugeConfig 2 L, fe e₁ (spliceConfig {e₂} W X) = fe e₁ X := by
    intro e₁ he₁ e₂ he₂ hne W X
    dsimp only [fe]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [incidentPlaquettes, Finset.mem_filter] at hp
    have hsep := hsep_star e₁ he₁ e₂ he₂ hne
    have hnot2 : e₂ ∉ plaquetteEdgeSet p := by
      rcases hsep.2 p with hd1 | hd2
      · exfalso; exact Finset.disjoint_singleton_right.mp hd1 hp.2
      · exact Finset.disjoint_singleton_right.mp hd2
    rw [plaquetteHolonomy_congr (U := spliceConfig {e₂} W X) (V := X) p fun d hd => by
      have hd_ne : d ≠ e₂ := fun h => hnot2 (h ▸ hd)
      simp [spliceConfig, hd_ne]]
  have hbiU_star : S_star.biUnion (fun e => ({e} : Finset (Link4D L))) = S_star := by
    ext e; simp
  -- Step 1: Conditional variance on `{e}` for each `e ∈ S_star`:
  have hstep1 : ∀ (e : Link4D L) (U : GaugeConfig 2 L),
      (3 / ((4 + 6 * β) * (3 + 12 * β))) *
          (∑ i : Fin 4,
            (su2Coord (∑ p ∈ incidentPlaquettes e, (c p : ℂ) • (stapleOfPlaquette U e p).1) i) ^ 2) ≤
        blockHeatBath 2 β {e} (fun X => (fe e X - blockHeatBath 2 β {e} (fe e) X) ^ 2) U := by
    intro e U
    obtain ⟨κ, V_mode, hκ_nn, hκ_le6, hvmf⟩ := su2_singleton_blockHeatBath_eq_vmf hge2 β e U
    let φ : SUN 2 → ℝ := fun g => ∑ p ∈ incidentPlaquettes e,
      c p * su2HalfReTr (g * stapleOfPlaquette U e p)
    have hφ_c : Continuous φ :=
      continuous_finsetSum (incidentPlaquettes e) fun p _ =>
        continuous_const.mul (continuous_su2HalfReTr.comp (continuous_mul_const _))
    have hfe_upd : ∀ W : GaugeConfig 2 L, fe e (spliceConfig {e} W U) = φ (W e) := by
      intro W
      have hsp : spliceConfig {e} W U = Function.update U e (W e) := by
        funext d
        by_cases h : d = e
        · subst h; simp [spliceConfig]
        · simp [spliceConfig, h]
      rw [hsp]
      dsimp only [fe, φ]
      refine Finset.sum_congr rfl fun p hp => ?_
      congr 1
      unfold su2HalfReTr
      rw [trace_re_plaquetteHolonomy_update hge2 U e (W e) hp]
      rfl
    let m_e := blockHeatBath 2 β {e} (fe e) U
    have hm_e_eq : m_e = blockHeatBath 2 β {e} (fun X => φ (X e)) U :=
      blockHeatBath_congr 2 β {e} U fun W => by
        rw [hfe_upd W]
        simp [spliceConfig]
    have hvar_eq : blockHeatBath 2 β {e}
        (fun X => (fe e X - blockHeatBath 2 β {e} (fe e) X) ^ 2) U =
        blockHeatBath 2 β {e} (fun X => (φ (X e) - m_e) ^ 2) U :=
      blockHeatBath_congr 2 β {e} U fun W => by
        dsimp only [m_e]
        rw [blockHeatBath_spliceConfig_right 2 β {e} (fe e) W U, hfe_upd W]
        simp [spliceConfig]
    have hφ2_c : Continuous (fun g : SUN 2 =>
        (φ g - (∫ g' : SUN 2, φ g' * Real.exp ((β * κ) * su2HalfReTr (g' * V_mode⁻¹)) ∂(sunHaar 2)) /
          (∫ g' : SUN 2, Real.exp ((β * κ) * su2HalfReTr (g' * V_mode⁻¹)) ∂(sunHaar 2))) ^ 2) :=
      (hφ_c.sub continuous_const).pow 2
    rw [hvar_eq, hm_e_eq, hvmf hφ_c, hvmf hφ2_c]
    have ht_nn : 0 ≤ β * κ := mul_nonneg hβ hκ_nn
    have ht_le : β * κ ≤ 6 * β := by
      simpa only [mul_comm β 6] using mul_le_mul_of_nonneg_left hκ_le6 hβ
    have hlin := su2_haar_vmf_linear_var_ge (incidentPlaquettes e) c
      (stapleOfPlaquette U e) ht_nn V_mode
    dsimp only at hlin
    have hcoef : 3 / ((4 + 6 * β) * (3 + 12 * β)) ≤
        3 / ((4 + β * κ) * (3 + 2 * (β * κ))) := by
      apply div_le_div_of_nonneg_left (by norm_num)
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hlin
  -- Step 2: Bound `∫ (∑_{i : Fin 4} (su2Coord (∑_{p ∋ e} c_p • staple U e p) i)²) ∂μ` by conditioning
  -- on `oppBlock e := (incidentPlaquettes e).biUnion (fun p => {oppLink e p})`!
  have hstep2 : ∀ e : Link4D L,
      ((3 * (4 + 12 * β)) / ((4 + 6 * β) * (3 + 12 * β))) *
          (∑ p ∈ incidentPlaquettes e, (c p) ^ 2) ≤
        ∫ U, (∑ i : Fin 4,
          (su2Coord (∑ p ∈ incidentPlaquettes e,
            (c p : ℂ) • (stapleOfPlaquette U e p).1) i) ^ 2) ∂μ := by
    intro e
    let s_inc := incidentPlaquettes e
    let B_opp : Plaquette4D L → Finset (Link4D L) := fun p => {oppLink e p}
    let gp : Plaquette4D L → Fin 4 → GaugeConfig 2 L → ℝ :=
      fun p i X => c p * su2Coord (stapleOfPlaquette X e p).1 i
    have hsep_opp : ∀ p₁ ∈ s_inc, ∀ p₂ ∈ s_inc, p₁ ≠ p₂ →
        PlaquetteSeparated (B_opp p₁) (B_opp p₂) :=
      fun p₁ hp₁ p₂ hp₂ hne => (oppLink_ne_and_plaquetteSeparated hge4 e hp₁ hp₂ hne).2
    have hgp_c : ∀ i : Fin 4, ∀ p ∈ s_inc, Continuous (gp p i) := by
      intro i p hp
      obtain ⟨_, A, B, hAc, hBc, _, hst⟩ := stapleOfPlaquette_decomp_oppLink hge2 e hp
      have hce : Continuous (fun X : GaugeConfig 2 L => X (oppLink e p)) := by
        change Continuous (fun X : Link4D L → SUN 2 => X (oppLink e p))
        exact continuous_apply _
      have heq : gp p i = fun X => c p * su2Coord (A X * (X (oppLink e p))⁻¹ * B X).1 i := by
        funext X; dsimp only [gp]; rw [hst X]
      rw [heq]
      exact continuous_const.mul ((continuous_su2Coord_sun i).comp ((hAc.mul hce.inv).mul hBc))
    have hgp_indep : ∀ i : Fin 4, ∀ p₁ ∈ s_inc, ∀ p₂ ∈ s_inc, p₁ ≠ p₂ →
        ∀ W X : GaugeConfig 2 L, gp p₁ i (spliceConfig (B_opp p₂) W X) = gp p₁ i X := by
      intro i p₁ hp₁ p₂ hp₂ hne W X
      obtain ⟨_, A, B, _, _, hAB_inv, hst⟩ := stapleOfPlaquette_decomp_oppLink hge2 e hp₁
      obtain ⟨hdir2, _⟩ := stapleOfPlaquette_decomp_oppLink hge2 e hp₂
      have ho_ne := (oppLink_ne_and_plaquetteSeparated hge4 e hp₁ hp₂ hne).1
      have hAB := hAB_inv (spliceConfig {oppLink e p₂} W X) X fun d hd => by
        have hd_ne : d ≠ oppLink e p₂ := fun h => hd (h ▸ hdir2)
        simp [spliceConfig, hd_ne]
      dsimp only [gp, B_opp]
      rw [hst, hst, hAB.1, hAB.2]
      simp [spliceConfig, ho_ne]
    -- Single-opposite-link 4-component conditional variance lower bound for each `p ∈ s_inc`:
    have hopp_var : ∀ p ∈ s_inc, ∀ U : GaugeConfig 2 L,
        ((3 * (4 + 12 * β)) / ((4 + 6 * β) * (3 + 12 * β))) * (c p) ^ 2 ≤
          ∑ i : Fin 4, blockHeatBath 2 β (B_opp p)
            (fun X => (gp p i X - blockHeatBath 2 β (B_opp p) (gp p i) X) ^ 2) U := by
      intro p hp U
      obtain ⟨_, A, B, _, _, hAB_inv, hst⟩ := stapleOfPlaquette_decomp_oppLink hge2 e hp
      obtain ⟨hdir, _⟩ := stapleOfPlaquette_decomp_oppLink hge2 e hp
      obtain ⟨κ', V', hκ'_nn, hκ'_le6, hvmf'⟩ :=
        su2_singleton_blockHeatBath_eq_vmf hge2 β (oppLink e p) U
      let A₀ : SUN 2 := A U
      let B₀ : SUN 2 := B U
      have hgp_splice : ∀ (i : Fin 4) (W : GaugeConfig 2 L),
          gp p i (spliceConfig (B_opp p) W U) =
            c p * su2Coord (A₀ * (W (oppLink e p))⁻¹ * B₀).1 i := by
        intro i W
        have hAB := hAB_inv (spliceConfig {oppLink e p} W U) U fun d hd => by
          have hd_ne : d ≠ oppLink e p := fun h => hd (h ▸ hdir)
          simp [spliceConfig, hd_ne]
        dsimp only [gp, B_opp, A₀, B₀]
        rw [hst, hAB.1, hAB.2]
        simp [spliceConfig]
      have hid_var : ∀ i : Fin 4,
          blockHeatBath 2 β (B_opp p)
            (fun X => (gp p i X - blockHeatBath 2 β (B_opp p) (gp p i) X) ^ 2) U =
          (c p) ^ 2 *
            (let Z := ∫ g : SUN 2, Real.exp ((β * κ') * su2HalfReTr (g * V'⁻¹)) ∂(sunHaar 2)
             let μ_i := (∫ g : SUN 2, su2Coord (A₀ * g⁻¹ * B₀).1 i *
               Real.exp ((β * κ') * su2HalfReTr (g * V'⁻¹)) ∂(sunHaar 2)) / Z
             (∫ g : SUN 2, (su2Coord (A₀ * g⁻¹ * B₀).1 i - μ_i) ^ 2 *
               Real.exp ((β * κ') * su2HalfReTr (g * V'⁻¹)) ∂(sunHaar 2)) / Z) := by
        intro i
        let ψ : SUN 2 → ℝ := fun g => su2Coord (A₀ * g⁻¹ * B₀).1 i
        have hψ_c : Continuous ψ :=
          (continuous_su2Coord_sun i).comp ((continuous_const.mul continuous_inv).mul continuous_const)
        let m_pi := blockHeatBath 2 β (B_opp p) (gp p i) U
        have hm_pi_eq : m_pi = c p * blockHeatBath 2 β {oppLink e p} (fun X => ψ (X (oppLink e p))) U := by
          have h1 : m_pi = blockHeatBath 2 β {oppLink e p} (fun X => c p * ψ (X (oppLink e p))) U :=
            blockHeatBath_congr 2 β {oppLink e p} U fun W => by
              rw [show ({oppLink e p} : Finset (Link4D L)) = B_opp p from rfl, hgp_splice i W]
              dsimp only [B_opp, ψ]
              simp [spliceConfig]
          rw [h1, blockHeatBath_const_mul]
        have hvar_pi : blockHeatBath 2 β (B_opp p)
            (fun X => (gp p i X - blockHeatBath 2 β (B_opp p) (gp p i) X) ^ 2) U =
            (c p) ^ 2 * blockHeatBath 2 β {oppLink e p}
              (fun X => (ψ (X (oppLink e p)) -
                blockHeatBath 2 β {oppLink e p} (fun Y => ψ (Y (oppLink e p))) U) ^ 2) U := by
          have h1 : blockHeatBath 2 β (B_opp p)
              (fun X => (gp p i X - blockHeatBath 2 β (B_opp p) (gp p i) X) ^ 2) U =
              blockHeatBath 2 β {oppLink e p}
                (fun X => (c p) ^ 2 * (ψ (X (oppLink e p)) -
                  blockHeatBath 2 β {oppLink e p} (fun Y => ψ (Y (oppLink e p))) U) ^ 2) U := by
            dsimp only [B_opp]
            refine blockHeatBath_congr 2 β {oppLink e p} U fun W => ?_
            rw [blockHeatBath_spliceConfig_right 2 β {oppLink e p} (gp p i) W U]
            have hgp_w : gp p i (spliceConfig {oppLink e p} W U) =
                c p * ψ (W (oppLink e p)) := hgp_splice i W
            have hm_w : blockHeatBath 2 β {oppLink e p} (gp p i) U =
                c p * blockHeatBath 2 β {oppLink e p} (fun Y => ψ (Y (oppLink e p))) U := hm_pi_eq
            rw [hgp_w, hm_w]
            simp only [spliceConfig, Finset.mem_singleton, ↓reduceIte]
            ring
          rw [h1, blockHeatBath_const_mul]
        have hψ2_c : Continuous (fun g : SUN 2 =>
            (ψ g - (∫ g' : SUN 2, ψ g' * Real.exp ((β * κ') * su2HalfReTr (g' * V'⁻¹)) ∂(sunHaar 2)) /
              (∫ g' : SUN 2, Real.exp ((β * κ') * su2HalfReTr (g' * V'⁻¹)) ∂(sunHaar 2))) ^ 2) :=
          (hψ_c.sub continuous_const).pow 2
        rw [hvar_pi, hvmf' hψ_c, hvmf' hψ2_c]
      simp_rw [hid_var, ← Finset.mul_sum]
      have ht'_nn : 0 ≤ β * κ' := mul_nonneg hβ hκ'_nn
      have ht'_le : β * κ' ≤ 6 * β := by
        simpa only [mul_comm β 6] using mul_le_mul_of_nonneg_left hκ'_le6 hβ
      have hst_tr := su2_haar_vmf_staple_traceVar_ge ht'_nn V' A₀ B₀
      dsimp only at hst_tr
      have hmono_t : (3 * (4 + 12 * β)) / ((4 + 6 * β) * (3 + 12 * β)) ≤
          (3 * (4 + 2 * (β * κ'))) / ((4 + β * κ') * (3 + 2 * (β * κ'))) := by
        rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith))
          (mul_pos (by linarith) (by linarith))]
        have hdiff : 3 * (4 + 2 * (β * κ')) * ((4 + 6 * β) * (3 + 12 * β)) -
            3 * (4 + 12 * β) * ((4 + β * κ') * (3 + 2 * (β * κ'))) =
            12 * (6 * β - β * κ') * ((6 * β) * (β * κ') + 2 * (6 * β) + 2 * (β * κ') + 5) := by
          ring
        have hfac_nn : 0 ≤ 12 * (6 * β - β * κ') *
            ((6 * β) * (β * κ') + 2 * (6 * β) + 2 * (β * κ') + 5) := by
          refine mul_nonneg (mul_nonneg (by norm_num) (by linarith)) ?_
          have hp1 : 0 ≤ (6 * β) * (β * κ') := mul_nonneg (by linarith) ht'_nn
          linarith
        linarith
      rw [mul_comm ((c p) ^ 2)]
      exact mul_le_mul_of_nonneg_right (le_trans hmono_t hst_tr) (sq_nonneg (c p))
    -- Apply `blockHeatBath_biUnion_sq_sum_ge_condVar` for each `i : Fin 4`, sum over `i`, and integrate!
    let K_norm : GaugeConfig 2 L → ℝ := fun X =>
      ∑ i : Fin 4, (su2Coord (∑ p ∈ s_inc, (c p : ℂ) • (stapleOfPlaquette X e p).1) i) ^ 2
    have hK_eq : K_norm = fun X => ∑ i : Fin 4, (∑ p ∈ s_inc, gp p i X) ^ 2 := by
      funext X; dsimp only [K_norm, gp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [su2Coord_finsetSum]
    have hK_c : Continuous K_norm := by
      rw [hK_eq]
      exact continuous_finsetSum Finset.univ fun i _ =>
        (continuous_finsetSum s_inc fun p hp => hgp_c i p hp).pow 2
    have hpt_K : ∀ U : GaugeConfig 2 L,
        ((3 * (4 + 12 * β)) / ((4 + 6 * β) * (3 + 12 * β))) * (∑ p ∈ s_inc, (c p) ^ 2) ≤
          blockHeatBath 2 β (s_inc.biUnion B_opp) K_norm U := by
      intro U
      have h1 : ((3 * (4 + 12 * β)) / ((4 + 6 * β) * (3 + 12 * β))) * (∑ p ∈ s_inc, (c p) ^ 2) ≤
          ∑ i : Fin 4, ∑ p ∈ s_inc, blockHeatBath 2 β (B_opp p)
            (fun X => (gp p i X - blockHeatBath 2 β (B_opp p) (gp p i) X) ^ 2) U := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_le_sum fun p hp => hopp_var p hp U
      have h2 : (∑ i : Fin 4, ∑ p ∈ s_inc, blockHeatBath 2 β (B_opp p)
            (fun X => (gp p i X - blockHeatBath 2 β (B_opp p) (gp p i) X) ^ 2) U) ≤
          ∑ i : Fin 4, blockHeatBath 2 β (s_inc.biUnion B_opp)
            (fun X => (∑ p ∈ s_inc, gp p i X) ^ 2) U :=
        Finset.sum_le_sum fun i _ =>
          blockHeatBath_biUnion_sq_sum_ge_condVar 2 β s_inc B_opp (fun p => gp p i)
            hsep_opp (hgp_c i)
            (fun p₁ hp₁ p₂ hp₂ hne => hgp_indep i p₁ hp₁ p₂ hp₂ hne.symm) U
      have h3 : (∑ i : Fin 4, blockHeatBath 2 β (s_inc.biUnion B_opp)
            (fun X => (∑ p ∈ s_inc, gp p i X) ^ 2) U) =
          blockHeatBath 2 β (s_inc.biUnion B_opp) K_norm U := by
        rw [hK_eq, Fin.sum_univ_four]
        have hc_i (i : Fin 4) : Continuous (fun X : GaugeConfig 2 L => (∑ p ∈ s_inc, gp p i X) ^ 2) :=
          (continuous_finsetSum s_inc fun p hp => hgp_c i p hp).pow 2
        have hfn : (fun X : GaugeConfig 2 L => ∑ i : Fin 4, (∑ p ∈ s_inc, gp p i X) ^ 2) =
            fun X => (((∑ p ∈ s_inc, gp p 0 X) ^ 2 + (∑ p ∈ s_inc, gp p 1 X) ^ 2) +
              (∑ p ∈ s_inc, gp p 2 X) ^ 2) + (∑ p ∈ s_inc, gp p 3 X) ^ 2 := by
          funext X; rw [Fin.sum_univ_four]
        have ha3 := blockHeatBath_add 2 β (s_inc.biUnion B_opp)
          (F := fun X => ((∑ p ∈ s_inc, gp p 0 X) ^ 2 + (∑ p ∈ s_inc, gp p 1 X) ^ 2) +
            (∑ p ∈ s_inc, gp p 2 X) ^ 2)
          (G := fun X => (∑ p ∈ s_inc, gp p 3 X) ^ 2)
          (((hc_i 0).add (hc_i 1)).add (hc_i 2)) (hc_i 3) U
        have ha2 := blockHeatBath_add 2 β (s_inc.biUnion B_opp)
          (F := fun X => (∑ p ∈ s_inc, gp p 0 X) ^ 2 + (∑ p ∈ s_inc, gp p 1 X) ^ 2)
          (G := fun X => (∑ p ∈ s_inc, gp p 2 X) ^ 2)
          ((hc_i 0).add (hc_i 1)) (hc_i 2) U
        have ha1 := blockHeatBath_add 2 β (s_inc.biUnion B_opp)
          (F := fun X => (∑ p ∈ s_inc, gp p 0 X) ^ 2)
          (G := fun X => (∑ p ∈ s_inc, gp p 1 X) ^ 2)
          (hc_i 0) (hc_i 1) U
        rw [hfn, ha3, ha2, ha1]
      exact le_trans h1 (h3 ▸ h2)
    have hint_BK : Integrable (blockHeatBath 2 β (s_inc.biUnion B_opp) K_norm) μ :=
      (continuous_blockHeatBath 2 β _ hK_c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono := integral_mono (integrable_const _) hint_BK hpt_K
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul] at hmono
    rwa [integral_wilsonMeasure_blockHeatBath 2 β (s_inc.biUnion B_opp) hK_c] at hmono
  -- Step 3: Assemble over all `e ∈ S_star` via `wilsonMeasure_var_decomp_blockHeatBath` +
  -- `blockHeatBath_biUnion_condVar_sum`!
  have hdecomp := wilsonMeasure_var_decomp_blockHeatBath 2 β S_star hF_c
  dsimp only at hdecomp
  have hnonneg_outer : 0 ≤ ∫ U, (blockHeatBath 2 β S_star F U -
      ∫ V, blockHeatBath 2 β S_star F V ∂μ) ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hcond_eq : ∀ U : GaugeConfig 2 L,
      blockHeatBath 2 β S_star (fun X => (F X - blockHeatBath 2 β S_star F X) ^ 2) U =
        ∑ e ∈ S_star, blockHeatBath 2 β {e}
          (fun X => (fe e X - blockHeatBath 2 β {e} (fe e) X) ^ 2) U := by
    intro U
    have h := blockHeatBath_biUnion_condVar_sum 2 β S_star (fun e => ({e} : Finset (Link4D L)))
      fe hsep_star (fun e _ => hfe_c e)
      (fun e₁ he₁ e₂ he₂ hne => hfe_indep e₁ he₁ e₂ he₂ hne.symm) U
    rw [hbiU_star] at h
    simpa only [hF_eq] using h
  have hi_star_e (e : Link4D L) : Integrable
      (fun U => blockHeatBath 2 β {e}
        (fun X => (fe e X - blockHeatBath 2 β {e} (fe e) X) ^ 2) U) μ :=
    (continuous_blockHeatBath 2 β {e}
      (((hfe_c e).sub (continuous_blockHeatBath 2 β {e} (hfe_c e))).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_K_e (e : Link4D L) : Integrable
      (fun U => (3 / ((4 + 6 * β) * (3 + 12 * β))) *
        (∑ i : Fin 4,
          (su2Coord (∑ p ∈ incidentPlaquettes e,
            (c p : ℂ) • (stapleOfPlaquette U e p).1) i) ^ 2)) μ := by
    have hsum_c : Continuous (fun U : GaugeConfig 2 L =>
        ∑ p ∈ incidentPlaquettes e, (c p : ℂ) • (stapleOfPlaquette U e p).1) := by
      refine continuous_finsetSum (incidentPlaquettes e) fun p hp => ?_
      obtain ⟨_, A, B, hAc, hBc, _, hst⟩ := stapleOfPlaquette_decomp_oppLink hge2 e hp
      have hce : Continuous (fun X : GaugeConfig 2 L => X (oppLink e p)) := by
        change Continuous (fun X : Link4D L → SUN 2 => X (oppLink e p))
        exact continuous_apply _
      have heq : (fun U : GaugeConfig 2 L => (c p : ℂ) • (stapleOfPlaquette U e p).1) =
          fun U => (c p : ℂ) • (A U * (U (oppLink e p))⁻¹ * B U).1 := by
        funext U; rw [hst U]
      rw [heq]
      exact (continuous_subtype_val.comp ((hAc.mul hce.inv).mul hBc)).const_smul (c p : ℂ)
    have hentry (r k : Fin 2) : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M r k) := by
      change Continuous (fun M : Fin 2 → Fin 2 → ℂ => M r k)
      exact (continuous_apply k).comp (continuous_apply r)
    have hcoord_M (i : Fin 4) : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => su2Coord M i) := by
      fin_cases i
      · change Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => su2Coord M 0)
        have htr : (fun M : Matrix (Fin 2) (Fin 2) ℂ => su2Coord M 0) =
            fun M => ((M 0 0).re + (M 1 1).re) / 2 := by
          funext M; simp [su2Coord, Matrix.trace, Fin.sum_univ_two]
        rw [htr]
        exact ((Complex.continuous_re.comp (hentry 0 0)).add
          (Complex.continuous_re.comp (hentry 1 1))).div_const 2
      · change Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => su2Coord M 1)
        have hmul : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => su2Gen 0 * M) :=
          continuous_matrix fun r k => by
            simp only [Matrix.mul_apply, Fin.sum_univ_two]
            exact (continuous_const.mul (hentry 0 k)).add (continuous_const.mul (hentry 1 k))
        have htr : (fun M : Matrix (Fin 2) (Fin 2) ℂ => su2Coord M 1) =
            fun M => ((su2Gen 0 * M) 0 0).re + ((su2Gen 0 * M) 1 1).re := by
          funext M; simp [su2Coord, Matrix.trace, Fin.sum_univ_two]
        rw [htr]
        exact (Complex.continuous_re.comp ((hentry 0 0).comp hmul)).add
          (Complex.continuous_re.comp ((hentry 1 1).comp hmul))
      · change Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => su2Coord M 2)
        have hmul : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => su2Gen 1 * M) :=
          continuous_matrix fun r k => by
            simp only [Matrix.mul_apply, Fin.sum_univ_two]
            exact (continuous_const.mul (hentry 0 k)).add (continuous_const.mul (hentry 1 k))
        have htr : (fun M : Matrix (Fin 2) (Fin 2) ℂ => su2Coord M 2) =
            fun M => ((su2Gen 1 * M) 0 0).re + ((su2Gen 1 * M) 1 1).re := by
          funext M; simp [su2Coord, Matrix.trace, Fin.sum_univ_two]
        rw [htr]
        exact (Complex.continuous_re.comp ((hentry 0 0).comp hmul)).add
          (Complex.continuous_re.comp ((hentry 1 1).comp hmul))
      · change Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => su2Coord M 3)
        have hmul : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => su2Gen 2 * M) :=
          continuous_matrix fun r k => by
            simp only [Matrix.mul_apply, Fin.sum_univ_two]
            exact (continuous_const.mul (hentry 0 k)).add (continuous_const.mul (hentry 1 k))
        have htr : (fun M : Matrix (Fin 2) (Fin 2) ℂ => su2Coord M 3) =
            fun M => ((su2Gen 2 * M) 0 0).re + ((su2Gen 2 * M) 1 1).re := by
          funext M; simp [su2Coord, Matrix.trace, Fin.sum_univ_two]
        rw [htr]
        exact (Complex.continuous_re.comp ((hentry 0 0).comp hmul)).add
          (Complex.continuous_re.comp ((hentry 1 1).comp hmul))
    exact (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      ((hcoord_M i).comp hsum_c).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_int : (∫ U, blockHeatBath 2 β S_star
        (fun X => (F X - blockHeatBath 2 β S_star F X) ^ 2) U ∂μ) =
      ∑ e ∈ S_star, ∫ U, blockHeatBath 2 β {e}
        (fun X => (fe e X - blockHeatBath 2 β {e} (fe e) X) ^ 2) U ∂μ := by
    simp_rw [hcond_eq]
    exact integral_finsetSum S_star fun e _ => hi_star_e e
  have htotal : ((9 * (4 + 12 * β)) / ((4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2)) *
        (∑ p : Plaquette4D L, (c p) ^ 2) ≤
      ∑ e ∈ S_star, ∫ U, blockHeatBath 2 β {e}
        (fun X => (fe e X - blockHeatBath 2 β {e} (fe e) X) ^ 2) U ∂μ := by
    rw [sum_plaquettes_eq_sum_parityStarLinks hEven hge2 (fun p => (c p) ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have h1 := integral_mono (hi_K_e e) (hi_star_e e) (hstep1 e)
    rw [integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hstep2 e)
      (div_nonneg (by norm_num) (mul_pos (by linarith) (by linarith)).le :
        0 ≤ 3 / ((4 + 6 * β) * (3 + 12 * β)))
    have hrat : (3 / ((4 + 6 * β) * (3 + 12 * β))) *
        (((3 * (4 + 12 * β)) / ((4 + 6 * β) * (3 + 12 * β))) *
          (∑ p ∈ incidentPlaquettes e, (c p) ^ 2)) =
        ((9 * (4 + 12 * β)) / ((4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2)) *
          (∑ p ∈ incidentPlaquettes e, (c p) ^ 2) := by
      field_simp [show (4 + 6 * β) ≠ 0 by linarith, show (3 + 12 * β) ≠ 0 by linarith]; ring
    linarith
  linarith

/-- **Unconditional Polynomial Specific-Heat / Action-Variance Floor on `wilsonMeasure 2 L β`**:
On every even 4D periodic torus (`∀ μ, Even (L μ)` and `∀ μ, 4 ≤ L μ`) and every `β ≥ 0`,
`54 * |Site4D L| * (4 + 12 β) / ((4 + 6 β)² (3 + 12 β)²) ≤ Var_{wilsonMeasure 2 L β}(wilsonAction 1)`. -/
theorem su2_wilsonMeasure_action_var_ge_poly {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hEven : ∀ μ, Even (L μ)) (hge4 : ∀ μ, 4 ≤ L μ) {β : ℝ} (hβ : 0 ≤ β) :
    let μ := wilsonMeasure 2 L β
    let s_mean := ∫ V, wilsonAction 1 V ∂μ
    (54 * (Fintype.card (Site4D L) : ℝ) * (4 + 12 * β)) /
        ((4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2) ≤
      ∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ := by
  intro μ s_mean
  have hall := (su2_wilsonMeasure_allMode_plaquette_var_ge hEven hge4 hβ (fun _ => (1 : ℝ)) 0).1
  dsimp only at hall
  have hU_pt : ∀ U : GaugeConfig 2 L,
      (∑ p : Plaquette4D L, (1 : ℝ) * su2HalfReTr (plaquetteHolonomy U p)) =
        totalPlaquetteTrace U := by
    intro U; unfold totalPlaquetteTrace; simp
  simp_rw [hU_pt] at hall
  have hones : (∑ _p : Plaquette4D L, (1 : ℝ) ^ 2) = 6 * (Fintype.card (Site4D L) : ℝ) := by
    simp [card_plaquette4D_eq_six_mul_site4D, Nat.cast_mul]
  rw [hones] at hall
  let u_mean := ∫ V, totalPlaquetteTrace V ∂μ
  have hvar_eq : (∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ) =
      ∫ U, (totalPlaquetteTrace U - u_mean) ^ 2 ∂μ := by
    have hs_eq : s_mean = (Fintype.card (Plaquette4D L) : ℝ) - u_mean := by
      dsimp only [s_mean, u_mean]
      have hpt : (fun V : GaugeConfig 2 L => wilsonAction 1 V) =
          fun V => (Fintype.card (Plaquette4D L) : ℝ) - totalPlaquetteTrace V :=
        funext wilsonAction_one_eq_card_sub_totalPlaquetteTrace
      rw [hpt, integral_sub (integrable_const _)
        (continuous_totalPlaquetteTrace.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp [Measure.real, measure_univ]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [wilsonAction_one_eq_card_sub_totalPlaquetteTrace, hs_eq]
    ring
  rw [hvar_eq]
  dsimp only [u_mean, μ]
  linarith [show ((9 * (4 + 12 * β)) / ((4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2)) *
      (6 * (Fintype.card (Site4D L) : ℝ)) =
    (54 * (Fintype.card (Site4D L) : ℝ) * (4 + 12 * β)) /
      ((4 + 6 * β) ^ 2 * (3 + 12 * β) ^ 2) by ring]

end ParityStarCoverAndAllModeFloor

/-! ## Section 4: Differential Dyson–Schwinger Curvature Identities & Shape-2 vs Shape-4 Multiplicity Dichotomy -/

section DifferentialDysonSchwingerAndMultiplicity

private theorem hasDerivAt_weighted_boltzmann_integral {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] {F : GaugeConfig N L → ℝ} (hF : Continuous F) (β : ℝ) :
    HasDerivAt
      (fun b : ℝ => ∫ U : GaugeConfig N L, F U * boltzmannWeight b U ∂(configHaar N L))
      (∫ U : GaugeConfig N L,
        (F U * (-wilsonAction 1 U)) * boltzmannWeight β U ∂(configHaar N L)) β := by
  let G : ℝ → GaugeConfig N L → ℝ := fun b U => F U * boltzmannWeight b U
  let G' : ℝ → GaugeConfig N L → ℝ :=
    fun b U => (F U * (-wilsonAction 1 U)) * boltzmannWeight b U
  have hS1_c : Continuous (fun U : GaugeConfig N L => wilsonAction 1 U) :=
    continuous_wilsonAction 1
  have hbw_eq : ∀ (b : ℝ) (U : GaugeConfig N L),
      boltzmannWeight b U = Real.exp (-b * wilsonAction 1 U) := by
    intro b U
    unfold boltzmannWeight wilsonAction
    simp [one_mul]
  have hG_c : ∀ b : ℝ, Continuous (G b) := fun b => hF.mul (continuous_boltzmannWeight b)
  have hG'_joint : Continuous (fun p : ℝ × GaugeConfig N L => G' p.1 p.2) := by
    have hbw_j : Continuous (fun p : ℝ × GaugeConfig N L => boltzmannWeight p.1 p.2) := by
      have heq : (fun p : ℝ × GaugeConfig N L => boltzmannWeight p.1 p.2) =
          fun p => Real.exp (-p.1 * wilsonAction 1 p.2) := by
        funext p; exact hbw_eq p.1 p.2
      rw [heq]
      exact Real.continuous_exp.comp ((continuous_fst.neg).mul (hS1_c.comp continuous_snd))
    exact (((hF.comp continuous_snd).mul (hS1_c.comp continuous_snd).neg).mul hbw_j)
  have hDG : ∀ (U : GaugeConfig N L) (b : ℝ), HasDerivAt (fun s => G s U) (G' b U) b := by
    intro U b
    have hlin : HasDerivAt (fun s : ℝ => -s * wilsonAction 1 U) (-wilsonAction 1 U) b := by
      simpa using ((hasDerivAt_id b).neg).mul_const (wilsonAction 1 U)
    have hexp : HasDerivAt (fun s : ℝ => boltzmannWeight s U)
        (boltzmannWeight b U * (-wilsonAction 1 U)) b := by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s * wilsonAction 1 U))
          (Real.exp (-b * wilsonAction 1 U) * (-wilsonAction 1 U)) b := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_exp (-b * wilsonAction 1 U)).comp b hlin
      simpa only [← hbw_eq] using h1
    have hmul := hexp.const_mul (F U)
    convert hmul using 1
    dsimp only [G']; ring
  have hCpt := (isCompact_closedBall β 1).prod
    (isCompact_univ : IsCompact (Set.univ : Set (GaugeConfig N L)))
  obtain ⟨C, hC⟩ := hCpt.exists_bound_of_continuousOn hG'_joint.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := configHaar N L) (F := G) (F' := G') (s := Metric.ball β 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds β zero_lt_one)
    (Eventually.of_forall fun b => (hG_c b).aestronglyMeasurable)
    ((hG_c β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hG'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun U b hb => hC (b, U) ⟨Metric.ball_subset_closedBall hb, mem_univ U⟩)
    (integrable_const C)
    (Eventually.of_forall fun U b _ => hDG U b)).2

/-- Exact `β`-derivative of any continuous Wilson expectation on `wilsonMeasure N L β`:
`d/dβ (∫ F ∂μ_β) = -Cov_{μ_β}(wilsonAction 1, F)`. -/
theorem hasDerivAt_wilsonMeasure_integral (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (β : ℝ) :
    let μ := wilsonMeasure N L β
    let s_mean := ∫ V, wilsonAction 1 V ∂μ
    HasDerivAt (fun b : ℝ => ∫ U, F U ∂(wilsonMeasure N L b))
      (-(∫ U, (wilsonAction 1 U - s_mean) * F U ∂μ)) β := by
  intro μ s_mean
  have hnum := hasDerivAt_weighted_boltzmann_integral hF β
  have hden0 := hasDerivAt_weighted_boltzmann_integral
    (F := fun _ : GaugeConfig N L => (1 : ℝ)) continuous_const β
  have hden : HasDerivAt (partitionFunction N L)
      (∫ U : GaugeConfig N L, (-wilsonAction 1 U) * boltzmannWeight β U ∂(configHaar N L)) β := by
    simp only [one_mul] at hden0
    exact hden0
  have hZ_ne : partitionFunction N L β ≠ 0 := (partitionFunction_pos N L β).ne'
  have hdiv := hnum.div hden hZ_ne
  change HasDerivAt (fun b : ℝ =>
    (∫ U : GaugeConfig N L, F U * boltzmannWeight b U ∂(configHaar N L)) /
      partitionFunction N L b) _ β at hdiv
  have hfn_eq : (fun b : ℝ =>
      (∫ U : GaugeConfig N L, F U * boltzmannWeight b U ∂(configHaar N L)) /
        partitionFunction N L b) =
      fun b : ℝ => ∫ U, F U ∂(wilsonMeasure N L b) := by
    funext b
    rw [integral_wilsonMeasure]
    rfl
  rw [hfn_eq] at hdiv
  convert hdiv using 1
  -- Express the quotient-rule derivative in terms of `wilsonMeasure N L β`:
  have hE_F : (∫ U : GaugeConfig N L, F U * boltzmannWeight β U ∂(configHaar N L)) =
      (∫ U, F U ∂μ) * partitionFunction N L β := by
    dsimp only [μ]
    rw [integral_wilsonMeasure, wilsonExpectation, div_mul_cancel₀ _ hZ_ne]
  have hE_S : (∫ U : GaugeConfig N L, (-wilsonAction 1 U) * boltzmannWeight β U ∂(configHaar N L)) =
      (-s_mean) * partitionFunction N L β := by
    dsimp only [s_mean, μ]
    rw [integral_wilsonMeasure, wilsonExpectation]
    have hneg : (∫ U : GaugeConfig N L, (-wilsonAction 1 U) * boltzmannWeight β U ∂(configHaar N L)) =
        -(∫ U : GaugeConfig N L, wilsonAction 1 U * boltzmannWeight β U ∂(configHaar N L)) := by
      have hp : (fun U : GaugeConfig N L => (-wilsonAction 1 U) * boltzmannWeight β U) =
          fun U => -(wilsonAction 1 U * boltzmannWeight β U) := by funext U; ring
      rw [hp, integral_neg]
    rw [hneg]
    field_simp [hZ_ne]
  have hE_FS : (∫ U : GaugeConfig N L,
      (F U * (-wilsonAction 1 U)) * boltzmannWeight β U ∂(configHaar N L)) =
      (-(∫ U, (wilsonAction 1 U * F U) ∂μ)) * partitionFunction N L β := by
    dsimp only [μ]
    rw [integral_wilsonMeasure, wilsonExpectation]
    have hneg : (∫ U : GaugeConfig N L,
        (F U * (-wilsonAction 1 U)) * boltzmannWeight β U ∂(configHaar N L)) =
        -(∫ U : GaugeConfig N L,
          (wilsonAction 1 U * F U) * boltzmannWeight β U ∂(configHaar N L)) := by
      have hp : (fun U : GaugeConfig N L => (F U * (-wilsonAction 1 U)) * boltzmannWeight β U) =
          fun U => -((wilsonAction 1 U * F U) * boltzmannWeight β U) := by funext U; ring
      rw [hp, integral_neg]
    rw [hneg]
    field_simp [hZ_ne]
  have hcov_split : (∫ U, (wilsonAction 1 U - s_mean) * F U ∂μ) =
      (∫ U, (wilsonAction 1 U * F U) ∂μ) - s_mean * (∫ U, F U ∂μ) := by
    have hi_SF : Integrable (fun U => wilsonAction 1 U * F U) μ :=
      ((continuous_wilsonAction 1).mul hF).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_F : Integrable F μ :=
      hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hp : (fun U => (wilsonAction 1 U - s_mean) * F U) =
        fun U => wilsonAction 1 U * F U - s_mean * F U := by funext U; ring
    rw [hp, integral_sub hi_SF (hi_F.const_mul s_mean), integral_const_mul]
  rw [hcov_split, hE_FS, hE_F, hE_S]
  field_simp [hZ_ne]
  ring

/-- `SU(2)` expectation `β`-derivative formula:
`d/dβ (∫ F ∂(wilsonMeasure 2 L β)) = Cov_{wilsonMeasure 2 L β}(totalPlaquetteTrace, F)`. -/
theorem su2_hasDerivAt_wilsonMeasure_integral {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig 2 L → ℝ} (hF : Continuous F) (β : ℝ) :
    let μ := wilsonMeasure 2 L β
    let u_mean := ∫ V, totalPlaquetteTrace V ∂μ
    HasDerivAt (fun b : ℝ => ∫ U, F U ∂(wilsonMeasure 2 L b))
      (∫ U, (totalPlaquetteTrace U - u_mean) * F U ∂μ) β := by
  intro μ u_mean
  have hd := hasDerivAt_wilsonMeasure_integral 2 hF β
  dsimp only at hd
  convert hd using 1
  set s_mean := ∫ V, wilsonAction 1 V ∂μ
  have hs_eq : s_mean = (Fintype.card (Plaquette4D L) : ℝ) - u_mean := by
    dsimp only [s_mean, u_mean]
    have hpt : (fun V : GaugeConfig 2 L => wilsonAction 1 V) =
        fun V => (Fintype.card (Plaquette4D L) : ℝ) - totalPlaquetteTrace V :=
      funext wilsonAction_one_eq_card_sub_totalPlaquetteTrace
    rw [hpt, integral_sub (integrable_const _)
      (continuous_totalPlaquetteTrace.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    simp [Measure.real, measure_univ]
  have hneg : (∫ U, (wilsonAction 1 U - s_mean) * F U ∂μ) =
      -(∫ U, (totalPlaquetteTrace U - u_mean) * F U ∂μ) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [wilsonAction_one_eq_card_sub_totalPlaquetteTrace, hs_eq]
    ring
  rw [hneg, neg_neg]

/-- **Differential Dyson–Schwinger Color-Force Identity**:
`d/dβ E_β[totalForceSq] = Cov_β(totalPlaquetteTrace, totalForceSq)`. -/
theorem su2_wilsonMeasure_hasDerivAt_totalForceSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) :
    let μ := wilsonMeasure 2 L β
    let u_mean := ∫ V, totalPlaquetteTrace V ∂μ
    HasDerivAt (fun b : ℝ => ∫ U, totalForceSq U ∂(wilsonMeasure 2 L b))
      (∫ U, (totalPlaquetteTrace U - u_mean) * totalForceSq U ∂μ) β :=
  su2_hasDerivAt_wilsonMeasure_integral (L := L) continuous_totalForceSq β

/-- **Differential Dyson–Schwinger Chordal Action-Ratio Identity (`β ≠ 0`)**:
On every 4D periodic torus (`∀ μ, 2 ≤ L μ`) and every `β ≠ 0`,
`12 * β * d/dβ (E_β[U_tot] / β) = β * Cov_β(U_tot, totalForceSq) = β² * d/dβ E_β[totalForceSq]`,
establishing that `β * Cov_β(U_tot, totalForceSq) ≤ 0` holds if and only if the chordal plaquette
slope `β ↦ E_β[U_tot] / β` is locally nonincreasing. -/
theorem su2_wilsonMeasure_hasDerivAt_utot_div_beta {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : β ≠ 0) :
    let μ := wilsonMeasure 2 L β
    let u_mean := ∫ V, totalPlaquetteTrace V ∂μ
    HasDerivAt
      (fun b : ℝ => (∫ U, totalPlaquetteTrace U ∂(wilsonMeasure 2 L b)) / b)
      ((1 / 12 : ℝ) * (∫ U, (totalPlaquetteTrace U - u_mean) * totalForceSq U ∂μ)) β := by
  intro μ u_mean
  have hdu := (su2_hasDerivAt_wilsonMeasure_integral (L := L) continuous_totalPlaquetteTrace β).div
    (hasDerivAt_id β) hβ
  change HasDerivAt
    (fun b : ℝ => (∫ U, totalPlaquetteTrace U ∂(wilsonMeasure 2 L b)) / b) _ β at hdu
  convert hdu using 1
  -- Use `su2_wilsonMeasure_dysonSchwinger_global` (`12 * u_mean = β * E[D]`) and
  -- `su2_wilsonMeasure_dysonSchwinger_variance` (`12 * Var(U_tot) = E[D] + β * Cov(U_tot, D)`)!
  have hds1 := su2_wilsonMeasure_dysonSchwinger_global hge2 β
  have hds2 := su2_wilsonMeasure_dysonSchwinger_variance hge2 β
  dsimp only at hds2
  set s_mean := ∫ V, wilsonAction 1 V ∂μ
  have hvar_eq : (∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ) =
      ∫ U, (totalPlaquetteTrace U - u_mean) * totalPlaquetteTrace U ∂μ := by
    have hs_eq : s_mean = (Fintype.card (Plaquette4D L) : ℝ) - u_mean := by
      dsimp only [s_mean, u_mean]
      have hpt : (fun V : GaugeConfig 2 L => wilsonAction 1 V) =
          fun V => (Fintype.card (Plaquette4D L) : ℝ) - totalPlaquetteTrace V :=
        funext wilsonAction_one_eq_card_sub_totalPlaquetteTrace
      rw [hpt, integral_sub (integrable_const _)
        ((continuous_totalPlaquetteTrace (L := L)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp [Measure.real, measure_univ]
    have hcov_u : (∫ U, (totalPlaquetteTrace U - u_mean) ^ 2 ∂μ) =
        ∫ U, (totalPlaquetteTrace U - u_mean) * totalPlaquetteTrace U ∂μ := by
      have hi1 : Integrable (fun U : GaugeConfig 2 L =>
          (totalPlaquetteTrace U - u_mean) * totalPlaquetteTrace U) μ :=
        (((continuous_totalPlaquetteTrace (L := L)).sub continuous_const).mul
          (continuous_totalPlaquetteTrace (L := L))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun U : GaugeConfig 2 L =>
          (totalPlaquetteTrace U - u_mean) * u_mean) μ :=
        (((continuous_totalPlaquetteTrace (L := L)).sub continuous_const).mul
          continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hp : (fun U : GaugeConfig 2 L => (totalPlaquetteTrace U - u_mean) ^ 2) =
          fun U => (totalPlaquetteTrace U - u_mean) * totalPlaquetteTrace U -
            (totalPlaquetteTrace U - u_mean) * u_mean := by funext U; ring
      rw [hp, integral_sub hi1 hi2]
      have hzero : (∫ U, (totalPlaquetteTrace U - u_mean) * u_mean ∂μ) = 0 := by
        have hm : (fun U : GaugeConfig 2 L => (totalPlaquetteTrace U - u_mean) * u_mean) =
            fun U => u_mean * (totalPlaquetteTrace U - u_mean) := by funext U; ring
        rw [hm, integral_const_mul, integral_sub
          ((continuous_totalPlaquetteTrace (L := L)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const u_mean)]
        simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
          one_mul]
        change u_mean * (u_mean - u_mean) = 0
        ring
      linarith
    rw [← hcov_u]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [wilsonAction_one_eq_card_sub_totalPlaquetteTrace, hs_eq]
    ring
  rw [hvar_eq] at hds2
  change (1 / 12 : ℝ) * (∫ U, (totalPlaquetteTrace U - u_mean) * totalForceSq U ∂μ) =
    ((∫ U, (totalPlaquetteTrace U - u_mean) * totalPlaquetteTrace U ∂μ) * β - u_mean * 1) / β ^ 2
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  rw [eq_div_iff hβ2]
  dsimp only [μ, u_mean] at hds1 hds2 ⊢
  linear_combination -(1 / 12 : ℝ) * β * hds2 + (1 / 12 : ℝ) * hds1

/-- **Multiplicity-Free Shape-4 to Shape-2 Doubling-Defect Derivative Bound**:
Under uniform relative gap-slope regularity `|Δ'_k| ≤ B_max Δ_k` and shape-4 excited sum
`∑_{k ∈ S} exp(-L Δ_k) ≤ d`, the exact logarithmic doubling-defect derivative on the doubled-period
torus `(2 L) × (4 L)³` satisfies `|A'_{2 L}| ≤ (4 / 3) * B_max * d`, independent of `|S|` and `L`. -/
theorem shapeFour_to_shapeTwo_abs_deriv_le_of_relSlope {ι : Type*} (S : Finset ι)
    (Δ Δ' : ι → ℝ) {L B_max d : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B_max)
    (hΔ : ∀ k ∈ S, 0 ≤ Δ k)
    (hslope : ∀ k ∈ S, |Δ' k| ≤ B_max * Δ k)
    (hsum_L : (∑ k ∈ S, Real.exp (-L * Δ k)) ≤ d) :
    |-(∑ k ∈ S, (2 * L * Δ' k) * Real.exp (-2 * L * Δ k)) /
        (1 + ∑ k ∈ S, Real.exp (-2 * L * Δ k)) +
      (∑ k ∈ S, (2 * L * Δ' k) * Real.exp (-4 * L * Δ k)) /
        (1 + ∑ k ∈ S, Real.exp (-4 * L * Δ k))| ≤ (4 / 3 : ℝ) * B_max * d := by
  have hd_nn : 0 ≤ d := le_trans (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hsum_L
  -- Elementary scalar bound `2 x ≤ exp x` for all `x ≥ 0` via `(1 + x/2)² ≤ (exp(x/2))² = exp x`:
  have h2x_le_exp : ∀ x : ℝ, 0 ≤ x → 2 * x ≤ Real.exp x := by
    intro x hx
    have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by
      linarith [Real.add_one_le_exp (x / 2)]
    have hsq : (1 + x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    have hexp2 : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hexp2] at hsq
    nlinarith [sq_nonneg (x / 2 - 1)]
  have hden2 : 1 ≤ 1 + ∑ k ∈ S, Real.exp (-2 * L * Δ k) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hden4 : 1 ≤ 1 + ∑ k ∈ S, Real.exp (-4 * L * Δ k) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hterm1 : |-(∑ k ∈ S, (2 * L * Δ' k) * Real.exp (-2 * L * Δ k)) /
        (1 + ∑ k ∈ S, Real.exp (-2 * L * Δ k))| ≤ B_max * d := by
    rw [abs_div, abs_neg, abs_of_pos (lt_of_lt_of_le zero_lt_one hden2),
      div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden2)]
    calc
      |∑ k ∈ S, (2 * L * Δ' k) * Real.exp (-2 * L * Δ k)|
          ≤ ∑ k ∈ S, |(2 * L * Δ' k) * Real.exp (-2 * L * Δ k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ S, B_max * Real.exp (-L * Δ k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * L),
            abs_of_pos (Real.exp_pos _)]
          have hx_nn : 0 ≤ L * Δ k := mul_nonneg hL (hΔ k hk)
          have h2x := h2x_le_exp (L * Δ k) hx_nn
          have h2xe : (2 * (L * Δ k)) * Real.exp (-2 * L * Δ k) ≤ Real.exp (-L * Δ k) := by
            have hmul := mul_le_mul_of_nonneg_right h2x (Real.exp_pos (-2 * L * Δ k)).le
            have hexp_eq : Real.exp (L * Δ k) * Real.exp (-2 * L * Δ k) = Real.exp (-L * Δ k) := by
              rw [← Real.exp_add]; ring_nf
            rwa [hexp_eq] at hmul
          have hsl := mul_le_mul_of_nonneg_left (hslope k hk) (by positivity : (0 : ℝ) ≤ 2 * L)
          have hsl2 := mul_le_mul_of_nonneg_right hsl (Real.exp_pos (-2 * L * Δ k)).le
          calc
            2 * L * |Δ' k| * Real.exp (-2 * L * Δ k)
                ≤ (2 * L * (B_max * Δ k)) * Real.exp (-2 * L * Δ k) := hsl2
            _ = B_max * ((2 * (L * Δ k)) * Real.exp (-2 * L * Δ k)) := by ring
            _ ≤ B_max * Real.exp (-L * Δ k) := mul_le_mul_of_nonneg_left h2xe hB
      _ = B_max * ∑ k ∈ S, Real.exp (-L * Δ k) := by rw [← Finset.mul_sum]
      _ ≤ B_max * d := mul_le_mul_of_nonneg_left hsum_L hB
      _ ≤ B_max * d * (1 + ∑ k ∈ S, Real.exp (-2 * L * Δ k)) :=
          le_mul_of_one_le_right (mul_nonneg hB hd_nn) hden2
  have hterm2 : |(∑ k ∈ S, (2 * L * Δ' k) * Real.exp (-4 * L * Δ k)) /
        (1 + ∑ k ∈ S, Real.exp (-4 * L * Δ k))| ≤ (1 / 3 : ℝ) * B_max * d := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden4),
      div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden4)]
    calc
      |∑ k ∈ S, (2 * L * Δ' k) * Real.exp (-4 * L * Δ k)|
          ≤ ∑ k ∈ S, |(2 * L * Δ' k) * Real.exp (-4 * L * Δ k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ S, ((1 / 3 : ℝ) * B_max) * Real.exp (-L * Δ k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * L),
            abs_of_pos (Real.exp_pos _)]
          have hx3_nn : 0 ≤ 3 * (L * Δ k) := by positivity [mul_nonneg hL (hΔ k hk)]
          have h6x := h2x_le_exp (3 * (L * Δ k)) hx3_nn
          have h2xe3 : (2 * (L * Δ k)) * Real.exp (-4 * L * Δ k) ≤
              (1 / 3 : ℝ) * Real.exp (-L * Δ k) := by
            have hmul := mul_le_mul_of_nonneg_right h6x (Real.exp_pos (-4 * L * Δ k)).le
            have hexp_eq : Real.exp (3 * (L * Δ k)) * Real.exp (-4 * L * Δ k) =
                Real.exp (-L * Δ k) := by
              rw [← Real.exp_add]; ring_nf
            rw [hexp_eq] at hmul
            linarith
          have hsl := mul_le_mul_of_nonneg_left (hslope k hk) (by positivity : (0 : ℝ) ≤ 2 * L)
          have hsl2 := mul_le_mul_of_nonneg_right hsl (Real.exp_pos (-4 * L * Δ k)).le
          calc
            2 * L * |Δ' k| * Real.exp (-4 * L * Δ k)
                ≤ (2 * L * (B_max * Δ k)) * Real.exp (-4 * L * Δ k) := hsl2
            _ = B_max * ((2 * (L * Δ k)) * Real.exp (-4 * L * Δ k)) := by ring
            _ ≤ B_max * ((1 / 3 : ℝ) * Real.exp (-L * Δ k)) := mul_le_mul_of_nonneg_left h2xe3 hB
            _ = ((1 / 3 : ℝ) * B_max) * Real.exp (-L * Δ k) := by ring
      _ = ((1 / 3 : ℝ) * B_max) * ∑ k ∈ S, Real.exp (-L * Δ k) := by rw [← Finset.mul_sum]
      _ ≤ ((1 / 3 : ℝ) * B_max) * d := mul_le_mul_of_nonneg_left hsum_L (by positivity)
      _ ≤ (1 / 3 : ℝ) * B_max * d * (1 + ∑ k ∈ S, Real.exp (-4 * L * Δ k)) := by
          have hnn : 0 ≤ (1 / 3 : ℝ) * B_max * d := by positivity
          simpa only [mul_assoc] using le_mul_of_one_le_right hnn hden4
  exact le_trans (abs_add_le _ _) (by linarith)

/-- **Converse Shape-2-Only Multiplicity Blowup Theorem (`RT-37`)**:
When **only** shape-2 strip containment `∑_{k ∈ Fin M} exp(-2 L Δ_k) = ε ∈ (0, 1)` (giving
`0 < A_{2 L} ≤ ε`) AND uniform relative gap-slope regularity `|Δ'_k| ≤ B_max Δ_k` are imposed —
without controlling the half-period shape-4 sum `∑_{k ∈ Fin M} exp(-L Δ_k) = √(ε M)` — the `M`-fold
degenerate spectrum `Δ_k ≡ (1 / (2 L)) log(M / ε)`, `Δ'_k ≡ -B_max Δ_k` (`M ≥ 1`) satisfies:
1. `0 < A_{2 L} ≤ ε`;
2. `∀ k, 0 < Δ_k` and `|Δ'_k| ≤ B_max * Δ_k`;
3. `B_max * (ε * (1 - ε) / (1 + ε) ^ 2) * log(M / ε) ≤ |A'_{2 L}|` (`→ +∞` as `M → ∞`);
4. `(2 * L) ^ 2 * G_{2 L}^diag = (ε / (1 + ε) ^ 2) * B_max ^ 2 * (log(M / ε)) ^ 2` (`→ +∞` as `M → ∞`). -/
theorem shapeTwo_only_relSlope_multiplicity_blowup {M : ℕ} (hM : 1 ≤ M)
    {ε L B_max : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hL : 0 < L) (hB : 0 < B_max) :
    let Δ : Fin M → ℝ := fun _ => (1 / (2 * L)) * Real.log ((M : ℝ) / ε)
    let Δ' : Fin M → ℝ := fun k => -B_max * Δ k
    let S₂ : ℝ := ∑ k : Fin M, Real.exp (-2 * L * Δ k)
    let S₄ : ℝ := ∑ k : Fin M, Real.exp (-4 * L * Δ k)
    let A₂L : ℝ := Real.log (1 + S₂) - (1 / 2 : ℝ) * Real.log (1 + S₄)
    let A'₂L : ℝ := -(∑ k : Fin M, (2 * L * Δ' k) * Real.exp (-2 * L * Δ k)) / (1 + S₂) +
      (∑ k : Fin M, (2 * L * Δ' k) * Real.exp (-4 * L * Δ k)) / (1 + S₄)
    let G₂L : ℝ := (∑ k : Fin M, Real.exp (-2 * L * Δ k) * (Δ' k) ^ 2) / (1 + S₂) -
      ((∑ k : Fin M, Real.exp (-2 * L * Δ k) * Δ' k) / (1 + S₂)) ^ 2
    S₂ = ε ∧
    (0 < A₂L ∧ A₂L ≤ ε) ∧
    (∀ k : Fin M, 0 < Δ k ∧ |Δ' k| ≤ B_max * Δ k) ∧
    B_max * (ε * (1 - ε) / (1 + ε) ^ 2) * Real.log ((M : ℝ) / ε) ≤ |A'₂L| ∧
    (2 * L) ^ 2 * G₂L = (ε / (1 + ε) ^ 2) * B_max ^ 2 * (Real.log ((M : ℝ) / ε)) ^ 2 := by
  intro Δ Δ' S₂ S₄ A₂L A'₂L G₂L
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hratio_gt1 : 1 < (M : ℝ) / ε := by
    rw [one_lt_div hε0]; linarith
  have hlog_pos : 0 < Real.log ((M : ℝ) / ε) := Real.log_pos hratio_gt1
  have hexp2 : ∀ k : Fin M, Real.exp (-2 * L * Δ k) = ε / (M : ℝ) := by
    intro k
    dsimp only [Δ]
    have harg : -2 * L * ((1 / (2 * L)) * Real.log ((M : ℝ) / ε)) = -Real.log ((M : ℝ) / ε) := by
      field_simp [hL.ne']
    rw [harg, Real.exp_neg, Real.exp_log (div_pos hM_pos hε0), inv_div]
  have hexp4 : ∀ k : Fin M, Real.exp (-4 * L * Δ k) = (ε / (M : ℝ)) ^ 2 := by
    intro k
    have h2 : -4 * L * Δ k = (-2 * L * Δ k) + (-2 * L * Δ k) := by ring
    rw [h2, Real.exp_add, hexp2 k, sq]
  have hS₂ : S₂ = ε := by
    dsimp only [S₂]
    simp_rw [hexp2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hM_pos.ne']
  have hS₄ : S₄ = ε ^ 2 / (M : ℝ) := by
    dsimp only [S₄]
    simp_rw [hexp4]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hM_pos.ne']
  refine ⟨hS₂, ?_, ?_, ?_, ?_⟩
  · -- `0 < A₂L ∧ A₂L ≤ ε`:
    dsimp only [A₂L]
    rw [hS₂, hS₄]
    constructor
    · have hgt : 1 + ε ^ 2 / (M : ℝ) < (1 + ε) ^ 2 := by
        have h1 : ε ^ 2 / (M : ℝ) ≤ ε ^ 2 := div_le_self (sq_nonneg ε) hM_ge1
        linarith
      have hlog_lt := Real.log_lt_log (by positivity) hgt
      rw [Real.log_pow, Nat.cast_ofNat] at hlog_lt
      linarith
    · have hlog_nn : 0 ≤ Real.log (1 + ε ^ 2 / (M : ℝ)) :=
        Real.log_nonneg (le_add_of_nonneg_right (by positivity))
      have hlog_le : Real.log (1 + ε) ≤ ε :=
        calc
          Real.log (1 + ε) ≤ Real.log (Real.exp ε) :=
            Real.log_le_log (by linarith) (by linarith [Real.add_one_le_exp ε])
          _ = ε := Real.log_exp ε
      linarith
  · -- `∀ k, 0 < Δ k ∧ |Δ' k| ≤ B_max * Δ k`:
    intro k
    have hΔ_pos : 0 < Δ k := mul_pos (div_pos zero_lt_one (by linarith)) hlog_pos
    refine ⟨hΔ_pos, ?_⟩
    dsimp only [Δ']
    rw [abs_mul, abs_neg, abs_of_pos hB, abs_of_pos hΔ_pos]
  · -- Lower bound on `|A'₂L|`:
    have h2LΔ' : ∀ k : Fin M, 2 * L * Δ' k = -B_max * Real.log ((M : ℝ) / ε) := by
      intro k; dsimp only [Δ', Δ]; field_simp [hL.ne']
    have hA'_val : A'₂L = B_max * Real.log ((M : ℝ) / ε) *
        (ε / (1 + ε) - (ε ^ 2 / (M : ℝ)) / (1 + ε ^ 2 / (M : ℝ))) := by
      dsimp only [A'₂L]
      simp_rw [h2LΔ', hexp2, hexp4]
      rw [hS₂, hS₄, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, nsmul_eq_mul]
      field_simp [hM_pos.ne']
      ring
    have hfrac_ge : ε * (1 - ε) / (1 + ε) ^ 2 ≤
        ε / (1 + ε) - (ε ^ 2 / (M : ℝ)) / (1 + ε ^ 2 / (M : ℝ)) := by
      have hsub_le : (ε ^ 2 / (M : ℝ)) / (1 + ε ^ 2 / (M : ℝ)) ≤ ε ^ 2 / (1 + ε ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : ε ^ 2 / (M : ℝ) ≤ ε ^ 2 := div_le_self (sq_nonneg ε) hM_ge1
        linarith
      have hrat : ε / (1 + ε) - ε ^ 2 / (1 + ε ^ 2) =
          ε * (1 - ε) / ((1 + ε) * (1 + ε ^ 2)) := by
        field_simp [show (1 + ε) ≠ 0 by positivity, show (1 + ε ^ 2) ≠ 0 by positivity]
        ring
      have hden_le : (1 + ε) * (1 + ε ^ 2) ≤ (1 + ε) ^ 2 := by
        nlinarith
      have h2 : ε * (1 - ε) / (1 + ε) ^ 2 ≤ ε * (1 - ε) / ((1 + ε) * (1 + ε ^ 2)) :=
        div_le_div_of_nonneg_left (mul_nonneg hε0.le (by linarith)) (by positivity) hden_le
      linarith
    have hA'_pos : 0 ≤ A'₂L := by
      rw [hA'_val]
      exact mul_nonneg (mul_nonneg hB.le hlog_pos.le)
        (le_trans (by positivity) hfrac_ge)
    rw [abs_of_nonneg hA'_pos, hA'_val]
    have hmul := mul_le_mul_of_nonneg_left hfrac_ge (mul_nonneg hB.le hlog_pos.le)
    linarith [show B_max * Real.log ((M : ℝ) / ε) * (ε * (1 - ε) / (1 + ε) ^ 2) =
      B_max * (ε * (1 - ε) / (1 + ε) ^ 2) * Real.log ((M : ℝ) / ε) by ring]
  · -- Exact value of `(2 * L) ^ 2 * G₂L`:
    dsimp only [G₂L]
    have hΔ'_val : ∀ k : Fin M, Δ' k = -(B_max / (2 * L)) * Real.log ((M : ℝ) / ε) := by
      intro k; dsimp only [Δ', Δ]; ring
    simp_rw [hexp2, hΔ'_val]
    rw [hS₂, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    have h1ε : (1 + ε : ℝ) ≠ 0 := by positivity
    field_simp [hM_pos.ne', hL.ne', h1ε]
    ring

end DifferentialDysonSchwingerAndMultiplicity

end TruthMines.Core.MeasureTheory.GaugeTheory
