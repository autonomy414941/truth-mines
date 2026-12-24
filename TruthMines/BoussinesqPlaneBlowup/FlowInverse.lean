import TruthMines.BoussinesqPlaneBlowup.MatrixOperator
import TruthMines.BoussinesqPlaneBlowup.TwoPointSolution

/-!
# Solvability of the linearized equations at a given flow

For `F = 1 + Φ` with `|v| ≤ R |F v|` and a matrix `B` with `⟨B v, v⟩ ≤ |F v|² / 2` at every point, the
linear two-point problem `P (Fᵀ (F w)'' + B w) = g` is uniquely solvable on time intervals of length at
most one, with a bound that is polynomial in `R`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ}

/-- The identity at every time. -/
noncomputable def oneT (τ : ℝ) : C(Time τ, Pair L2Lab →L[ℝ] Pair L2Lab) :=
  constTime τ (ContinuousLinearMap.id ℝ (Pair L2Lab))

theorem one_add_matT_apply (A : Fin 2 → Fin 2 → TF τ) (t : Time τ) (x : Pair L2Lab) :
    (oneT τ + matT A) t x = x + matT A t x := rfl

theorem coe_coord_one_add (A : Fin 2 → Fin 2 → TF τ) (t : Time τ) (x : Pair L2Lab) :
    ∀ᵐ y : Lab, ∀ i, (coord i ((oneT τ + matT A) t x) : Lab → ℝ) y =
      (coord i x : Lab → ℝ) y + ∑ j, ev (A i j) t y * (coord j x : Lab → ℝ) y := by
  filter_upwards [coe_coord_add x (matT A t x), coe_coord_matT A t x] with y h1 h2 i
  rw [one_add_matT_apply, h1, h2]

attribute [local irreducible] matT leray green greenDeriv in
/-- The operator of the linearized equations in the form of the abstract two-point problem. -/
theorem opOf_eq_twoPointOp (hτ : 0 < τ) (d : Fin 2 → Shifts) (m : Coef τ)
    (h : C(Time τ, Pair L2Lab)) (t : Time τ) :
    atH t (opOf hτ d m (show TH τ from h)) = twoPointOp hτ (leray (d 0) (d 1) L2Lab)
      (oneT τ + matT (m 0)) (matT (m 1)) (matT (m 2)) h t := by
  have h2 : ∀ (k : Fin 3), ∑ i, ∑ j, atH t (entry hτ d k i j (m k i j) (show TH τ from h)) =
      matT (m k) t (atH t (timeOp hτ k (projT d (show TH τ from h)))) := fun k => by
    rw [matT_apply]
    rfl
  have e1 : atH t (opOf hτ d m (show TH τ from h)) = h t +
      ∑ k, ∑ i, ∑ j, atH t (entry hτ d k i j (m k i j) (show TH τ from h)) := by
    rw [opOf_apply, map_add]
    simp only [map_sum]
    rfl
  have k0 : ∑ i, ∑ j, atH t (entry hτ d 0 i j (m 0 i j) (show TH τ from h)) =
    matT (m 0) t (leray (d 0) (d 1) L2Lab (h t)) := h2 0
  have k1 : ∑ i, ∑ j, atH t (entry hτ d 1 i j (m 1 i j) (show TH τ from h)) =
    (2 : ℝ) • matT (m 1) t (greenDeriv hτ (mapTime τ (leray (d 0) (d 1) L2Lab) h) t) :=
    (h2 1).trans ((matT (m 1) t).map_smul (2 : ℝ)
      (greenDeriv hτ (mapTime τ (leray (d 0) (d 1) L2Lab) h) t))
  have k3 : atH t (timeOp hτ 2 (projT d (show TH τ from h))) =
    green hτ (mapTime τ (leray (d 0) (d 1) L2Lab) h) t := by
    change atH t (show TH τ from green hτ (mapTime τ (leray (d 0) (d 1) L2Lab) h)) = _
    rfl
  have k2 : ∑ i, ∑ j, atH t (entry hτ d 2 i j (m 2 i j) (show TH τ from h)) =
    matT (m 2) t (green hτ (mapTime τ (leray (d 0) (d 1) L2Lab) h) t) := by
    rw [h2 2, k3]
  have e6 := one_add_matT_apply (m 0) t (leray (d 0) (d 1) L2Lab (h t))
  rw [e1, Fin.sum_univ_three, k0, k1, k2, CoerciveProblem.twoPointOp_apply, e6]
  abel

/-- The linearized equations at a flow with bounded pressure Hessian are uniquely solvable. -/
theorem exists_equiv_opOf {hτ : 0 < τ} (h1 : τ ≤ 1) (d : Fin 2 → Shifts) {m : Coef τ}
    {Φ : Fin 2 → Fin 2 → Jet τ} {Bm : Fin 2 → Fin 2 → TF τ} (hΦ : ∀ i j, Φ i j ∈ realJets hτ)
    (m0 : ∀ i j, m 0 i j = d0 (Φ i j) + d0 (Φ j i) + ∑ l, d0 (Φ l i) ⋆ d0 (Φ l j))
    (m1 : ∀ i j, m 1 i j = d1 (Φ i j) + ∑ l, d0 (Φ l i) ⋆ d1 (Φ l j))
    (m2 : ∀ i j, m 2 i j = d2 (Φ i j) + ∑ l, d0 (Φ l i) ⋆ d2 (Φ l j) + Bm i j)
    {R : ℝ≥0} (hR : 1 ≤ R) (hb : ∀ i j, 4 * ‖d1 (Φ i j)‖ ≤ R)
    (hm : ∀ k i j, 1 + 4 * ‖m k i j‖ ≤ R ^ 2)
    (lower : ∀ t x (v : Fin 2 → ℝ), v 0 ^ 2 + v 1 ^ 2 ≤
      R ^ 2 * ∑ i, (v i + ∑ j, ev (d0 (Φ i j)) t x * v j) ^ 2)
    (form : ∀ t x (v : Fin 2 → ℝ), ∑ i, (∑ j, ev (Bm i j) t x * v j) * v i ≤
      1 / 2 * ∑ i, (v i + ∑ j, ev (d0 (Φ i j)) t x * v j) ^ 2) :
    ∃ e : TH τ ≃L[ℝ] TH τ, (e : TH τ →L[ℝ] TH τ) = opOf hτ d m ∧
      ‖(e.symm : TH τ →L[ℝ] TH τ)‖₊ ≤ 124 * R ^ 17 := by
  have hR0 : (0 : ℝ) ≤ R := R.2
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hmat : ∀ (k : Fin 3) (t : Time τ) (x : Pair L2Lab), ‖matT (m k) t x‖ ≤
      ((R : ℝ) ^ 2 - 1) * ‖x‖ := fun k t x => by
    refine (norm_matT_apply_le (m k) (C := ((R : ℝ) ^ 2 - 1) / 4) (fun i j => ?_) t x).trans ?_
    · linarith [hm k i j]
    · exact le_of_eq (by ring)
  have hFsq : ∀ (t : Time τ) (x : Pair L2Lab), ‖(oneT τ + matT fun i j => d0 (Φ i j)) t x‖ ^ 2 =
      ∫ y : Lab, ∑ i, ((coord i x : Lab → ℝ) y +
        ∑ j, ev (d0 (Φ i j)) t y * (coord j x : Lab → ℝ) y) ^ 2 := fun t x => by
    rw [norm_sq_pair]
    refine integral_congr_ae ?_
    filter_upwards [coe_coord_one_add (fun i j => d0 (Φ i j)) t x] with y hy
    simp only [hy, Fin.sum_univ_two]
  have hFint : ∀ (t : Time τ) (x : Pair L2Lab), Integrable fun y : Lab =>
      ∑ i, ((coord i x : Lab → ℝ) y + ∑ j, ev (d0 (Φ i j)) t y * (coord j x : Lab → ℝ) y) ^ 2 :=
    fun t x => by
      refine (integrable_pair ((oneT τ + matT fun i j => d0 (Φ i j)) t x)
        ((oneT τ + matT fun i j => d0 (Φ i j)) t x)).congr ?_
      filter_upwards [coe_coord_one_add (fun i j => d0 (Φ i j)) t x] with y hy
      simp only [hy, Fin.sum_univ_two]
      ring
  let C : CoerciveProblem hτ (leray (d 0) (d 1) L2Lab) (oneT τ + matT (m 0)) (matT (m 1))
      (matT (m 2)) (R : ℝ) :=
    { F := oneT τ + matT fun i j => d0 (Φ i j)
      F' := matT fun i j => d1 (Φ i j)
      F'' := matT fun i j => d2 (Φ i j)
      Fs := oneT τ + matT fun i j => d0 (Φ j i)
      B := matT Bm
      μ := ContinuousMap.const _ (1 / 2)
      one_le := hR1
      time_le := h1.trans hR1
      proj := leray_leray (d 0) (d 1)
      symm := inner_leray (d 0) (d 1)
      deriv := by
        have h := (isTimeDeriv_constTime hτ (ContinuousLinearMap.id ℝ (Pair L2Lab))).add
          (isTimeDeriv_matT hΦ).1
        rwa [zero_add] at h
      deriv' := (isTimeDeriv_matT hΦ).2
      adj := fun t x y => by
        rw [inner_pair, inner_pair]
        refine integral_congr_ae ?_
        filter_upwards [coe_coord_one_add (fun i j => d0 (Φ j i)) t x,
          coe_coord_one_add (fun i j => d0 (Φ i j)) t y] with a h1 h2
        simp only [h1, h2, Fin.sum_univ_two]
        ring
      eq₀ := fun t x => by
        refine pair_ext_ae ?_
        filter_upwards [coe_coord_one_add (m 0) t x, coe_coord_one_add (fun i j => d0 (Φ i j)) t x,
          coe_coord_one_add (fun i j => d0 (Φ j i)) t ((oneT τ + matT fun i j => d0 (Φ i j)) t x)]
          with a h1 h2 h3 i
        simp only [h1, h2, h3, m0, Fin.sum_univ_two, ev_add, ev_mul]
        fin_cases i <;> simp <;> ring
      eq₁ := fun t x => by
        refine pair_ext_ae ?_
        filter_upwards [coe_coord_matT (m 1) t x, coe_coord_matT (fun i j => d1 (Φ i j)) t x,
          coe_coord_one_add (fun i j => d0 (Φ j i)) t (matT (fun i j => d1 (Φ i j)) t x)]
          with a h1 h2 h3 i
        simp only [h1, h2, h3, m1, Fin.sum_univ_two, ev_add, ev_mul]
        ring
      eq₂ := fun t x => by
        refine pair_ext_ae ?_
        filter_upwards [coe_coord_matT (m 2) t x, coe_coord_matT (fun i j => d2 (Φ i j)) t x,
          coe_coord_matT Bm t x, coe_coord_add ((oneT τ + matT fun i j => d0 (Φ j i)) t
            (matT (fun i j => d2 (Φ i j)) t x)) (matT Bm t x),
          coe_coord_one_add (fun i j => d0 (Φ j i)) t (matT (fun i j => d2 (Φ i j)) t x)]
          with a h1 h2 h3 h4 h5 i
        simp only [h1, h2, h3, h4, h5, m2, Fin.sum_univ_two, ev_add, ev_mul]
        ring
      lower := fun t x => by
        have h2 : ‖x‖ ^ 2 ≤ (R * ‖(oneT τ + matT fun i j => d0 (Φ i j)) t x‖) ^ 2 := by
          rw [mul_pow, hFsq, norm_sq_pair, ← integral_const_mul]
          refine integral_mono ?_ ((hFint t x).const_mul _) fun a => ?_
          · refine (integrable_pair x x).congr (Filter.Eventually.of_forall fun a => ?_)
            simp only [pow_two]
          · exact lower t a fun i => (coord i x : Lab → ℝ) a
        exact le_of_sq_le_sq h2 (by positivity)
      bound' := fun t x => by
        refine (norm_matT_apply_le _ (C := (R : ℝ) / 4) (fun i j => ?_) t x).trans
          (le_of_eq (by ring))
        linarith [hb i j]
      bound₀ := fun t x => by
        rw [one_add_matT_apply]
        refine (norm_add_le _ _).trans ?_
        linarith [hmat 0 t x]
      bound₁ := fun t x => (hmat 1 t x).trans (by
        have := norm_nonneg x
        nlinarith)
      bound₂ := fun t x => (hmat 2 t x).trans (by
        have := norm_nonneg x
        have h3 : 0 ≤ (R : ℝ) ^ 2 * ‖x‖ := by positivity
        nlinarith)
      nonneg := fun t => by simp
      form_le := fun t x => by
        have e1 : ⟪matT Bm t x, x⟫ = ∫ a : Lab, ∑ i, (∑ j, ev (Bm i j) t a *
            (coord j x : Lab → ℝ) a) * (coord i x : Lab → ℝ) a := by
          rw [inner_pair]
          refine integral_congr_ae ?_
          filter_upwards [coe_coord_matT Bm t x] with a h1
          simp only [h1, Fin.sum_univ_two]
        have e2 : Integrable fun a : Lab => ∑ i, (∑ j, ev (Bm i j) t a *
            (coord j x : Lab → ℝ) a) * (coord i x : Lab → ℝ) a := by
          refine (integrable_pair (matT Bm t x) x).congr ?_
          filter_upwards [coe_coord_matT Bm t x] with a h1
          simp only [h1, Fin.sum_univ_two]
        rw [e1, hFsq]
        change _ ≤ (1 / 2 : ℝ) * _
        rw [← integral_const_mul]
        exact integral_mono e2 ((hFint t x).const_mul _) fun a =>
          form t a fun i => (coord i x : Lab → ℝ) a
      small := by
        have e1 : ∫ s in (0 : ℝ)..τ, lift hτ (ContinuousMap.const (Time τ) (1 / 2 : ℝ)) s =
            τ * (1 / 2) := by
          have e2 : ∀ s, lift hτ (ContinuousMap.const (Time τ) (1 / 2 : ℝ)) s = 1 / 2 :=
            fun s => rfl
          simp only [e2, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        rw [e1]
        nlinarith }
  obtain ⟨e, he, hK⟩ := C.exists_equiv
  refine ⟨e, ?_, hK⟩
  refine ContinuousLinearMap.ext fun h => ?_
  have h3 := congrArg (fun T : C(Time τ, Pair L2Lab) →L[ℝ] C(Time τ, Pair L2Lab) => T h) he
  exact TH.ext fun t => (congrArg (fun y : C(Time τ, Pair L2Lab) => y t) h3).trans
    (opOf_eq_twoPointOp hτ d m h t).symm

end TruthMines.BoussinesqPlaneBlowup
