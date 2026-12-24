import TruthMines.BoussinesqPlaneBlowup.Directions

/-!
# Multiplication by matrices of fields

A matrix of time-dependent fields acts on pairs of square integrable functions. We compute products,
adjoints and quadratic forms pointwise.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ}

/-- Multiplication by a field, placed in the entry `(i, j)`. -/
noncomputable def entryM (i j : Fin 2) : WaveField →L[ℝ] Pair L2Lab →L[ℝ] Pair L2Lab :=
  ((ContinuousLinearMap.compL ℝ (Pair L2Lab) L2Lab (Pair L2Lab) (incl i)).comp
    ((ContinuousLinearMap.compL ℝ (Pair L2Lab) L2Lab L2Lab).flip (coord j))).comp
      (mulL2.comp WaveField.bc)

theorem entryM_apply (i j : Fin 2) (a : WaveField) (x : Pair L2Lab) :
    entryM i j a x = incl i (mulL2 (WaveField.bc a) (coord j x)) := rfl

/-- The operator of a matrix of time-dependent fields. -/
noncomputable def matT (A : Fin 2 → Fin 2 → TF τ) : C(Time τ, Pair L2Lab →L[ℝ] Pair L2Lab) :=
  ∑ i, ∑ j, mapTime τ (entryM i j) (A i j).toC

theorem matT_apply (A : Fin 2 → Fin 2 → TF τ) (t : Time τ) (x : Pair L2Lab) :
    matT A t x = ∑ i, ∑ j, incl i (mulL2 (WaveField.bc (atTime t (A i j))) (coord j x)) := by
  simp only [matT, Fin.sum_univ_two, ContinuousMap.add_apply, add_apply]
  rfl

theorem coord_matT (A : Fin 2 → Fin 2 → TF τ) (t : Time τ) (x : Pair L2Lab) (i : Fin 2) :
    coord i (matT A t x) = ∑ j, mulL2 (WaveField.bc (atTime t (A i j))) (coord j x) := by
  rw [matT_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, map_add,
    map_add, map_add, coord_incl, coord_incl, coord_incl, coord_incl]
  fin_cases i <;> simp

theorem coe_coord_matT (A : Fin 2 → Fin 2 → TF τ) (t : Time τ) (x : Pair L2Lab) :
    ∀ᵐ y : Lab, ∀ i, (coord i (matT A t x) : Lab → ℝ) y =
      ∑ j, ev (A i j) t y * (coord j x : Lab → ℝ) y := by
  rw [ae_all_iff]
  intro i
  rw [coord_matT, Fin.sum_univ_two]
  filter_upwards [Lp.coeFn_add (mulL2 (WaveField.bc (atTime t (A i 0))) (coord 0 x))
      (mulL2 (WaveField.bc (atTime t (A i 1))) (coord 1 x)),
    coeFn_mulL2 (WaveField.bc (atTime t (A i 0))) (coord 0 x),
    coeFn_mulL2 (WaveField.bc (atTime t (A i 1))) (coord 1 x)] with y h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Fin.sum_univ_two]
  rfl

theorem norm_matT_apply_le (A : Fin 2 → Fin 2 → TF τ) {C : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ C)
    (t : Time τ) (x : Pair L2Lab) : ‖matT A t x‖ ≤ 4 * C * ‖x‖ := by
  have h1 : ∀ i j, ‖incl i (mulL2 (WaveField.bc (atTime t (A i j))) (coord j x))‖ ≤ C * ‖x‖ :=
    fun i j => by
      refine (norm_incl_le i _).trans ((norm_mulL2_le _ _).trans ?_)
      have h2 : ‖WaveField.bc (atTime t (A i j))‖ ≤ C :=
        (WaveField.norm_bc_le _).trans ((norm_atTime_le t _).trans (hA i j))
      have h3 := norm_coord_le j x
      have h4 : 0 ≤ C := (norm_nonneg _).trans h2
      gcongr
  rw [matT_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  have h2 := (norm_add_le (incl 0 (mulL2 (WaveField.bc (atTime t (A 0 0))) (coord 0 x)))
    (incl 0 (mulL2 (WaveField.bc (atTime t (A 0 1))) (coord 1 x))))
  have h3 := (norm_add_le (incl 1 (mulL2 (WaveField.bc (atTime t (A 1 0))) (coord 0 x)))
    (incl 1 (mulL2 (WaveField.bc (atTime t (A 1 1))) (coord 1 x))))
  linarith [h1 0 0, h1 0 1, h1 1 0, h1 1 1]

theorem inner_pair (x y : Pair L2Lab) :
    ⟪x, y⟫ = ∫ a : Lab, ((coord 0 x : Lab → ℝ) a * (coord 0 y : Lab → ℝ) a +
      (coord 1 x : Lab → ℝ) a * (coord 1 y : Lab → ℝ) a) := by
  have h1 : ⟪x, y⟫ = ⟪(coord 0 x : L2Lab), coord 0 y⟫ + ⟪(coord 1 x : L2Lab), coord 1 y⟫ :=
    WithLp.prod_inner_apply x y
  rw [h1, L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem integrable_pair (x y : Pair L2Lab) :
    Integrable fun a : Lab => ((coord 0 x : Lab → ℝ) a * (coord 0 y : Lab → ℝ) a +
      (coord 1 x : Lab → ℝ) a * (coord 1 y : Lab → ℝ) a) := by
  refine ((L2.integrable_inner (𝕜 := ℝ) (coord 0 x) (coord 0 y)).add
    (L2.integrable_inner (𝕜 := ℝ) (coord 1 x) (coord 1 y))).congr
      (Filter.Eventually.of_forall fun a => ?_)
  simp only [Pi.add_apply, RCLike.inner_apply, conj_trivial]
  ring

theorem norm_sq_pair (x : Pair L2Lab) :
    ‖x‖ ^ 2 = ∫ a : Lab, ((coord 0 x : Lab → ℝ) a ^ 2 + (coord 1 x : Lab → ℝ) a ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_pair]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [pow_two]

theorem coe_coord_add (x y : Pair L2Lab) :
    ∀ᵐ a : Lab, ∀ i, (coord i (x + y) : Lab → ℝ) a = (coord i x : Lab → ℝ) a +
      (coord i y : Lab → ℝ) a := by
  rw [ae_all_iff]
  intro i
  rw [map_add]
  exact Lp.coeFn_add _ _

/-- Two pairs agree if their components agree almost everywhere. -/
theorem pair_ext_ae {x y : Pair L2Lab}
    (h : ∀ᵐ a : Lab, ∀ i, (coord i x : Lab → ℝ) a = (coord i y : Lab → ℝ) a) : x = y :=
  pair_ext fun i => Lp.ext (h.mono fun _ ha => ha i)

theorem isTimeDeriv_matT {hτ : 0 < τ} {Φ : Fin 2 → Fin 2 → Jet τ}
    (h : ∀ i j, Φ i j ∈ realJets hτ) :
    IsTimeDeriv hτ (matT fun i j => d0 (Φ i j)) (matT fun i j => d1 (Φ i j)) ∧
      IsTimeDeriv hτ (matT fun i j => d1 (Φ i j)) (matT fun i j => d2 (Φ i j)) := by
  simp only [matT, Fin.sum_univ_two]
  exact ⟨(((h 0 0).1.map (entryM 0 0)).add ((h 0 1).1.map (entryM 0 1))).add
      (((h 1 0).1.map (entryM 1 0)).add ((h 1 1).1.map (entryM 1 1))),
    (((h 0 0).2.map (entryM 0 0)).add ((h 0 1).2.map (entryM 0 1))).add
      (((h 1 0).2.map (entryM 1 0)).add ((h 1 1).2.map (entryM 1 1)))⟩

end TruthMines.BoussinesqPlaneBlowup
