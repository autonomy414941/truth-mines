import TruthMines.BoussinesqPlaneBlowup.TimeJet

/-!
# Time-dependent smooth vectors are time-dependent fields

The embedding of smooth vectors of `L²` into fields, applied at every time, with an estimate in
analytic norms that costs three derivatives.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ}

/-- Time-dependent square integrable functions. -/
def TL (τ : ℝ) : Type := C(Time τ, L2Lab)

noncomputable instance : NormedAddCommGroup (TL τ) :=
  inferInstanceAs (NormedAddCommGroup C(Time τ, L2Lab))

noncomputable instance : NormedSpace ℝ (TL τ) :=
  inferInstanceAs (NormedSpace ℝ C(Time τ, L2Lab))

instance : CompleteSpace (TL τ) := inferInstanceAs (CompleteSpace C(Time τ, L2Lab))

noncomputable instance : Shift (TL τ) := inferInstanceAs (Shift C(Time τ, L2Lab))

/-- The value at a given time. -/
noncomputable def atL (t : Time τ) : TL τ →L[ℝ] L2Lab :=
  show C(Time τ, L2Lab) →L[ℝ] L2Lab from ContinuousMap.evalCLM ℝ t

theorem TL.ext {u w : TL τ} (h : ∀ t, atL t u = atL t w) : u = w := ContinuousMap.ext h

theorem atL_shift (t : Time τ) (v : Shifts) (u : TL τ) : atL t (shift v u) = shift v (atL t u) :=
  rfl

theorem norm_mapTime_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) : ‖mapTime τ A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
      (A.le_opNorm (y t)).trans (by gcongr; exact y.norm_coe_le_norm t)

/-- The square integrable class of a time-dependent field. -/
noncomputable def toL2 : TF τ →L[ℝ] TL τ :=
  show C(Time τ, WaveField) →L[ℝ] C(Time τ, L2Lab) from mapTime τ WaveField.l2

theorem atL_toL2 (t : Time τ) (f : TF τ) : atL t (toL2 f) = WaveField.l2 (atTime t f) := rfl

theorem toL2_shift (v : Shifts) (f : TF τ) : toL2 (shift v f) = shift v (toL2 f) := rfl

theorem toL2_injective : Function.Injective (toL2 : TF τ → TL τ) := fun f g h =>
  TF.ext_time fun t => l2_injective (by rw [← atL_toL2, ← atL_toL2, h])

theorem norm_toL2_le (f : TF τ) : ‖toL2 f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    (WaveField.norm_l2_le _).trans (norm_atTime_le t f)

/-- An averaging operator applied at every time. -/
noncomputable def avgT (i j l : Fin 2) : TL τ →L[ℝ] TF τ :=
  show C(Time τ, L2Lab) →L[ℝ] C(Time τ, WaveField) from
    mapTime τ (avg (wtL i j l) (integrable_wtL i j l))

theorem atTime_avgT (i j l : Fin 2) (u : TL τ) (t : Time τ) :
    atTime t (avgT i j l u) = avg (wtL i j l) (integrable_wtL i j l) (atL t u) := rfl

theorem avgT_shift (i j l : Fin 2) (v : Shifts) (u : TL τ) :
    avgT i j l (shift v u) = shift v (avgT i j l u) := TF.ext_time fun t => by
  rw [atTime_shift, atTime_avgT, atTime_avgT, atL_shift, avg_shift]

/-- The constant of the embedding. -/
noncomputable def sobConst : ℝ≥0 :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, ‖avg (wtL i j l) (integrable_wtL i j l)‖₊

theorem nnnorm_avgT_le (i j l : Fin 2) :
    ‖(avgT i j l : TL τ →L[ℝ] TF τ)‖₊ ≤ ‖avg (wtL i j l) (integrable_wtL i j l)‖₊ :=
  norm_mapTime_le _

/-- The embedding of smooth vectors into fields, applied at every time. -/
noncomputable def sobT (u : TL τ) : TF τ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
    avgT i j l (dirPow l (0, 0, 1) (dirPow j (0, 1, 0) (dirPow i (1, 0, 0) u)))

theorem dirPow_map {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Shift B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [Shift B₂] (L : B₁ →L[ℝ] B₂)
    (hL : ∀ v x, L (shift v x) = shift v (L x)) {x : B₁} (hx : IsSmooth x) (i : Fin 2)
    (e : Shifts) : dirPow i e (L x) = L (dirPow i e x) := by
  unfold dirPow
  split_ifs
  exacts [rfl, dir_map L hL hx e]

theorem toL2_sobT {u : TL τ} (hu : IsSmooth u) : toL2 (sobT u) = u := by
  refine TL.ext fun t => ?_
  have hs : ∀ {x : TL τ}, IsSmooth x → IsSmooth (atL t x) := fun hx =>
    hx.map (atL t) (atL_shift t)
  have h := l2_sob (hs hu)
  rw [sob] at h
  refine Eq.trans ?_ h
  rw [atL_toL2, sobT]
  simp only [map_sum, atTime_avgT]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [dirPow_map (atL t) (atL_shift t) hu, dirPow_map (atL t) (atL_shift t) (hu.dirPow _ _),
    dirPow_map (atL t) (atL_shift t) ((hu.dirPow _ _).dirPow _ _)]

theorem isSmooth_sum {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B] {ι : Type*}
    (s : Finset ι) {f : ι → B} (h : ∀ i ∈ s, IsSmooth (f i)) : IsSmooth (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isSmooth_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem anorm_zero {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B] (ρ : ℝ≥0) :
    anorm ρ (0 : B) = 0 := by
  have h := anorm_smul_le ρ 0 (isSmooth_zero (B := B))
  simpa using h

theorem anorm_sum_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B] {ι : Type*}
    (ρ : ℝ≥0) (s : Finset ι) {f : ι → B} (h : ∀ i ∈ s, IsSmooth (f i)) :
    anorm ρ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, anorm ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, anorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : ∀ i ∈ s, IsSmooth (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (anorm_add_le ρ (h a (Finset.mem_insert_self a s)) (isSmooth_sum s h1)).trans
      (add_le_add le_rfl (ih h1))

theorem isSmooth_sobT {u : TL τ} (hu : IsSmooth u) : IsSmooth (sobT u) :=
  isSmooth_sum _ fun i _ => isSmooth_sum _ fun j _ => isSmooth_sum _ fun l _ =>
    (((hu.dirPow i _).dirPow j _).dirPow l _).map (avgT i j l) (avgT_shift i j l)

theorem anorm_dirPow_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B]
    {ρ' σ ρ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hρ : ρ' + σ ≤ ρ) {x : B} (hx : IsSmooth x)
    (i : Fin 2) {e : Shifts} (he : ‖e‖₊ ≤ 1) :
    anorm ρ' (dirPow i e x) ≤ (σ⁻¹ : ℝ≥0) * anorm ρ x := by
  unfold dirPow
  split_ifs
  · refine (anorm_mono (le_self_add.trans hρ) x).trans ?_
    refine le_mul_of_one_le_left zero_le ?_
    exact_mod_cast (one_le_inv₀ hσ).mpr hσ1
  · refine (anorm_dir_le hσ hρ hx e).trans ?_
    gcongr
    rw [← one_div]
    gcongr

theorem anorm_sobT_le {ρ' σ ρ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hρ : ρ' + 3 * σ ≤ ρ) {u : TL τ}
    (hu : IsSmooth u) : anorm ρ' (sobT u) ≤ (sobConst * σ⁻¹ ^ 3 : ℝ≥0) * anorm ρ u := by
  have key : ∀ i j l, anorm ρ' (avgT i j l (dirPow l (0, 0, 1) (dirPow j (0, 1, 0)
      (dirPow i (1, 0, 0) u)))) ≤
      (‖avg (wtL i j l) (integrable_wtL i j l)‖₊ : ℝ≥0∞) * ((σ⁻¹ ^ 3 : ℝ≥0) * anorm ρ u) := by
    intro i j l
    have e1 : ‖((1, 0, 0) : Shifts)‖₊ ≤ 1 := by simp [Prod.nnnorm_def]
    have e2 : ‖((0, 1, 0) : Shifts)‖₊ ≤ 1 := by simp [Prod.nnnorm_def]
    have e3 : ‖((0, 0, 1) : Shifts)‖₊ ≤ 1 := by simp [Prod.nnnorm_def]
    have h1 := anorm_dirPow_le hσ hσ1 (ρ' := ρ' + 2 * σ) (ρ := ρ)
      (by rw [add_assoc]; convert hρ using 2; ring) hu i e1
    have h2 := anorm_dirPow_le hσ hσ1 (ρ' := ρ' + σ) (ρ := ρ' + 2 * σ)
      (by rw [add_assoc, two_mul]) (hu.dirPow i (1, 0, 0)) j e2
    have h3 := anorm_dirPow_le hσ hσ1 (ρ' := ρ') (ρ := ρ' + σ) le_rfl
      ((hu.dirPow i (1, 0, 0)).dirPow j (0, 1, 0)) l e3
    refine (anorm_map_le ρ' (avgT i j l) (avgT_shift i j l)
      (((hu.dirPow i _).dirPow j _).dirPow l _)).trans ?_
    refine mul_le_mul' (by exact_mod_cast nnnorm_avgT_le i j l) ?_
    refine h3.trans ((mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl h1))).trans (le_of_eq ?_))
    push_cast; ring
  rw [sobT]
  refine (anorm_sum_le ρ' _ fun i _ => isSmooth_sum _ fun j _ => isSmooth_sum _ fun l _ =>
    (((hu.dirPow i _).dirPow j _).dirPow l _).map (avgT i j l) (avgT_shift i j l)).trans ?_
  have h4 : ((sobConst * σ⁻¹ ^ 3 : ℝ≥0) : ℝ≥0∞) * anorm ρ u = ∑ i : Fin 2, ∑ j : Fin 2,
      ∑ l : Fin 2, (‖avg (wtL i j l) (integrable_wtL i j l)‖₊ : ℝ≥0∞) *
        ((σ⁻¹ ^ 3 : ℝ≥0) * anorm ρ u) := by
    rw [sobConst]; push_cast; simp only [Finset.sum_mul, mul_assoc]
  rw [h4]
  refine Finset.sum_le_sum fun i _ => (anorm_sum_le ρ' _ fun j _ => isSmooth_sum _ fun l _ =>
    (((hu.dirPow i _).dirPow j _).dirPow l _).map (avgT i j l) (avgT_shift i j l)).trans ?_
  refine Finset.sum_le_sum fun j _ => (anorm_sum_le ρ' _ fun l _ =>
    (((hu.dirPow i _).dirPow j _).dirPow l _).map (avgT i j l) (avgT_shift i j l)).trans ?_
  exact Finset.sum_le_sum fun l _ => key i j l

end TruthMines.BoussinesqPlaneBlowup
