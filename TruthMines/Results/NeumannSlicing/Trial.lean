module

public import TruthMines.Results.NeumannSlicing.Box
import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import TruthMines.Results.NeumannSlicing.Forms
public import TruthMines.Results.NeumannSlicing.Transition

/-!
# Trial functions along the first coordinate

A path `a₀, …, a_m` of coefficient vectors gives a smooth function. Its transverse
coefficients interpolate smoothly between consecutive nodes. The derivative in a
transverse direction is again of this form, and on each cell both the function and its
first derivative involve only one step of the path.
-/

open MeasureTheory Finset
open scoped Real ContDiff

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannSlicing

open NeumannCount

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Coefficients of the derivative in the transverse direction `i`. -/
def diffCoef (q : ι → Fin n → ℝ) (i : Fin n) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun z := WithLp.toLp 2 fun c => (q c i * Complex.I) * z c
  map_add' z w := by
    ext c
    simp [mul_add]
  map_smul' a z := by
    ext c
    simp
    ring

omit [Fintype ι] in
theorem diffCoef_apply (q : ι → Fin n → ℝ) (i : Fin n) (z : EuclideanSpace ℂ ι) (c : ι) :
    diffCoef q i z c = (q c i * Complex.I) * z c := rfl

theorem diffCoef_norm {q : ι → Fin n → ℝ} (hq : ∀ c, ∑ i, q c i ^ 2 ≤ 1)
    (z : EuclideanSpace ℂ ι) : ∑ i, ‖diffCoef q i z‖^2 ≤ ‖z‖^2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, diffCoef_apply]
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  have h (i : Fin n) : ‖(q c i * Complex.I : ℂ) * z c‖^2 = q c i ^ 2 * ‖z c‖^2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs]
  simp_rw [h]
  rw [← sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (hq c)

/-- Mesh and transition function of a path. -/
structure Mesh where
  θ : Transition
  origin : ℝ
  step : ℝ
  step_pos : 0 < step

namespace Mesh

variable (M : Mesh)

/-- Position inside the cell with number `j`. -/
def local_ (j : ℕ) (y : ℝ) : ℝ := (y - (M.origin + j * M.step)) / M.step

/-- Cell number `j` in the first coordinate. -/
def cell (n : ℕ) (j : ℕ) : Set (Space (n+1)) :=
  {x | M.origin + j * M.step < x 0 ∧ x 0 ≤ M.origin + (j + 1) * M.step}

theorem cell_measurable (j : ℕ) : MeasurableSet (M.cell n j) := by
  have h : Measurable fun x : Space (n+1) => x 0 := by fun_prop
  exact (measurableSet_lt measurable_const h).inter (measurableSet_le h measurable_const)

theorem local_nonpos {i j : ℕ} (h : j < i) {x : Space (n+1)} (hx : x ∈ M.cell n j) :
    M.local_ i (x 0) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg ?_ M.step_pos.le
  have h1 : ((j:ℝ) + 1) * M.step ≤ i * M.step :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) M.step_pos.le
  linarith [hx.2]

theorem one_le_local {i j : ℕ} (h : i < j) {x : Space (n+1)} (hx : x ∈ M.cell n j) :
    1 ≤ M.local_ i (x 0) := by
  rw [local_, le_div_iff₀ M.step_pos]
  have h1 : ((i:ℝ) + 1) * M.step ≤ j * M.step :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) M.step_pos.le
  linarith [hx.1]

/-- Trial function of a path. -/
def trial (q : ι → Fin n → ℝ) (m : ℕ) :
    (ℕ → EuclideanSpace ℂ ι) →ₗ[ℂ] (Space (n+1) → ℂ) where
  toFun a x := field q (a 0) x +
    ∑ j ∈ range m, (M.θ.toFun (M.local_ j (x 0)) : ℂ) * field q (a (j+1) - a j) x
  map_add' a b := by
    funext x
    have h (j : ℕ) : (a + b) (j+1) - (a + b) j = (a (j+1) - a j) + (b (j+1) - b j) := by
      simp only [Pi.add_apply]; abel
    simp only [h]
    simp only [map_add, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c a := by
    funext x
    have h (j : ℕ) : (c • a) (j+1) - (c • a) j = c • (a (j+1) - a j) := by
      simp only [Pi.smul_apply, smul_sub]
    simp only [h]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring

theorem trial_apply (q : ι → Fin n → ℝ) (m : ℕ) (a : ℕ → EuclideanSpace ℂ ι) (x : Space (n+1)) :
    M.trial q m a x = field q (a 0) x +
      ∑ j ∈ range m, (M.θ.toFun (M.local_ j (x 0)) : ℂ) * field q (a (j+1) - a j) x := rfl

/-- Derivative of a trial function in the first coordinate. -/
def trialSlope (q : ι → Fin n → ℝ) (m : ℕ) :
    (ℕ → EuclideanSpace ℂ ι) →ₗ[ℂ] (Space (n+1) → ℂ) where
  toFun a x := ∑ j ∈ range m,
    ((M.step⁻¹ * M.θ.slope (M.local_ j (x 0)) : ℝ) : ℂ) * field q (a (j+1) - a j) x
  map_add' a b := by
    funext x
    have h (j : ℕ) : (a + b) (j+1) - (a + b) j = (a (j+1) - a j) + (b (j+1) - b j) := by
      simp only [Pi.add_apply]; abel
    simp only [h]
    simp only [map_add, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c a := by
    funext x
    have h (j : ℕ) : (c • a) (j+1) - (c • a) j = c • (a (j+1) - a j) := by
      simp only [Pi.smul_apply, smul_sub]
    simp only [h]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun j _ => by ring

theorem trialSlope_apply (q : ι → Fin n → ℝ) (m : ℕ) (a : ℕ → EuclideanSpace ℂ ι)
    (x : Space (n+1)) : M.trialSlope q m a x = ∑ j ∈ range m,
      ((M.step⁻¹ * M.θ.slope (M.local_ j (x 0)) : ℝ) : ℂ) * field q (a (j+1) - a j) x := rfl

/-- On a cell the trial function involves only one step of the path. -/
theorem trial_cell (q : ι → Fin n → ℝ) {m j : ℕ} (hj : j < m) (a : ℕ → EuclideanSpace ℂ ι)
    {x : Space (n+1)} (hx : x ∈ M.cell n j) :
    M.trial q m a x = field q (a j) x +
      (M.θ.toFun (M.local_ j (x 0)) : ℂ) * field q (a (j+1) - a j) x := by
  have hs : ∑ i ∈ range m, (M.θ.toFun (M.local_ i (x 0)) : ℂ) * field q (a (i+1) - a i) x =
      ∑ i ∈ range (j+1), (M.θ.toFun (M.local_ i (x 0)) : ℂ) * field q (a (i+1) - a i) x := by
    refine (sum_subset (range_subset_range.mpr hj) fun i _ hi => ?_).symm
    have : j < i := by simpa [Nat.lt_succ_iff] using hi
    rw [M.θ.left _ (M.local_nonpos this hx)]
    simp
  have ht : ∑ i ∈ range j, (M.θ.toFun (M.local_ i (x 0)) : ℂ) * field q (a (i+1) - a i) x =
      field q (a j) x - field q (a 0) x := by
    rw [← sum_range_sub (fun i => field q (a i) x) j]
    refine sum_congr rfl fun i hi => ?_
    rw [M.θ.right _ (M.one_le_local (mem_range.mp hi) hx), map_sub]
    simp
  rw [trial_apply, hs, sum_range_succ, ht]
  ring

theorem trialSlope_cell (q : ι → Fin n → ℝ) {m j : ℕ} (hj : j < m)
    (a : ℕ → EuclideanSpace ℂ ι) {x : Space (n+1)} (hx : x ∈ M.cell n j) :
    M.trialSlope q m a x =
      ((M.step⁻¹ * M.θ.slope (M.local_ j (x 0)) : ℝ) : ℂ) * field q (a (j+1) - a j) x := by
  rw [trialSlope_apply]
  refine sum_eq_single_of_mem j (mem_range.mpr hj) fun i _ hi => ?_
  rcases lt_or_gt_of_ne hi with h | h
  · rw [M.θ.slope_right _ (M.one_le_local h hx)]
    simp
  · rw [M.θ.slope_left _ (M.local_nonpos h hx)]
    simp

theorem local_smooth (j : ℕ) : ContDiff ℝ ∞ fun x : Space (n+1) => M.local_ j (x 0) := by
  unfold local_
  fun_prop

private lemma mode_smooth (q : Fin n → ℝ) : ContDiff ℝ ∞ (mode q) := by
  have hi (i : Fin n) : ContDiff ℝ ∞ fun x : Space (n+1) => q i * x i.succ := by fun_prop
  have h0 : ContDiff ℝ ∞ fun x : Space (n+1) => ∑ i, q i * x i.succ :=
    ContDiff.sum fun i _ => hi i
  have h : ContDiff ℝ ∞ fun x : Space (n+1) => ((∑ i, q i * x i.succ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp h0
  exact (h.mul contDiff_const).cexp

private lemma field_smooth (q : ι → Fin n → ℝ) (z : EuclideanSpace ℂ ι) :
    ContDiff ℝ ∞ (field q z) := by
  have h (c : ι) := mode_smooth (q c)
  change ContDiff ℝ ∞ fun x => ∑ c, z c * mode (q c) x
  fun_prop

theorem trial_smooth (q : ι → Fin n → ℝ) (m : ℕ) (a : ℕ → EuclideanSpace ℂ ι) :
    ContDiff ℝ ∞ (M.trial q m a) := by
  have h1 (j : ℕ) : ContDiff ℝ ∞ fun x : Space (n+1) =>
      ((M.θ.toFun (M.local_ j (x 0)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (M.θ.smooth.comp (M.local_smooth j))
  have h2 (z : EuclideanSpace ℂ ι) := field_smooth q z
  change ContDiff ℝ ∞ fun x => field q (a 0) x +
    ∑ j ∈ range m, (M.θ.toFun (M.local_ j (x 0)) : ℂ) * field q (a (j+1) - a j) x
  fun_prop

theorem trialSlope_cont (q : ι → Fin n → ℝ) (m : ℕ) (a : ℕ → EuclideanSpace ℂ ι) :
    Continuous (M.trialSlope q m a) := by
  have h1 := M.θ.slope_cont
  have h2 (z : EuclideanSpace ℂ ι) := field_cont q z
  have h3 (j : ℕ) := (M.local_smooth (n := n) j).continuous
  change Continuous fun x => ∑ j ∈ range m,
    ((M.step⁻¹ * M.θ.slope (M.local_ j (x 0)) : ℝ) : ℂ) * field q (a (j+1) - a j) x
  fun_prop

/-- Directional derivatives of a single exponential, along a coordinate line. -/
private lemma mode_line (q : Fin n → ℝ) (x : Space (n+1)) (l : Fin (n+1)) (t : ℝ) :
    mode q (x + t • EuclideanSpace.single l 1) =
      mode q x * Complex.exp (((Fin.cons 0 q : Fin (n+1) → ℝ) l * t : ℝ) * Complex.I) := by
  rw [mode, mode, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  congr 3
  have h (i : Fin n) : q i * (x + t • EuclideanSpace.single l (1:ℝ)) i.succ =
      q i * x i.succ + if i.succ = l then q i * t else 0 := by
    by_cases hi : i.succ = l
    · subst hi
      simp [mul_add]
    · simp [hi]
  simp_rw [h]
  rw [sum_add_distrib]
  congr 1
  refine Fin.cases ?_ (fun k => ?_) l
  · simp
  · simp

private lemma mode_deriv (q : Fin n → ℝ) (x : Space (n+1)) (l : Fin (n+1)) :
    HasDerivAt (fun t : ℝ => mode q (x + t • EuclideanSpace.single l 1))
      ((Fin.cons 0 q : Fin (n+1) → ℝ) l * Complex.I * mode q x) 0 := by
  simp_rw [mode_line]
  set r := (Fin.cons 0 q : Fin (n+1) → ℝ) l
  have h1 : HasDerivAt (fun t : ℝ => ((r * t : ℝ) : ℂ) * Complex.I) (r * Complex.I) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul r).ofReal_comp.mul_const Complex.I
    simpa using this
  have h2 := h1.cexp.const_mul (mode q x)
  convert h2 using 1
  simp
  ring

private lemma field_deriv (q : ι → Fin n → ℝ) (z : EuclideanSpace ℂ ι) (x : Space (n+1))
    (l : Fin (n+1)) :
    HasDerivAt (fun t : ℝ => field q z (x + t • EuclideanSpace.single l 1))
      (field q ((Fin.cons 0 (fun i => diffCoef q i z) : Fin (n+1) → EuclideanSpace ℂ ι) l) x)
      0 := by
  have h : HasDerivAt (fun t : ℝ => field q z (x + t • EuclideanSpace.single l 1)) _ 0 :=
    HasDerivAt.fun_sum fun c (_ : c ∈ univ) => (mode_deriv (q c) x l).const_mul (z c)
  refine h.congr_deriv ?_
  clear h
  refine Fin.cases ?_ (fun i => ?_) l
  · simp [field_apply]
  · simp only [Fin.cons_succ, field_apply, diffCoef_apply]
    exact sum_congr rfl fun c _ => by ring

theorem trial_fderiv_zero (q : ι → Fin n → ℝ) (m : ℕ) (a : ℕ → EuclideanSpace ℂ ι)
    (x : Space (n+1)) :
    fderiv ℝ (M.trial q m a) x (EuclideanSpace.single 0 1) = M.trialSlope q m a x := by
  have hd := ((M.trial_smooth q m a).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
    (EuclideanSpace.single 0 1)
  refine hd.unique ?_
  have hθ (j : ℕ) : HasDerivAt (fun t : ℝ => ((M.θ.toFun (M.local_ j
      ((x + t • EuclideanSpace.single (0 : Fin (n+1)) (1:ℝ)) 0)) : ℝ) : ℂ))
      ((M.step⁻¹ * M.θ.slope (M.local_ j (x 0)) : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => M.local_ j
        ((x + t • EuclideanSpace.single (0 : Fin (n+1)) (1:ℝ)) 0)) M.step⁻¹ 0 := by
      have h := (((hasDerivAt_id (0:ℝ)).const_add (x 0)).sub_const
        (M.origin + j * M.step)).div_const M.step
      convert h using 1
      · funext t
        simp [local_]
      · simp
    have h0 : M.local_ j ((x + (0:ℝ) • EuclideanSpace.single (0 : Fin (n+1)) (1:ℝ)) 0) =
        M.local_ j (x 0) := by simp
    have h2 := (M.θ.deriv (M.local_ j ((x + (0:ℝ) • EuclideanSpace.single
      (0 : Fin (n+1)) (1:ℝ)) 0))).comp (0:ℝ) h1
    rw [h0, mul_comm] at h2
    exact h2.ofReal_comp
  have h : HasDerivAt (fun t : ℝ => M.trial q m a (x + t • EuclideanSpace.single 0 1)) _ 0 :=
    (field_deriv q (a 0) x 0).add (HasDerivAt.fun_sum fun j (_ : j ∈ range m) =>
      (hθ j).mul (field_deriv q (a (j+1) - a j) x 0))
  refine h.congr_deriv ?_
  simp [trialSlope_apply]

theorem trial_fderiv_succ (q : ι → Fin n → ℝ) (m : ℕ) (a : ℕ → EuclideanSpace ℂ ι)
    (x : Space (n+1)) (i : Fin n) :
    fderiv ℝ (M.trial q m a) x (EuclideanSpace.single i.succ 1) =
      M.trial q m (fun j => diffCoef q i (a j)) x := by
  have hd := ((M.trial_smooth q m a).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
    (EuclideanSpace.single i.succ 1)
  refine hd.unique ?_
  have hθ (j : ℕ) (t : ℝ) : M.local_ j
      ((x + t • EuclideanSpace.single i.succ (1:ℝ)) 0) = M.local_ j (x 0) := by
    simp [(Fin.succ_ne_zero i).symm]
  have h := (field_deriv q (a 0) x i.succ).add (HasDerivAt.fun_sum fun j (_ : j ∈ range m) =>
    (field_deriv q (a (j+1) - a j) x i.succ).const_mul (M.θ.toFun (M.local_ j (x 0)) : ℂ))
  change HasDerivAt (fun t : ℝ => M.trial q m a (x + t • EuclideanSpace.single i.succ 1)) _ 0
  simp_rw [trial_apply, hθ]
  refine HasDerivAt.congr_deriv h ?_
  simp only [Fin.cons_succ, map_sub]

end Mesh

end TruthMines.Results.NeumannSlicing
