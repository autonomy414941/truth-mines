module

public import TruthMines.NoSlipInviscidLimit.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

/-!
# Calculus of rotated gradients

Elementary facts on `rotGrad`: it is a fixed linear image of the derivative, it is divergence-free,
and it is orthogonal to gradients when the stream function has compact support.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

/-- Rotation of a covector, so that `rotGrad f x = rot (fderiv ℝ f x)`. -/
def rot : (Plane →L[ℝ] ℝ) →L[ℝ] Plane :=
  (ContinuousLinearMap.apply ℝ ℝ (unit 0)).smulRight (unit 1) -
    (ContinuousLinearMap.apply ℝ ℝ (unit 1)).smulRight (unit 0)

theorem rot_apply (L : Plane →L[ℝ] ℝ) : rot L = L (unit 0) • unit 1 - L (unit 1) • unit 0 := by
  simp [rot]

theorem rotGrad_eq (f : Plane → ℝ) (x : Plane) : rotGrad f x = rot (fderiv ℝ f x) := by
  ext i
  fin_cases i <;> simp [rotGrad, rot_apply]

theorem rotGrad_eq_comp (f : Plane → ℝ) : rotGrad f = fun x => rot (fderiv ℝ f x) :=
  funext (rotGrad_eq f)

theorem contDiff_rotGrad {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rotGrad f) := by
  rw [rotGrad_eq_comp]
  exact rot.contDiff.comp (hf.fderiv_right (by simp))

theorem contDiff_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → Plane → F}
    (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) (t : ℝ) : ContDiff ℝ ∞ (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → Plane → F}
    (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) (x : Plane) :
    ContDiff ℝ ∞ (fun t => f t x) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

/-- Joint smoothness of the spatial derivative of a time-dependent function. -/
theorem contDiff_fderiv_param {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Plane → F} (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) :
    ContDiff ℝ ∞ fun z : ℝ × Plane => fderiv ℝ (f z.1) z.2 := by
  have h : ContDiff ℝ ∞ (Function.uncurry fun (z : ℝ × Plane) (y : Plane) => f z.1 y) :=
    hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact ContDiff.fderiv (f := fun (z : ℝ × Plane) (y : Plane) => f z.1 y) h contDiff_snd (by simp)

/-- Joint smoothness of the time derivative of a time-dependent function. -/
theorem contDiff_deriv_param {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Plane → F} (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) :
    ContDiff ℝ ∞ fun z : ℝ × Plane => deriv (fun s => f s z.2) z.1 := by
  have h : ContDiff ℝ ∞ (Function.uncurry fun (z : ℝ × Plane) (s : ℝ) => f s z.2) :=
    hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have h' := ContDiff.fderiv (f := fun (z : ℝ × Plane) (s : ℝ) => f s z.2) h
    (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := Plane)) (m := ∞) (n := ∞) (by simp)
  exact h'.clm_apply contDiff_const

theorem contDiff_rotGrad_param {ψ : ℝ → Plane → ℝ}
    (hψ : ContDiff ℝ ∞ fun z : ℝ × Plane => ψ z.1 z.2) :
    ContDiff ℝ ∞ fun z : ℝ × Plane => rotGrad (ψ z.1) z.2 := by
  simp_rw [rotGrad_eq]
  exact rot.contDiff.comp (contDiff_fderiv_param hψ)

theorem rotGrad_add {f g : Plane → ℝ} {x : Plane} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    rotGrad (fun y => f y + g y) x = rotGrad f x + rotGrad g x := by
  simp only [rotGrad_eq]
  rw [show (fun y => f y + g y) = f + g from rfl, fderiv_add hf hg, map_add]

theorem rotGrad_mul {a f : Plane → ℝ} {x : Plane} (ha : DifferentiableAt ℝ a x)
    (hf : DifferentiableAt ℝ f x) :
    rotGrad (fun y => a y * f y) x = a x • rotGrad f x + f x • rotGrad a x := by
  simp only [rotGrad_eq]
  rw [show (fun y => a y * f y) = a * f from rfl, fderiv_mul ha hf, map_add, map_smul, map_smul]

theorem fderiv_rotGrad {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x : Plane) :
    fderiv ℝ (rotGrad f) x = rot.comp (fderiv ℝ (fderiv ℝ f) x) := by
  rw [rotGrad_eq_comp]
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  exact (rot.hasFDerivAt.comp x h.hasFDerivAt).fderiv

theorem norm_fderiv_rotGrad_le {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x : Plane) :
    ‖fderiv ℝ (rotGrad f) x‖ ≤ ‖rot‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [fderiv_rotGrad hf]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ f), norm_iteratedFDeriv_fderiv]

theorem second_fderiv_symm {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x v w : Plane) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

theorem divergence_rotGrad {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x : Plane) :
    divergence (rotGrad f) x = 0 := by
  simp only [divergence, fderiv_rotGrad hf, Fin.sum_univ_two, ContinuousLinearMap.comp_apply,
    rot_apply]
  have h := second_fderiv_symm hf x (unit 0) (unit 1)
  simp [h]

/-- A velocity field with compactly supported stream function is orthogonal to gradients. -/
theorem integral_fderiv_rotGrad {f q : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hq : ContDiff ℝ ∞ q) :
    ∫ x, fderiv ℝ q x (rotGrad f x) = 0 := by
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hDq : ContDiff ℝ ∞ (fderiv ℝ q) := hq.fderiv_right (by simp)
  have hDDq : Continuous (fderiv ℝ (fderiv ℝ q)) := hDq.continuous_fderiv (by simp)
  have hcf : HasCompactSupport (fderiv ℝ f) := hc.fderiv ℝ
  have key : ∀ v w : Plane, ∫ x, fderiv ℝ q x w * fderiv ℝ f x v =
      -∫ x, fderiv ℝ (fderiv ℝ q) x v w * f x := by
    intro v w
    have hg : ∀ x, HasFDerivAt (fun y => fderiv ℝ q y w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ q) x)) x := fun x =>
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
        ((hDq.differentiable (by simp)) x).hasFDerivAt
    have hg' : ∀ x, fderiv ℝ (fun y => fderiv ℝ q y w) x v = fderiv ℝ (fderiv ℝ q) x v w := by
      intro x
      rw [(hg x).fderiv]
      simp
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure Plane)) (f := fun y => fderiv ℝ q y w) (g := f) (v := v)
      ?_ ?_ ?_ (fun x _ => (hg x).differentiableAt) (fun x _ => (hf.differentiable (by simp)) x)
    · simpa only [hg'] using h
    · simp only [hg']
      refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
      exact ((hDDq.clm_apply continuous_const).clm_apply continuous_const).mul hf.continuous
    · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (hDq.continuous.clm_apply continuous_const).mul (hDf.clm_apply continuous_const)
      · exact (hcf.comp_left (g := fun L : Plane →L[ℝ] ℝ => L v) (by simp)).mul_left
    · refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
      exact (hDq.continuous.clm_apply continuous_const).mul hf.continuous
  have hint : ∀ v w : Plane, Integrable (fun x => fderiv ℝ q x w * fderiv ℝ f x v) := by
    intro v w
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hDq.continuous.clm_apply continuous_const).mul (hDf.clm_apply continuous_const)
    · exact (hcf.comp_left (g := fun L : Plane →L[ℝ] ℝ => L v) (by simp)).mul_left
  have hsplit : ∀ x, fderiv ℝ q x (rotGrad f x) =
      fderiv ℝ q x (unit 1) * fderiv ℝ f x (unit 0) -
        fderiv ℝ q x (unit 0) * fderiv ℝ f x (unit 1) := by
    intro x
    rw [rotGrad_eq, rot_apply, map_sub, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  simp_rw [hsplit]
  rw [integral_sub (hint _ _) (hint _ _), key, key]
  have : ∀ x, fderiv ℝ (fderiv ℝ q) x (unit 0) (unit 1) =
      fderiv ℝ (fderiv ℝ q) x (unit 1) (unit 0) := fun x => second_fderiv_symm hq x _ _
  simp_rw [this]
  ring

/-- Time and space derivatives of a smooth time-dependent function commute. -/
theorem hasDerivAt_fderiv_param {f : ℝ → Plane → ℝ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) (t : ℝ) (x : Plane) :
    HasDerivAt (fun s => fderiv ℝ (f s) x) (fderiv ℝ (fun y => deriv (fun s => f s y) t) x) t := by
  let Φ : ℝ × Plane → ℝ := fun z => f z.1 z.2
  have hΦ : ContDiff ℝ ∞ Φ := hf
  have hΦD : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
  have hD : ∀ z, HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) z) z := fun z =>
    ((hΦD.differentiable (by simp)) z).hasFDerivAt
  have h1 : ∀ s, fderiv ℝ (f s) x =
      (fderiv ℝ Φ (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane) := by
    intro s
    exact (((hΦ.differentiable (by simp)) (s, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right s x)).fderiv
  have h2 : ∀ y, deriv (fun s => f s y) t = fderiv ℝ Φ (t, y) (1, 0) := by
    intro y
    have h := ((hΦ.differentiable (by simp)) (t, y)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    exact h.deriv
  have h3 : HasDerivAt (fun s => fderiv ℝ Φ (s, x)) (fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0)) t :=
    (hD (t, x)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have h4 : HasFDerivAt (fun y => fderiv ℝ Φ (t, y) (1, 0))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Plane))).comp
        ((fderiv ℝ (fderiv ℝ Φ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane))) x :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Plane))).hasFDerivAt.comp x
      ((hD (t, x)).comp x (hasFDerivAt_prodMk_right t x))
  have hsymm : IsSymmSndFDerivAt ℝ Φ (t, x) := hΦ.contDiffAt.isSymmSndFDerivAt (by simp)
  have h5 : fderiv ℝ (fun y => deriv (fun s => f s y) t) x =
      (fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ Plane) := by
    simp_rw [h2]
    rw [h4.fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact hsymm.eq _ _
  rw [h5]
  simp_rw [h1]
  exact ((ContinuousLinearMap.compL ℝ Plane (ℝ × Plane) ℝ).flip
    (ContinuousLinearMap.inr ℝ ℝ Plane)).hasFDerivAt.comp_hasDerivAt t h3

theorem hasDerivAt_rotGrad_param {f : ℝ → Plane → ℝ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) (t : ℝ) (x : Plane) :
    HasDerivAt (fun s => rotGrad (f s) x) (rotGrad (fun y => deriv (fun s => f s y) t) x) t := by
  simp only [rotGrad_eq]
  exact rot.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_fderiv_param hf t x)

end TruthMines.NoSlipInviscidLimit
