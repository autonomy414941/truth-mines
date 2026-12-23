module

public import TruthMines.NoSlipInviscidLimit.Euler
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The momentum equation in vorticity form

For a velocity `rotGrad φ` the momentum equation at a fixed time is tested with fields `rotGrad Θ`
whose stream function vanishes on the boundary together with its gradient. Pressure and kinetic
energy drop out, and only products with the vorticity `lap φ` remain.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff Laplacian RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

/-- The partial derivative `∂ᵢ f`. -/
def pd (i : Fin 2) (f : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ f x (unit i)

/-- The planar Laplacian. The Laplacian of a stream function is the vorticity. -/
def lap (f : Plane → ℝ) (x : Plane) : ℝ := pd 0 (pd 0 f) x + pd 1 (pd 1 f) x

section Partial

variable {f g : Plane → ℝ}

theorem contDiff_pd (i : Fin 2) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem contDiff_lap (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  (contDiff_pd 0 (contDiff_pd 0 hf)).add (contDiff_pd 1 (contDiff_pd 1 hf))

theorem pd_add (i : Fin 2) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  have h := fderiv_add ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)
  rw [pd, show (fun y => f y + g y) = f + g from rfl, h, add_apply, pd, pd]

theorem pd_mul (i : Fin 2) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    pd i (fun y => f y * g y) x = f x * pd i g x + g x * pd i f x := by
  have h := fderiv_mul ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)
  rw [pd, show (fun y => f y * g y) = f * g from rfl, h]
  simp [pd]

theorem pd_neg (i : Fin 2) (f : Plane → ℝ) (x : Plane) : pd i (fun y => -f y) x = -pd i f x := by
  rw [pd, fderiv_fun_neg, neg_apply, pd]

theorem pd_comp (i : Fin 2) {Γ : ℝ → ℝ} (hΓ : ContDiff ℝ ∞ Γ) (hf : ContDiff ℝ ∞ f) (x : Plane) :
    pd i (fun y => Γ (f y)) x = deriv Γ (f x) * pd i f x := by
  have h1 : HasDerivAt Γ (deriv Γ (f x)) (f x) := ((hΓ.differentiable (by simp)) _).hasDerivAt
  have h2 := h1.comp_hasFDerivAt x ((hf.differentiable (by simp)) x).hasFDerivAt
  rw [pd, show (fun y => Γ (f y)) = Γ ∘ f from rfl, h2.fderiv]
  simp [pd]

theorem pd_pd_eq (i j : Fin 2) (hf : ContDiff ℝ ∞ f) (x : Plane) :
    pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (unit i) (unit j) := by
  have h : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x).hasFDerivAt
  have h2 := (ContinuousLinearMap.apply ℝ ℝ (unit j)).hasFDerivAt.comp x h
  rw [pd, show pd j f = (ContinuousLinearMap.apply ℝ ℝ (unit j)) ∘ fderiv ℝ f from rfl, h2.fderiv]
  simp

theorem pd_comm (i j : Fin 2) (hf : ContDiff ℝ ∞ f) : pd i (pd j f) = pd j (pd i f) := by
  funext x
  rw [pd_pd_eq i j hf, pd_pd_eq j i hf]
  exact second_fderiv_symm hf x _ _

theorem lap_pd (i : Fin 2) (hf : ContDiff ℝ ∞ f) (x : Plane) : lap (pd i f) x = pd i (lap f) x := by
  have h : pd i (lap f) x = pd i (pd 0 (pd 0 f)) x + pd i (pd 1 (pd 1 f)) x :=
    pd_add i (contDiff_pd 0 (contDiff_pd 0 hf)) (contDiff_pd 1 (contDiff_pd 1 hf)) x
  rw [h, lap, pd_comm 0 i hf, pd_comm 1 i hf, pd_comm 0 i (contDiff_pd 0 hf),
    pd_comm 1 i (contDiff_pd 1 hf)]

theorem laplacian_eq_lap (hf : ContDiff ℝ ∞ f) (x : Plane) : Δ f x = lap f x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ), lap,
    pd_pd_eq 0 0 hf, pd_pd_eq 1 1 hf]
  simp [Fin.sum_univ_two, iteratedFDeriv_two_apply]

theorem rotGrad_apply_zero (f : Plane → ℝ) (x : Plane) : rotGrad f x 0 = -pd 1 f x := by
  simp [rotGrad, pd]

theorem rotGrad_apply_one (f : Plane → ℝ) (x : Plane) : rotGrad f x 1 = pd 0 f x := by
  simp [rotGrad, pd]

/-- The Laplacian of a rotated gradient is the rotated gradient of the vorticity. -/
theorem laplacian_rotGrad (hf : ContDiff ℝ ∞ f) (x : Plane) :
    Δ (rotGrad f) x = rotGrad (lap f) x := by
  have hr : ContDiff ℝ ∞ (rotGrad f) := contDiff_rotGrad hf
  have h : ∀ i : Fin 2, Δ (rotGrad f) x i = Δ (fun y => rotGrad f y i) x := fun i =>
    ((hr.of_le (by norm_num)).contDiffAt.laplacian_CLM_comp_left
      (l := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ))).symm
  ext i
  rw [h i]
  fin_cases i
  · simp only [Fin.zero_eta, rotGrad_apply_zero]
    rw [laplacian_eq_lap (contDiff_pd 1 hf).neg, lap, ← lap_pd 1 hf, lap]
    rw [show pd 0 (fun y => -pd 1 f y) = fun y => -pd 0 (pd 1 f) y from
      funext fun y => pd_neg 0 _ y, show pd 1 (fun y => -pd 1 f y) = fun y => -pd 1 (pd 1 f) y from
      funext fun y => pd_neg 1 _ y, pd_neg, pd_neg]
    ring
  · simp only [Fin.mk_one, rotGrad_apply_one]
    rw [laplacian_eq_lap (contDiff_pd 0 hf), lap_pd 0 hf]

theorem fderiv_apply_eq (q : Plane → ℝ) (x v : Plane) :
    fderiv ℝ q x v = v 0 * pd 0 q x + v 1 * pd 1 q x := by
  have hv : v = v 0 • unit 0 + v 1 • unit 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  rfl

theorem inner_eq (v w : Plane) : ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The advection term is a gradient plus the vortex force. -/
theorem inner_advection_rotGrad (hf : ContDiff ℝ ∞ f) (g : Plane → ℝ) (x : Plane) :
    ⟪fderiv ℝ (rotGrad f) x (rotGrad f x), rotGrad g x⟫ =
      fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad f z‖ ^ 2) x (rotGrad g x) -
        lap f x * fderiv ℝ f x (rotGrad g x) := by
  have h1 : ∀ v : Plane, fderiv ℝ (rotGrad f) x v 0 = -(v 0 * pd 0 (pd 1 f) x + v 1 * pd 1 (pd 1 f) x)
      ∧ fderiv ℝ (rotGrad f) x v 1 = v 0 * pd 0 (pd 0 f) x + v 1 * pd 1 (pd 0 f) x := by
    intro v
    rw [fderiv_rotGrad hf, ContinuousLinearMap.comp_apply, rot_apply]
    have h2 : ∀ j : Fin 2, fderiv ℝ (fderiv ℝ f) x v (unit j) =
        v 0 * pd 0 (pd j f) x + v 1 * pd 1 (pd j f) x := by
      intro j
      rw [← fderiv_apply_eq (pd j f) x v]
      have h : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
        (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x).hasFDerivAt
      have h3 := (ContinuousLinearMap.apply ℝ ℝ (unit j)).hasFDerivAt.comp x h
      rw [show pd j f = (ContinuousLinearMap.apply ℝ ℝ (unit j)) ∘ fderiv ℝ f from rfl, h3.fderiv]
      simp
    rw [h2 0, h2 1]
    constructor <;> simp
  rw [fderiv_half_norm_sq (contDiff_rotGrad hf), inner_eq, inner_eq, fderiv_apply_eq f,
    (h1 _).1, (h1 _).2, (h1 _).1, (h1 _).2]
  simp only [rotGrad_apply_zero, rotGrad_apply_one, lap]
  rw [pd_comm 1 0 hf]
  ring

end Partial

variable (Ω : SmoothDomain)

/-- The integral of a partial derivative of a function that vanishes on the boundary. -/
theorem integral_pd_carrier (i : Fin 2) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hzero : ∀ z, Ω.ρ z = 0 → f z = 0) : ∫ x in Ω.carrier, pd i f x = 0 := by
  have hc : ∀ j : Fin 2, ContDiff ℝ ∞ fun y : Plane => y j := fun j =>
    (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).contDiff
  have hd : ∀ (j k : Fin 2) (x : Plane), pd j (fun y : Plane => y k) x = if k = j then 1 else 0 := by
    intro j k x
    rw [pd, show (fun y : Plane => y k) = (EuclideanSpace.proj k : Plane →L[ℝ] ℝ) from rfl,
      ContinuousLinearMap.fderiv]
    simp
  fin_cases i
  · have h := integral_fderiv_rotGrad_carrier Ω hf hzero (hc 1)
    simpa [fderiv_apply_eq (fun y : Plane => y 1), hd, rotGrad_apply_zero, rotGrad_apply_one]
      using h
  · have h := integral_fderiv_rotGrad_carrier Ω hf hzero (hc 0)
    have h2 : ∀ x, fderiv ℝ (fun y : Plane => y 0) x (rotGrad f x) = -pd 1 f x := by
      intro x
      rw [fderiv_apply_eq (fun y : Plane => y 0), hd, hd, rotGrad_apply_zero]
      simp
    simp_rw [h2] at h
    rw [integral_neg, neg_eq_zero] at h
    exact h

/-- Stream functions of no-slip fields: smooth, and vanishing on the boundary together with the
gradient. -/
structure IsNoSlipStream (φ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  zero : ∀ z, Ω.ρ z = 0 → φ z = 0
  grad_zero : ∀ z, Ω.ρ z = 0 → fderiv ℝ φ z = 0

/-- Green's identity for a no-slip stream function. -/
theorem integral_grad_mul_grad {f Θ : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hΘ : IsNoSlipStream Ω Θ) :
    ∫ x in Ω.carrier, (pd 0 f x * pd 0 Θ x + pd 1 f x * pd 1 Θ x) =
      -∫ x in Ω.carrier, f x * lap Θ x := by
  have h1 : ∀ i : Fin 2, ∫ x in Ω.carrier, pd i (fun y => f y * pd i Θ y) x = 0 := fun i =>
    integral_pd_carrier Ω i (hf.mul (contDiff_pd i hΘ.smooth)) fun z hz => by
      rw [pd, hΘ.grad_zero z hz]
      simp
  have hc : ∀ i : Fin 2, Integrable (fun x => pd i (fun y => f y * pd i Θ y) x)
      (volume.restrict Ω.carrier) := fun i => integrable_carrier_of_continuous Ω
    (contDiff_pd i (hf.mul (contDiff_pd i hΘ.smooth))).continuous
  have hl : Integrable (fun x => f x * lap Θ x) (volume.restrict Ω.carrier) :=
    integrable_carrier_of_continuous Ω (hf.mul (contDiff_lap hΘ.smooth)).continuous
  have h2 : ∀ x, pd 0 f x * pd 0 Θ x + pd 1 f x * pd 1 Θ x =
      pd 0 (fun y => f y * pd 0 Θ y) x + pd 1 (fun y => f y * pd 1 Θ y) x - f x * lap Θ x := by
    intro x
    rw [pd_mul 0 hf (contDiff_pd 0 hΘ.smooth), pd_mul 1 hf (contDiff_pd 1 hΘ.smooth), lap]
    ring
  have h3 : ∫ x in Ω.carrier, (pd 0 (fun y => f y * pd 0 Θ y) x +
      pd 1 (fun y => f y * pd 1 Θ y) x) = 0 := by
    rw [integral_add (hc 0) (hc 1), h1, h1, add_zero]
  have h4 := integral_sub ((hc 0).add (hc 1)) hl
  simp only [Pi.add_apply] at h4
  simp_rw [h2]
  rw [h4, h3, zero_sub]

/-- The acceleration prescribed by the momentum equation for the velocity `rotGrad φ` and the
pressure `q`. -/
def acceleration (ν : ℝ) (φ q : Plane → ℝ) (x : Plane) : Plane :=
  ν • Δ (rotGrad φ) x - fderiv ℝ (rotGrad φ) x (rotGrad φ x) - gradient q x

theorem acceleration_eq (ν : ℝ) {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (q : Plane → ℝ) (x : Plane) :
    acceleration ν φ q x =
      ν • rotGrad (lap φ) x - fderiv ℝ (rotGrad φ) x (rotGrad φ x) - gradient q x := by
  rw [acceleration, laplacian_rotGrad hφ]

theorem continuous_acceleration (ν : ℝ) {φ q : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hq : ContDiff ℝ ∞ q) : Continuous (acceleration ν φ q) := by
  rw [show acceleration ν φ q = fun x => ν • rotGrad (lap φ) x -
    fderiv ℝ (rotGrad φ) x (rotGrad φ x) - gradient q x from funext (acceleration_eq ν hφ q)]
  have h1 := (contDiff_rotGrad (contDiff_lap hφ)).continuous
  have h2 := contDiff_rotGrad hφ
  have h3 : Continuous fun x => gradient q x :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hq.continuous_fderiv (by simp))
  exact ((h1.const_smul ν).sub ((h2.continuous_fderiv (by simp)).clm_apply h2.continuous)).sub h3

/-- **Vorticity form of the momentum equation**, tested with a no-slip field. -/
theorem integral_inner_acceleration (ν : ℝ) {φ q Θ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hq : ContDiff ℝ ∞ q) (hΘ : IsNoSlipStream Ω Θ) :
    ∫ x in Ω.carrier, ⟪acceleration ν φ q x, rotGrad Θ x⟫ =
      ∫ x in Ω.carrier, (lap φ x * fderiv ℝ φ x (rotGrad Θ x) - ν * (lap φ x * lap Θ x)) := by
  have hu := contDiff_rotGrad hφ
  have hw := contDiff_rotGrad hΘ.smooth
  have hω := contDiff_lap hφ
  have hB : ContDiff ℝ ∞ fun z => (1 / 2 : ℝ) * ‖rotGrad φ z‖ ^ 2 :=
    contDiff_const.mul (hu.norm_sq ℝ)
  have hpoint : ∀ x, ⟪acceleration ν φ q x, rotGrad Θ x⟫ =
      ν * (pd 0 (lap φ) x * pd 0 Θ x + pd 1 (lap φ) x * pd 1 Θ x) +
        lap φ x * fderiv ℝ φ x (rotGrad Θ x) -
        fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad φ z‖ ^ 2) x (rotGrad Θ x) -
        fderiv ℝ q x (rotGrad Θ x) := by
    intro x
    rw [acceleration_eq ν hφ, inner_sub_left, inner_sub_left, inner_advection_rotGrad hφ,
      inner_gradient_left, inner_smul_left, inner_eq]
    simp only [rotGrad_apply_zero, rotGrad_apply_one, conj_trivial]
    ring
  have i1 : Integrable (fun x => ν * (pd 0 (lap φ) x * pd 0 Θ x + pd 1 (lap φ) x * pd 1 Θ x))
      (volume.restrict Ω.carrier) := integrable_carrier_of_continuous Ω
    (continuous_const.mul (((contDiff_pd 0 hω).mul (contDiff_pd 0 hΘ.smooth)).add
      ((contDiff_pd 1 hω).mul (contDiff_pd 1 hΘ.smooth))).continuous)
  have i2 : Integrable (fun x => lap φ x * fderiv ℝ φ x (rotGrad Θ x))
      (volume.restrict Ω.carrier) := integrable_carrier_of_continuous Ω
    (hω.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply hw.continuous))
  have i3 : Integrable (fun x => fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad φ z‖ ^ 2) x
      (rotGrad Θ x)) (volume.restrict Ω.carrier) := integrable_carrier_of_continuous Ω
    ((hB.continuous_fderiv (by simp)).clm_apply hw.continuous)
  have i4 : Integrable (fun x => fderiv ℝ q x (rotGrad Θ x)) (volume.restrict Ω.carrier) :=
    integrable_carrier_of_continuous Ω ((hq.continuous_fderiv (by simp)).clm_apply hw.continuous)
  have i5 : Integrable (fun x => ν * (lap φ x * lap Θ x)) (volume.restrict Ω.carrier) :=
    integrable_carrier_of_continuous Ω
      (continuous_const.mul (hω.mul (contDiff_lap hΘ.smooth)).continuous)
  have i12 := i1.add i2
  simp_rw [hpoint]
  rw [show ∫ x in Ω.carrier, (ν * (pd 0 (lap φ) x * pd 0 Θ x + pd 1 (lap φ) x * pd 1 Θ x) +
        lap φ x * fderiv ℝ φ x (rotGrad Θ x) -
        fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad φ z‖ ^ 2) x (rotGrad Θ x) -
        fderiv ℝ q x (rotGrad Θ x)) =
      (∫ x in Ω.carrier, ν * (pd 0 (lap φ) x * pd 0 Θ x + pd 1 (lap φ) x * pd 1 Θ x)) +
        (∫ x in Ω.carrier, lap φ x * fderiv ℝ φ x (rotGrad Θ x)) -
        (∫ x in Ω.carrier, fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad φ z‖ ^ 2) x (rotGrad Θ x)) -
        ∫ x in Ω.carrier, fderiv ℝ q x (rotGrad Θ x) from by
      refine (integral_sub (i12.sub i3) i4).trans ?_
      congr 1
      refine (integral_sub i12 i3).trans ?_
      congr 1
      exact integral_add i1 i2]
  rw [integral_fderiv_rotGrad_carrier Ω hΘ.smooth hΘ.zero hB,
    integral_fderiv_rotGrad_carrier Ω hΘ.smooth hΘ.zero hq, integral_sub i2 i5,
    integral_const_mul, integral_const_mul, integral_grad_mul_grad Ω hω hΘ]
  ring

end TruthMines.NoSlipInviscidLimit
