/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The actual round-sphere polar map and its Dirichlet energy

The ambient Euclidean gradient is projected orthogonally to the unit
sphere. Its squared norm splits into the radial angular derivative
and a transverse tangent-plane term, with exactly the sine-square
factor in the lower-dimensional angular energy.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open Real Set Filter
open TruthMines.Core.Geometry.SphericalRotationalAverage
open scoped RealInnerProductSpace Topology

noncomputable section

local notation "E" => EuclideanSpace ℝ

/-- The linear coordinate assembly inverse to splitCoord. -/
def joinCoordLinear (n : ℕ) : (ℝ × E (Fin n)) →ₗ[ℝ] E (Fin (n + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons p.1 fun i => p.2 i)
  map_add' p q := by
    apply WithLp.ofLp_injective 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  map_smul' r p := by
    apply WithLp.ofLp_injective 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

def joinCoordCLM (n : ℕ) : (ℝ × E (Fin n)) →L[ℝ] E (Fin (n + 1)) :=
  (joinCoordLinear n).toContinuousLinearMap

def joinCoord (n : ℕ) (a : ℝ) (y : E (Fin n)) : E (Fin (n + 1)) :=
  joinCoordCLM n (a,y)

@[simp] theorem joinCoord_zero (n : ℕ) (a : ℝ) (y : E (Fin n)) :
    joinCoord n a y 0 = a := rfl

@[simp] theorem joinCoord_succ (n : ℕ) (a : ℝ) (y : E (Fin n)) (i : Fin n) :
    joinCoord n a y i.succ = y i := rfl

theorem splitCoord_joinCoord (n : ℕ) (a : ℝ) (y : E (Fin n)) :
    splitCoord n (joinCoord n a y) = (a,y) := by
  ext
  · rfl
  · rfl

theorem joinCoord_splitCoord (n : ℕ) (x : E (Fin (n + 1))) :
    joinCoord n (splitCoord n x).1 (splitCoord n x).2 = x := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem continuous_joinCoord (n : ℕ) : Continuous (fun p : ℝ × E (Fin n) =>
    joinCoord n p.1 p.2) := (joinCoordCLM n).continuous

theorem inner_joinCoord (n : ℕ) (a b : ℝ) (y z : E (Fin n)) :
    inner ℝ (joinCoord n a y) (joinCoord n b z) = a * b + inner ℝ y z := by
  simp only [PiLp.inner_apply,Fin.sum_univ_succ,joinCoord_zero,joinCoord_succ,
    RCLike.inner_apply,conj_trivial]
  rw [mul_comm b a]

theorem norm_sq_joinCoord (n : ℕ) (a : ℝ) (y : E (Fin n)) :
    ‖joinCoord n a y‖ ^ 2 = a ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_sq_splitCoord, splitCoord_joinCoord, joinCoord_zero]

/-- Round-sphere polar coordinate vector. -/
def polarPoint (n : ℕ) (θ : ℝ) (y : E (Fin n)) : E (Fin (n + 1)) :=
  joinCoord n (Real.cos θ) (Real.sin θ • y)

def polarRadialVector (n : ℕ) (θ : ℝ) (y : E (Fin n)) : E (Fin (n + 1)) :=
  joinCoord n (-Real.sin θ) (Real.cos θ • y)

theorem continuous_polarPoint (n : ℕ) :
    Continuous (fun p : ℝ × E (Fin n) => polarPoint n p.1 p.2) :=
  (joinCoordCLM n).continuous.comp
    ((Real.continuous_cos.comp continuous_fst).prodMk
      ((Real.continuous_sin.comp continuous_fst).smul continuous_snd))

theorem continuous_polarRadialVector (n : ℕ) :
    Continuous (fun p : ℝ × E (Fin n) => polarRadialVector n p.1 p.2) :=
  (joinCoordCLM n).continuous.comp
    ((Real.continuous_sin.comp continuous_fst).neg.prodMk
      ((Real.continuous_cos.comp continuous_fst).smul continuous_snd))

theorem norm_polarPoint (n : ℕ) (θ : ℝ) {y : E (Fin n)} (hy : ‖y‖ = 1) :
    ‖polarPoint n θ y‖ = 1 := by
  have h := norm_sq_joinCoord n (Real.cos θ) (Real.sin θ • y)
  rw [norm_smul, Real.norm_eq_abs,hy,mul_one,sq_abs] at h
  unfold polarPoint
  nlinarith [Real.sin_sq_add_cos_sq θ, norm_nonneg (joinCoord n (Real.cos θ) (Real.sin θ • y))]

/-- The actual polar map into the unit sphere. -/
def polarSphere (n : ℕ) (θ : ℝ) (y : Metric.sphere (0 : E (Fin n)) 1) :
    Metric.sphere (0 : E (Fin (n + 1))) 1 :=
  ⟨polarPoint n θ y.1, by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_polarPoint n θ (by simpa only [Metric.mem_sphere,dist_zero_right] using y.2)⟩

theorem continuous_polarSphere (n : ℕ) :
    Continuous (fun p : ℝ × Metric.sphere (0 : E (Fin n)) 1 => polarSphere n p.1 p.2) :=
  ((continuous_polarPoint n).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem hasDerivAt_polarPoint (n : ℕ) (θ : ℝ) (y : E (Fin n)) :
    HasDerivAt (fun t => polarPoint n t y) (polarRadialVector n θ y) θ := by
  have h := (Real.hasDerivAt_cos θ).prodMk ((Real.hasDerivAt_sin θ).smul_const y)
  have h' := (joinCoordCLM n).hasFDerivAt.comp_hasDerivAt θ h
  simpa only [Function.comp_def, polarPoint, polarRadialVector, joinCoord] using h'

/-- The lower-dimensional test obtained by fixing the latitude. -/
def polarAngularTest (n : ℕ) (f : E (Fin (n + 1)) → ℝ) (θ : ℝ) (y : E (Fin n)) : ℝ :=
  f (polarPoint n θ y)

def polarAngularCLM (n : ℕ) (θ : ℝ) :
    E (Fin n) →L[ℝ] E (Fin (n + 1)) :=
  (joinCoordCLM n).comp
    ((0 : E (Fin n) →L[ℝ] ℝ).prod (Real.sin θ • ContinuousLinearMap.id ℝ (E (Fin n))))

theorem polarAngularCLM_apply (n : ℕ) (θ : ℝ) (v : E (Fin n)) :
    polarAngularCLM n θ v = joinCoord n 0 (Real.sin θ • v) := rfl

theorem hasFDerivAt_polarPoint_angular (n : ℕ) (θ : ℝ) (y : E (Fin n)) :
    HasFDerivAt (polarPoint n θ) (polarAngularCLM n θ) y := by
  have he : polarPoint n θ =
      fun v => joinCoord n (Real.cos θ) 0 + polarAngularCLM n θ v := by
    funext v
    unfold polarPoint
    rw [polarAngularCLM_apply]
    apply WithLp.ofLp_injective 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [he]
  exact (hasFDerivAt_const_add_iff (joinCoord n (Real.cos θ) 0)).2
    (polarAngularCLM n θ).hasFDerivAt

/-- Squared norm of the tangential gradient on the round unit sphere.
The displayed ambient extension is nonnegative everywhere; it is the
orthogonal tangent projection specifically at unit vectors. -/
def roundGradientSq {n : ℕ} (f : E (Fin n) → ℝ) (x : E (Fin n)) : ℝ :=
  ‖gradient f x - inner ℝ (gradient f x) x • x‖ ^ 2

theorem roundGradientSq_eq_quadratic {n : ℕ} (f : E (Fin n) → ℝ)
    {x : E (Fin n)} (hx : ‖x‖ = 1) :
    roundGradientSq f x = ‖gradient f x‖ ^ 2 - inner ℝ (gradient f x) x ^ 2 := by
  rw [roundGradientSq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    hx, mul_one, sq_abs, real_inner_smul_right]
  ring

theorem roundGradientSq_nonneg {n : ℕ} (f : E (Fin n) → ℝ)
    (x : E (Fin n)) : 0 ≤ roundGradientSq f x :=
  sq_nonneg _

theorem continuous_roundGradientSq {n : ℕ} {f : E (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (roundGradientSq f) := by
  unfold roundGradientSq
  have hg : Continuous (gradient f) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (E (Fin n))).symm.continuous.comp
      (hf.continuous_fderiv (by norm_num))
  have hI : Continuous (fun x : E (Fin n) => inner ℝ (gradient f x) x) :=
    hg.inner continuous_id
  have hS : Continuous (fun x : E (Fin n) => inner ℝ (gradient f x) x • x) :=
    hI.smul continuous_id
  have hD : Continuous (fun x : E (Fin n) =>
      gradient f x - inner ℝ (gradient f x) x • x) := hg.sub hS
  exact hD.norm.pow 2

def polarTransverseGradient (n : ℕ) (f : E (Fin (n + 1)) → ℝ)
    (θ : ℝ) (y : E (Fin n)) : E (Fin n) :=
  (splitCoord n (gradient f (polarPoint n θ y))).2

/-- The transverse projected-gradient norm squared, nonnegative
on the ambient extension and equal to the angular tangential energy
at unit angular vectors. -/
def polarTransverseSq (n : ℕ) (f : E (Fin (n + 1)) → ℝ)
    (θ : ℝ) (y : E (Fin n)) : ℝ :=
  ‖polarTransverseGradient n f θ y -
    inner ℝ (polarTransverseGradient n f θ y) y • y‖ ^ 2

theorem polarTransverseSq_eq_quadratic (n : ℕ) (f : E (Fin (n+1)) → ℝ)
    (θ : ℝ) (y : E (Fin n)) (hy : ‖y‖ = 1) :
    polarTransverseSq n f θ y =
      ‖polarTransverseGradient n f θ y‖ ^ 2 -
        inner ℝ (polarTransverseGradient n f θ y) y ^ 2 := by
  rw [polarTransverseSq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    hy, mul_one, sq_abs, real_inner_smul_right]
  ring

theorem gradient_polarAngularTest (n : ℕ) {f : E (Fin (n + 1)) → ℝ}
    (hf : ContDiff ℝ 1 f) (θ : ℝ) (y : E (Fin n)) :
    gradient (polarAngularTest n f θ) y = Real.sin θ • polarTransverseGradient n f θ y := by
  let x := polarPoint n θ y
  have hF := (hf.differentiable (by norm_num) x).hasFDerivAt.comp y
    (hasFDerivAt_polarPoint_angular n θ y)
  have hgrad : HasGradientAt (polarAngularTest n f θ)
      (Real.sin θ • polarTransverseGradient n f θ y) y := by
    have he : polarAngularTest n f θ = f ∘ polarPoint n θ := rfl
    rw [he, hasGradientAt_iff_hasFDerivAt]
    convert hF using 1
    ext v
    rw [ContinuousLinearMap.comp_apply, polarAngularCLM_apply,
      ← inner_gradient_left]
    change inner ℝ (Real.sin θ • polarTransverseGradient n f θ y) v =
      inner ℝ (gradient f x) (joinCoord n 0 (Real.sin θ • v))
    rw [← joinCoord_splitCoord n (gradient f x), inner_joinCoord,
      mul_zero, zero_add, real_inner_smul_left,real_inner_smul_right]
    rfl
  exact hgrad.gradient

theorem roundGradientSq_polarAngularTest (n : ℕ)
    {f : E (Fin (n + 1)) → ℝ} (hf : ContDiff ℝ 1 f) (θ : ℝ) (y : E (Fin n)) (hy : ‖y‖ = 1) :
    roundGradientSq (polarAngularTest n f θ) y =
      Real.sin θ ^ 2 * polarTransverseSq n f θ y := by
  rw [roundGradientSq_eq_quadratic _ hy, gradient_polarAngularTest n hf,
    polarTransverseSq_eq_quadratic n f θ y hy,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left, mul_pow]
  ring

theorem deriv_polarRadialTest (n : ℕ) {f : E (Fin (n + 1)) → ℝ}
    (hf : ContDiff ℝ 1 f) (θ : ℝ) (y : E (Fin n)) :
    deriv (fun t => f (polarPoint n t y)) θ =
      inner ℝ (gradient f (polarPoint n θ y)) (polarRadialVector n θ y) := by
  have h := (hf.differentiable (by norm_num) (polarPoint n θ y)).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_polarPoint n θ y)
  have hd : deriv (fun t => f (polarPoint n t y)) θ =
      fderiv ℝ f (polarPoint n θ y) (polarRadialVector n θ y) := by
    simpa only [Function.comp_def] using h.deriv
  rw [hd, inner_gradient_left]

/-- Exact Dirichlet-energy identity in round polar coordinates. -/
theorem roundGradientSq_polarPoint (n : ℕ) {f : E (Fin (n + 1)) → ℝ}
    (hf : ContDiff ℝ 1 f) (θ : ℝ) (y : E (Fin n)) (hy : ‖y‖ = 1) :
    roundGradientSq f (polarPoint n θ y) =
      deriv (fun t => f (polarPoint n t y)) θ ^ 2 + polarTransverseSq n f θ y := by
  let g := gradient f (polarPoint n θ y)
  rw [roundGradientSq_eq_quadratic f (norm_polarPoint n θ hy), deriv_polarRadialTest n hf,
    polarTransverseSq_eq_quadratic n f θ y hy]
  change ‖g‖ ^ 2 - inner ℝ g (joinCoord n (Real.cos θ) (Real.sin θ • y)) ^ 2 =
    inner ℝ g (joinCoord n (-Real.sin θ) (Real.cos θ • y)) ^ 2 +
      (‖(splitCoord n g).2‖ ^ 2 - inner ℝ (splitCoord n g).2 y ^ 2)
  rw [norm_sq_splitCoord n g, ← joinCoord_splitCoord n g]
  simp only [inner_joinCoord,splitCoord_joinCoord,joinCoord_zero,real_inner_smul_right]
  have htrig := Real.sin_sq_add_cos_sq θ
  linear_combination -(((splitCoord n g).1) ^ 2 + inner ℝ (splitCoord n g).2 y ^ 2) * htrig

end
end TruthMines.Core.Probability.VonMisesFisher
