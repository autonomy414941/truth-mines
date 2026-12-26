/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Horizontal lift and its curvature in a stationary bundle chart

In a local fibre coordinate `s` the horizontal space is the kernel of
`ds − A`. Its failure to be tangent to a hypersurface is computed using the
actual Lie bracket. Vertical differentiation nevertheless annihilates pullbacks
from the orbit space. These are distinct assertions.
-/
@[expose] public noncomputable section
open scoped ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
namespace HorizontalLift

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The field marking the horizontal copy of a vector field in the given chart. -/
def lift (A : E → E →L[ℝ] ℝ) (X : E → E) (p : ℝ × E) : ℝ × E :=
  (A p.2 (X p.2), X p.2)

/-- The curvature two-form evaluated on base vectors; this is the ordinary
exterior derivative of the scalar connection potential in linear coordinates. -/
def twist (A : E → E →L[ℝ] ℝ) (p u v : E) : ℝ :=
  fderiv ℝ A p u v - fderiv ℝ A p v u

/-- No choice of horizontal integral manifold is made. The usual lapse
and shift in the nonintegrable horizontal splitting, in the convention
Y=N n+lift X. The stationary field need not be orthogonal to the
horizontal spaces (and need not be timelike). -/
def stationaryPair (A : E →L[ℝ] ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ)
    (N : ℝ) (X : E) (u v : ℝ × E) : ℝ :=
  h (u.2 + (u.1 - A u.2) • X) (v.2 + (v.1 - A v.2) • X) -
    N ^ 2 * (u.1 - A u.2) * (v.1 - A v.2)

theorem horizontal_isometry (A : E →L[ℝ] ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ)
    (N : ℝ) (X u v : E) : stationaryPair A h N X (A u,u) (A v,v) = h u v := by
  simp [stationaryPair]

/-- The stationary field has the actual covariant shift on horizontal
vectors. In particular a nonzero shift is allowed. -/
theorem stationary_shift_pair (A : E →L[ℝ] ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ)
    (N : ℝ) (X v : E) : stationaryPair A h N X (1,0) (A v,v) = h X v := by
  simp [stationaryPair]

/-- The pointwise unit normal to the horizontal three-space, distinct
from the stationary field when the shift is nonzero. -/
def horizontalNormal (A : E →L[ℝ] ℝ) (N : ℝ) (X : E) : ℝ × E :=
  N⁻¹ • ((1,0) - (A X,X))

theorem stationary_decomposition (A : E →L[ℝ] ℝ) (N : ℝ) (X : E) (hN : N ≠ 0) :
    (1,0) = N • horizontalNormal A N X + (A X,X) := by
  simp [horizontalNormal,smul_smul,hN]

private theorem normal_defect (A : E →L[ℝ] ℝ) (N : ℝ) (X : E) :
    (horizontalNormal A N X).1 - A (horizontalNormal A N X).2 = N⁻¹ := by
  simp [horizontalNormal,smul_eq_mul]
  ring

private theorem normal_spatial (A : E →L[ℝ] ℝ) (N : ℝ) (X : E) :
    (horizontalNormal A N X).2 +
      ((horizontalNormal A N X).1 - A (horizontalNormal A N X).2) • X = 0 := by
  rw [normal_defect]
  simp [horizontalNormal,smul_neg]

theorem normal_horizontal_orthogonal (A : E →L[ℝ] ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ)
    (N : ℝ) (X v : E) : stationaryPair A h N X (horizontalNormal A N X) (A v,v) = 0 := by
  simp [stationaryPair,normal_spatial]

theorem normal_timelike_unit (A : E →L[ℝ] ℝ) (h : E →L[ℝ] E →L[ℝ] ℝ)
    (N : ℝ) (X : E) (hN : N ≠ 0) :
    stationaryPair A h N X (horizontalNormal A N X) (horizontalNormal A N X) = -1 := by
  unfold stationaryPair
  rw [normal_spatial,normal_defect]
  simp only [map_zero,zero_apply,zero_sub]
  field_simp [hN]

private theorem fderiv_lift (A : E → E →L[ℝ] ℝ) (X : E → E) (p u : ℝ × E)
    (hA : DifferentiableAt ℝ A p.2) (hX : DifferentiableAt ℝ X p.2) :
    fderiv ℝ (lift A X) p u =
      (A p.2 (fderiv ℝ X p.2 u.2) + fderiv ℝ A p.2 u.2 (X p.2),
        fderiv ℝ X p.2 u.2) := by
  have hπ : HasFDerivAt (@Prod.snd ℝ E) (ContinuousLinearMap.snd ℝ ℝ E) p :=
    hasFDerivAt_snd
  have H := ((hA.hasFDerivAt.clm_apply hX.hasFDerivAt).prodMk hX.hasFDerivAt).comp p hπ
  change fderiv ℝ ((fun x : E => (A x (X x), X x)) ∘ Prod.snd) p u = _
  rw [H.fderiv]
  rfl

/-- The vertical term is an output of the Lie bracket, not an assumed
torsion tensor. Its sign corresponds to the convention `ds − A`. -/
theorem bracket_lift (A : E → E →L[ℝ] ℝ) (X Y : E → E) (p : ℝ × E)
    (hA : DifferentiableAt ℝ A p.2) (hX : DifferentiableAt ℝ X p.2)
    (hY : DifferentiableAt ℝ Y p.2) :
    VectorField.lieBracket ℝ (lift A X) (lift A Y) p =
      lift A (VectorField.lieBracket ℝ X Y) p + (twist A p.2 (X p.2) (Y p.2),0) := by
  unfold VectorField.lieBracket
  rw [fderiv_lift A Y p _ hA hY, fderiv_lift A X p _ hA hX]
  apply Prod.ext
  · change _ - _ = A p.2 (_ - _) + (_ - _)
    rw [map_sub]
    dsimp [lift]
    ring
  · simp [lift]

/-- Twist prevents involutivity precisely when it does not vanish on the
chosen pair. -/
theorem bracket_horizontal_iff (A : E → E →L[ℝ] ℝ) (X Y : E → E) (p : ℝ × E)
    (hA : DifferentiableAt ℝ A p.2) (hX : DifferentiableAt ℝ X p.2)
    (hY : DifferentiableAt ℝ Y p.2) :
    let b := VectorField.lieBracket ℝ (lift A X) (lift A Y) p
    b.1 = A p.2 b.2 ↔ twist A p.2 (X p.2) (Y p.2) = 0 := by
  dsimp only
  rw [bracket_lift A X Y p hA hX hY]
  simp [lift]

/-- Basic spinors differentiate along the lifted field as on the quotient. -/
theorem basic_derivative (ψ : E → F) (p u : ℝ × E) (hψ : DifferentiableAt ℝ ψ p.2) :
    fderiv ℝ (ψ ∘ Prod.snd : ℝ × E → F) p u = fderiv ℝ ψ p.2 u.2 := by
  rw [(hψ.hasFDerivAt.comp p hasFDerivAt_snd).fderiv]
  rfl

theorem bracket_basic_derivative (A : E → E →L[ℝ] ℝ) (X Y : E → E)
    (ψ : E → F) (p : ℝ × E) (hA : DifferentiableAt ℝ A p.2)
    (hX : DifferentiableAt ℝ X p.2) (hY : DifferentiableAt ℝ Y p.2)
    (hψ : DifferentiableAt ℝ ψ p.2) :
    fderiv ℝ (ψ ∘ Prod.snd : ℝ × E → F) p (VectorField.lieBracket ℝ (lift A X) (lift A Y) p) =
      fderiv ℝ ψ p.2 (VectorField.lieBracket ℝ X Y p.2) := by
  rw [basic_derivative _ _ _ hψ, bracket_lift A X Y p hA hX hY]
  simp [lift]

/-- Curvature of the actual connection potential
α = a⁻¹(w_sp − w_req) of the stationary horizontal construction.
If the local primitive has exterior derivative Θ, this reads
a Ω = d w_sp − Θ. Here Ω is the previously computed lift-bracket
defect, not a freely assigned two-form. -/
theorem twist_primitive_difference (a : ℝ) (ha : a ≠ 0)
    (wsp wreq : E → E →L[ℝ] ℝ) (p u v : E)
    (hs : DifferentiableAt ℝ wsp p) (hr : DifferentiableAt ℝ wreq p) :
    a * twist (fun q => a⁻¹ • (wsp q - wreq q)) p u v =
      twist wsp p u v - twist wreq p u v := by
  have h := ((hs.hasFDerivAt.sub hr.hasFDerivAt).const_smul a⁻¹).fderiv
  change fderiv ℝ (fun q => a⁻¹ • (wsp q-wreq q)) p = _ at h
  unfold twist
  rw [h]
  simp only [smul_apply,sub_apply,smul_eq_mul]
  field_simp [ha] <;> ring

/-- The change of a stationary time coordinate by a basic function. -/
def timeShift (ζ : E → ℝ) (p : ℝ × E) : ℝ × E := (p.1 + ζ p.2,p.2)

/-- Gauge changes of the actual lifts are given by the genuine differential
of the time-coordinate change. No transverse hypersurface is substituted
for the nonintegrable horizontal distribution. -/
theorem timeShift_lift (A : E → E →L[ℝ] ℝ) (ζ : E → ℝ) (X : E → E)
    (p : ℝ × E) (hζ : DifferentiableAt ℝ ζ p.2) :
    fderiv ℝ (timeShift ζ) p (lift A X p) =
      lift (fun q => A q + fderiv ℝ ζ q) X (timeShift ζ p) := by
  have hπ : HasFDerivAt (@Prod.snd ℝ E) (ContinuousLinearMap.snd ℝ ℝ E) p :=
    hasFDerivAt_snd
  have h₁ : HasFDerivAt (@Prod.fst ℝ E) (ContinuousLinearMap.fst ℝ ℝ E) p :=
    hasFDerivAt_fst
  have H := (h₁.add (hζ.hasFDerivAt.comp p hπ)).prodMk hπ
  have he := H.fderiv
  change fderiv ℝ (timeShift ζ) p = _ at he
  rw [he]
  rfl

/-- The curvature of the spatial connection form is invariant under
changes of time primitives. The cancellation is the actual symmetry of
the second Fréchet derivative of a smooth basic function. -/
theorem twist_gauge_invariant (A : E → E →L[ℝ] ℝ) (ζ : E → ℝ)
    (p u v : E) (hA : DifferentiableAt ℝ A p) (hζ : ContDiffAt ℝ ∞ ζ p) :
    twist (fun q => A q + fderiv ℝ ζ q) p u v = twist A p u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ζ) p :=
    (hζ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  unfold twist
  rw [fderiv_fun_add hA hd]
  simp only [add_apply]
  have hs := hζ.isSymmSndFDerivAt (by simp) u v
  rw [hs]
  ring

/-- On a real three-dimensional orbit chart take `A = x dy`. The curvature
is one on the coordinate x,y directions, at every point. -/
theorem nonintegrable_three_chart (p : ℝ × ℝ × ℝ) :
    let ex := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let ey := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let A := ex.smulRight ey
    twist (A : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] ℝ) p (1,0,0) (0,1,0) = 1 := by
  dsimp only
  unfold twist
  rw [ContinuousLinearMap.fderiv]
  norm_num

end HorizontalLift
end TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
end
