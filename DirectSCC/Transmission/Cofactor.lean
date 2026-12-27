module

public import TruthMines.Results.WeakNullPatchEnergy.RestHessian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Angular cancellation for the actual time function of the attached chart -/

@[expose] public noncomputable section
open Set Filter Function
open scoped ContDiff Topology
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Transmission

open TruthMines.Results.WeakNullPatchEnergy
open Optical Chart
variable {g : Optical} {Y : Chart} {p : Event} {C K H G : ℝ}

/-- Directional version of the longitudinal identity in WeakNullPatchEnergy.RestHessian. -/
lemma frac_along (hY : Attached Y) (hp : p ∈ slab) (hu : UniformAt g Y K p) (i j : Plane) (X : Event) :
    fderiv ℝ (frac Y i j) p X =
      tilt Y i p * (fderiv ℝ (J Y) p X (ang j)).1 +
      tilt Y j p * (fderiv ℝ (J Y) p X (ang i)).1 -
      tilt Y i p * tilt Y j p * (fderiv ℝ (J Y) p X U).1 := by
  have hk := k_pos hu
  have he : (fun z => frac Y i j z * k Y z) =ᶠ[𝓝 p] fun z => w Y i z * w Y j z := by
    filter_upwards [(smooth_k hY hp).continuousAt.eventually_ne hk.ne'] with z hz
    exact div_mul_cancel₀ _ hz
  have h1 := ((smooth_frac hY hp hu i j).differentiableAt (by simp)).hasFDerivAt.fun_mul
    ((smooth_k hY hp).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((smooth_w hY hp i).differentiableAt (by simp)).hasFDerivAt.fun_mul
    ((smooth_w hY hp j).differentiableAt (by simp)).hasFDerivAt
  have h3 := DFunLike.congr_fun
    (h1.fderiv.symm.trans ((he.fderiv_eq (𝕜 := ℝ)).trans h2.fderiv)) X
  have hd (A : Event) : (fderiv ℝ (J Y) p X A).1 =
      fderiv ℝ (fun z => dt Y z A) p X := (derivative_dt hY hp X A).symm
  simp only [add_apply, smul_apply, smul_eq_mul] at h3
  rw [hd, hd, hd]
  change _ = tilt Y i p * fderiv ℝ (w Y j) p X + tilt Y j p * fderiv ℝ (w Y i) p X -
    tilt Y i p * tilt Y j p * fderiv ℝ (k Y) p X
  unfold tilt
  change w Y i p * w Y j p / k Y p * fderiv ℝ (k Y) p X + _ = _ at h3
  field_simp at h3 ⊢
  linarith only [h3]

def screenHessian (Y : Chart) (p : Event) (i j : Plane) :=
  fderiv ℝ (w Y j) p (ang i) - fderiv ℝ (frac Y i j) p U

/-- The derivative of the quadratic tilt does not have to be controlled
in the angular directions. Its contracted curl needs only the rest Hessian. -/
theorem contracted_curl (hY : Attached Y) (hp : p ∈ slab) (hu : UniformAt g Y K p)
    (i j : Plane) :
    fderiv ℝ (frac Y i j) p (ang j) - fderiv ℝ (frac Y j j) p (ang i) =
      tilt Y i p * screenHessian Y p j j - tilt Y j p * screenHessian Y p i j := by
  have hs (A B : Event) : fderiv ℝ (J Y) p A B = fderiv ℝ (J Y) p B A :=
    (hY.smooth _ hp).isSymmSndFDerivAt (by simp) A B
  have hd (i j : Plane) :
      fderiv ℝ (w Y j) p (ang i) = (fderiv ℝ (J Y) p (ang i) (ang j)).1 :=
    derivative_dt hY hp _ _
  simp only [screenHessian,hd,frac_along hY hp hu]
  rw [hs (ang j) (ang i),hs (ang j) U,hs (ang i) U]
  ring

end TruthMines.Results.StrongCosmicCensorship.Direct.Transmission
