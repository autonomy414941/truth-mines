module

public import TruthMines.Results.StationaryPrehorizonClosure.Polar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Log-polar cylinder and regularity at its period seam -/

namespace Disk
open HorizontalDisk Real

section Derivatives
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}

theorem has_x (hf : ContDiff ℝ ∞ f) (t θ : ℝ) :
    HasDerivAt (fun x => f (x,θ)) (along ex f (t,θ)) t :=
  (hf.differentiable (by simp) (t,θ)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t θ))

theorem has_y (hf : ContDiff ℝ ∞ f) (t θ : ℝ) :
    HasDerivAt (fun y => f (t,y)) (along ey f (t,θ)) θ :=
  (hf.differentiable (by simp) (t,θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ t).prodMk (hasDerivAt_id' θ))

theorem smooth_along (hf : ContDiff ℝ ∞ f) (v : Plane) :
    ContDiff ℝ ∞ (along v f) := contDiff_iff_contDiffAt.mpr fun _ =>
  along_smooth hf.contDiffAt v

theorem smooth_slice {f : Domain → E} (hf : ContDiff ℝ ∞ f) (x : Base) :
    ContDiff ℝ ∞ (slice f x) := hf.comp (contDiff_const.prodMk contDiff_id)

def logRad (f : Plane → E) (y : Plane) := f (exp y.1,y.2)

theorem smooth_logRad (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (logRad f) :=
  hf.comp ((contDiff_fst.exp).prodMk contDiff_snd)

theorem logRad_dx (hf : ContDiff ℝ ∞ f) (t θ : ℝ) :
    along ex (logRad f) (t,θ) = exp t • along ex f (exp t,θ) :=
  (has_x (smooth_logRad hf) t θ).unique
    ((has_x hf (exp t) θ).scomp t (Real.hasDerivAt_exp t))

theorem logRad_dy (hf : ContDiff ℝ ∞ f) (t θ : ℝ) :
    along ey (logRad f) (t,θ) = along ey f (exp t,θ) :=
  (has_y (smooth_logRad hf) t θ).unique (has_y hf (exp t) θ)

end Derivatives

def mkCyl (u : Plane → DataSpace) (z : Plane → ℂ) (a b : Plane → ℝ) :
    Cylinder DataSpace ℂ where
  u := Function.curry u
  ut := Function.curry (along ex u)
  uθ := Function.curry (along ey u)
  utθ := Function.curry (along ey (along ex u))
  z := Function.curry z
  zt := Function.curry (along ex z)
  a := Function.curry a
  ar := Function.curry (along ex a)
  b := Function.curry b
  bθ := Function.curry (along ey b)

theorem regular_mkCyl {u : Plane → DataSpace} {z : Plane → ℂ} {a b : Plane → ℝ} {P : ℝ}
    (hu : ContDiff ℝ ∞ u) (hz : ContDiff ℝ ∞ z)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (pu : ∀ t, u (t,P) = u (t,0)) (pb : ∀ t, b (t,P) = b (t,0)) :
    (mkCyl u z a b).Regular P := by
  have hx := smooth_along hu ex
  have hy := smooth_along hu ey
  refine ⟨hu.continuous, hx.continuous, hy.continuous,
    (smooth_along hx ey).continuous, hz.continuous, (smooth_along hz ex).continuous,
    ha.continuous, (smooth_along ha ex).continuous, hb.continuous,
    (smooth_along hb ey).continuous, has_x hu, has_y hu, has_y hx, ?_,
    has_x hz, has_x ha, has_y hb, pu, ?_, pb⟩
  · intro t θ
    exact (has_x hy t θ).congr_deriv (along_comm hu.contDiffAt ex ey)
  · intro t
    have hp : (fun x => u (x,P)) = fun x => u (x,0) := funext pu
    have hd := has_x hu t P
    rw [hp] at hd
    exact hd.unique (has_x hu t 0)

variable (D : Disk)

def logPolar {E : Type*} (f : Domain → E) (x : Base) (v : Plane) :=
  f (D.polar x (exp v.1) v.2)

def coeffA (x : Base) (v : Plane) := D.a x v.1 v.2
def coeffB (x : Base) (v : Plane) := D.b x v.1 v.2

def cylinder (x : Base) :=
  mkCyl (D.logPolar D.u x) (D.logPolar D.z x)
    (logRad (D.coeffA x)) (logRad (D.coeffB x))

namespace Smooth
variable {D} (h : D.Smooth)
include h

theorem smooth_logPolar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Domain → E} (hf : ContDiff ℝ ∞ f) (x : Base) : ContDiff ℝ ∞ (D.logPolar f x) :=
  smooth_logRad (smooth_slice (hf.comp h.smooth_polar) x)

theorem smoothA (x : Base) : ContDiff ℝ ∞ (D.coeffA x) := smooth_slice h.smooth_a x

theorem smoothB (x : Base) : ContDiff ℝ ∞ (D.coeffB x) := smooth_slice h.smooth_b x

theorem regular (x : Base) : (D.cylinder x).Regular (2*π) := by
  refine regular_mkCyl (h.smooth_logPolar h.u x) (h.smooth_logPolar h.z x)
    (smooth_logRad (h.smoothA x)) (smooth_logRad (h.smoothB x)) ?_ ?_
  · intro t
    unfold logPolar
    rw [polar_period]
  · exact fun t => b_period _ _ _

end Smooth
end Disk
end TruthMines.Results.StationaryPrehorizonClosure
