module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentDragging
import Mathlib.Tactic

/-! # True smooth coordinates of the rotating confluent model -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD
variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)
namespace ConfluentQuarticData
variable (H:ConfluentQuarticData S P Q)
namespace NormalizedModel
variable (M:NormalizedModel S P Q H)

theorem pole_ne (_M:NormalizedModel S P Q H) (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):Q.polarCoordinate S P 0≠0:=
  right_ne_zero_of_mul (ne_of_gt (Q.polar_endpoint_orientation S P hD ht hp hJ).2)

theorem latitude_smooth:ContDiff ℝ ∞ (M.latitude S P Q H):=(Q.polar_smooth S P).div_const _

theorem latitude_derivative(y:ℝ):
    HasDerivAt (M.latitude S P Q H) (Q.Py S P y/Q.polarCoordinate S P 0) y:=
  ((Q.polar_smooth S P).differentiable (by simp) y).hasDerivAt.div_const _

theorem latitude_bijOn (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    BijOn (M.latitude S P Q H) (Ioo 0 Real.pi) (Ioo (-1) 1):=by
  let a:=Q.polarCoordinate S P 0
  have a0:a≠0:=M.pole_ne S P Q H hD ht hp hJ
  have img:=Q.polar_image S P hD ht hp hJ
  change Q.polarCoordinate S P '' Ioo 0 Real.pi=Ioo (-|a|) |a| at img
  refine ⟨?_,?_,?_⟩
  · intro y hy
    have h:Q.polarCoordinate S P y∈Ioo (-|a|) |a|:=img ▸ mem_image_of_mem _ hy
    apply abs_lt.mp
    unfold latitude
    change |Q.polarCoordinate S P y/a|<1
    rw [abs_div]
    exact (div_lt_one (abs_pos.mpr a0)).2 (abs_lt.mpr h)
  · intro x hx y hy e
    have d:Q.polarCoordinate S P x=Q.polarCoordinate S P y:=
      (div_left_inj' a0).mp e
    rcases Q.polar_strict_order S P hD ht hp hJ with h|h
    · exact h.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) d
    · exact h.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) d
  · intro u hu
    have h : |a*u| < |a| := by
      rw [abs_mul]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (abs_lt.mpr hu) (abs_pos.mpr a0)
    have hh:a*u∈Ioo (-|a|) |a|:=abs_lt.mp h
    rw [←img] at hh
    obtain ⟨y,hy,ey⟩:=hh
    refine ⟨y,hy,?_⟩
    change Q.polarCoordinate S P y/a=u
    rw [ey]
    field_simp [a0]

theorem latitude_inv_smooth (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    ContDiffOn ℝ ∞ (Function.invFunOn (M.latitude S P Q H) (Ioo 0 Real.pi)) (Ioo (-1) 1):=by
  apply smooth_inverse_on_open_real isOpen_Ioo isOpen_Ioo (M.latitude_smooth S P Q H)
    (M.latitude_bijOn S P Q H hD ht hp hJ)
  intro y hy
  rw [(M.latitude_derivative S P Q H y).deriv]
  exact div_ne_zero (Q.Py_ne S P hD hJ ht hp hy) (M.pole_ne S P Q H hD ht hp hJ)

def radialCoordinateMap (x:ℝ):ℝ:=if 0<Q.polarCoordinate S P 0 then x else Real.pi-x
def orientation:ℝ:=if 0<Q.polarCoordinate S P 0 then 1 else -1

theorem radialCoordinateMap_smooth:ContDiff ℝ ∞ (radialCoordinateMap S P Q):=by
  unfold radialCoordinateMap
  by_cases h:0<Q.polarCoordinate S P 0
  · simp only [h,ite_true]
    exact contDiff_id
  · simpa [h] using (contDiff_const.sub contDiff_id : ContDiff ℝ ∞ (fun x:ℝ=>Real.pi-x))

theorem radialCoordinateMap_involutive(x:ℝ):radialCoordinateMap S P Q (radialCoordinateMap S P Q x)=x:=by
  unfold radialCoordinateMap
  split <;> simp_all <;> ring

theorem radialCoordinateMap_maps:MapsTo (radialCoordinateMap S P Q) (Ioo 0 Real.pi) (Ioo 0 Real.pi):=by
  intro x hx
  unfold radialCoordinateMap
  split
  · exact hx
  · exact ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem radialCoordinateMap_derivative(x:ℝ):HasDerivAt (radialCoordinateMap S P Q) (orientation S P Q) x:=by
  unfold radialCoordinateMap orientation
  by_cases h:0<Q.polarCoordinate S P 0
  · simp only [h,ite_true]
    change HasDerivAt id 1 x
    exact hasDerivAt_id x
  · simpa [h] using ((hasDerivAt_id x).const_sub Real.pi)

theorem radialCoordinateMap_trig(x:ℝ):
    Real.sin (radialCoordinateMap S P Q x)=Real.sin x∧
      Real.cos (radialCoordinateMap S P Q x)=orientation S P Q*Real.cos x:=by
  unfold radialCoordinateMap orientation
  by_cases h:0<Q.polarCoordinate S P 0
  · simp [h]
  · simp [h,Real.sin_sub,Real.cos_sub,Real.sin_pi,Real.cos_pi]

theorem orientation_sq:(orientation S P Q)^2=1:=by unfold orientation;split <;> norm_num

theorem orientation_mul_pole (_M:NormalizedModel S P Q H) (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    orientation S P Q*Q.polarCoordinate S P 0=|Q.polarCoordinate S P 0|:=by
  unfold orientation
  split
  · rw [one_mul,abs_of_pos (by assumption)]
  · rw [neg_one_mul,abs_of_neg (lt_of_le_of_ne (le_of_not_gt (by assumption)) (_M.pole_ne S P Q H hD ht hp hJ))]

end NormalizedModel
end ConfluentQuarticData
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
