module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterRotatingParameters
public import TruthMines.Results.KerrDeSitterUniqueness.SmoothCarterCoordinateInverse
import Mathlib.Tactic

/-! # Actual radial and polar Boyer–Lindquist coordinates and smooth inverses -/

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
namespace RotatingCarterModel
variable (H:RotatingCarterModel S P Q)

def radius (x:ℝ):ℝ:=H.α*Q.radialCoordinate S P x
def latitude (y:ℝ):ℝ:=H.α*Q.polarCoordinate S P y/H.model.a

theorem radius_smooth:ContDiff ℝ ∞ (H.radius S P Q):=
  contDiff_const.mul (Q.radial_smooth S P)

theorem latitude_smooth:ContDiff ℝ ∞ (H.latitude S P Q):=by
  unfold latitude
  exact (contDiff_const.mul (Q.polar_smooth S P)).div_const _

theorem radius_derivative (x:ℝ):HasDerivAt (H.radius S P Q) (H.α*S.μ*Q.Rx S P x) x:=by
  have h:=((Q.radial_smooth S P).differentiable (by simp) x).hasDerivAt.const_mul H.α
  rw [Q.radial_rate S P] at h
  unfold radius
  convert h using 1 <;> ring

theorem latitude_derivative (y:ℝ):HasDerivAt (H.latitude S P Q) (H.α*Q.Py S P y/H.model.a) y:=
  (((Q.polar_smooth S P).differentiable (by simp) y).hasDerivAt.const_mul H.α).div_const _

theorem radius_bijOn (hT:Q.cT.re≠0):
    BijOn (H.radius S P Q) (Ioo 0 Real.pi) (Ioo H.model.r_b H.model.r_c):=by
  have img:=Q.radial_image S P hT
  let lo:=min (Q.radialCoordinate S P 0) (Q.radialCoordinate S P Real.pi)
  let hi:=max (Q.radialCoordinate S P 0) (Q.radialCoordinate S P Real.pi)
  change Q.radialCoordinate S P '' Ioo 0 Real.pi=Ioo lo hi at img
  have loe:H.model.r_b=H.α*lo:=H.low
  have hie:H.model.r_c=H.α*hi:=H.high
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have h:Q.radialCoordinate S P x∈Ioo lo hi:=img ▸ mem_image_of_mem _ hx
    rw [loe,hie]
    exact ⟨mul_lt_mul_of_pos_left h.1 H.αpos,mul_lt_mul_of_pos_left h.2 H.αpos⟩
  · intro x hx y hy e
    have d:Q.radialCoordinate S P x=Q.radialCoordinate S P y:=mul_left_cancel₀ H.αpos.ne' e
    rcases Q.radial_strict_order S P hT with m|m
    · exact m.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) d
    · exact m.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) d
  · intro r hr
    have h: r/H.α∈Ioo lo hi:=by
      rw [loe,hie] at hr
      exact ⟨(lt_div_iff₀ H.αpos).2 (by simpa only [mul_comm lo H.α] using hr.1),
        (div_lt_iff₀ H.αpos).2 (by simpa only [mul_comm hi H.α] using hr.2)⟩
    rw [←img] at h
    obtain ⟨x,hx,ex⟩:=h
    refine ⟨x,hx,?_⟩
    unfold radius
    rw [ex]
    field_simp [H.αpos.ne']

theorem spin_abs:|H.model.a|=H.α*|Q.polarCoordinate S P 0|:=by
  have s:|Q.radialSign S P|=1:=by unfold radialSign;split <;> norm_num
  rw [H.spin,abs_mul,s,one_mul,abs_mul,abs_of_pos H.αpos]

theorem latitude_bijOn (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    BijOn (H.latitude S P Q) (Ioo 0 Real.pi) (Ioo (-1) 1):=by
  let a:=|Q.polarCoordinate S P 0|
  have a0:0<a:=by
    have e:=H.spin_abs S P Q
    have p:=abs_pos.mpr H.spin_ne
    rw [e] at p
    exact pos_of_mul_pos_right p H.αpos.le
  have img:=Q.polar_image S P hD ht hp hJ
  change Q.polarCoordinate S P '' Ioo 0 Real.pi=Ioo (-a) a at img
  refine ⟨?_,?_,?_⟩
  · intro y hy
    have h:Q.polarCoordinate S P y∈Ioo (-a) a:=img ▸ mem_image_of_mem _ hy
    have e:|H.latitude S P Q y|<1:=by
      unfold latitude
      rw [abs_div,abs_mul,abs_of_pos H.αpos,H.spin_abs S P Q]
      exact (div_lt_one (mul_pos H.αpos a0)).2 (mul_lt_mul_of_pos_left (abs_lt.mpr h) H.αpos)
    exact abs_lt.mp e
  · intro x hx y hy e
    have d:Q.polarCoordinate S P x=Q.polarCoordinate S P y:=by
      unfold latitude at e
      apply mul_left_cancel₀ H.αpos.ne'
      exact (div_left_inj' H.spin_ne).mp e
    rcases Q.polar_strict_order S P hD ht hp hJ with h|h
    · exact h.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) d
    · exact h.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) d
  · intro u hu
    have h:|H.model.a*u/H.α|<a:=by
      rw [abs_div,abs_mul,abs_of_pos H.αpos,H.spin_abs S P Q]
      apply (div_lt_iff₀ H.αpos).2
      have e:=mul_lt_mul_of_pos_left (abs_lt.mpr hu) (mul_pos H.αpos a0)
      nlinarith
    have hh:H.model.a*u/H.α∈Ioo (-a) a:=abs_lt.mp h
    rw [←img] at hh
    obtain ⟨y,hy,ey⟩:=hh
    refine ⟨y,hy,?_⟩
    unfold latitude
    rw [ey]
    field_simp [H.αpos.ne',H.spin_ne]

theorem radius_inverse_smooth (hT:Q.cT.re≠0):
    ContDiffOn ℝ ∞ (Function.invFunOn (H.radius S P Q) (Ioo 0 Real.pi)) (Ioo H.model.r_b H.model.r_c):=by
  apply smooth_inverse_on_open_real isOpen_Ioo isOpen_Ioo (H.radius_smooth S P Q) (H.radius_bijOn S P Q hT)
  intro x hx
  rw [(H.radius_derivative S P Q x).deriv]
  exact mul_ne_zero (mul_ne_zero H.αpos.ne' S.μ_pos.ne') (Q.Rx_ne S P hT hx)

theorem latitude_inverse_smooth (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    ContDiffOn ℝ ∞ (Function.invFunOn (H.latitude S P Q) (Ioo 0 Real.pi)) (Ioo (-1) 1):=by
  apply smooth_inverse_on_open_real isOpen_Ioo isOpen_Ioo (H.latitude_smooth S P Q) (H.latitude_bijOn S P Q hD ht hp hJ)
  intro y hy
  rw [(H.latitude_derivative S P Q y).deriv]
  exact div_ne_zero (mul_ne_zero H.αpos.ne' (Q.Py_ne S P hD hJ ht hp hy)) H.spin_ne

end RotatingCarterModel
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
