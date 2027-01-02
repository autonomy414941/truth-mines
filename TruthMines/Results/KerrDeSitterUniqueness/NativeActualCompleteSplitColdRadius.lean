/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCompleteSplitProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSplitCylinderClosedODE
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSplitCylinderColdClassification
public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentFixedSpinLevels
import Mathlib.Tactic

/-! The conditional final one-dimensional classification of the
same complete product. The four actual interior equations are
explicit inputs. The separation constant is fixed by the actual
entire longitudinal lapse, and all pole and positivity data are
those of the represented minimum meridian. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff
open TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
open TruthMines.Results.KerrDeSitterUniqueness.ColdArea

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable {η Λ J a0 A:ℝ}{H:ActualTranslatedCylinderOpenMinimumMeridian η Λ J a0 A}
variable {N:ActualTranslatedCylinderNativeMinimumFlow H}
local notation "I" => (Ioo (-1:ℝ) 1)
local notation "K₀" => (Icc (-1:ℝ) 1)
local notation "R₂" => H.minimum.splitR2
local notation "u" => N.completeLapse

/-- The actual radius of this very same minimum meridian is the
cold radius if its literal four interior split equations hold.
The ordinary closed equations and strict area range are supplied
by the flux and positive-Jacobi-lapse integral argument. -/
theorem ActualCompleteSplitProfiles.cold_radius_of_raw
    (D:ActualCompleteSplitProfiles N)(K:FixedSpinAreaLevels Λ J)
    (hflux:∀z∈I,deriv (fun x=>D.α x^2*deriv D.Y x/D.f x) z=0)
    (hrawα:∀z∈I,deriv (deriv D.α) z/D.α z=(deriv D.Y z)^2/(4*R₂^2*(D.f z)^2))
    (hrawmer:∀z∈I,(D.f z*deriv (deriv D.α) z+deriv D.f z*deriv D.α z/2)/D.α z=
      -deriv (deriv D.f) z/4-Λ*R₂/2)
    (hrawsep:∀z∈I,∀x:ℝ,R₂*(deriv (deriv u) x/u x)=
      (deriv D.Y z)^2*D.α z^2/(2*R₂^2*D.f z)-Λ*R₂*(D.α z^2)-
        deriv (fun y=>D.f y*deriv (fun t=>D.α t^2) y) z/2):
    R₂=K.c:=by
  let μ:=deriv (deriv u) 0/u 0
  have Rpos:0<R₂:=H.minimum.splitR2_pos
  have zero:(0:ℝ)∈I:=by norm_num
  have huEq(x:ℝ):deriv (deriv u) x=μ*u x:=by
    have E:R₂*(deriv (deriv u) x/u x)=R₂*μ:=
      (hrawsep 0 zero x).trans (hrawsep 0 zero 0).symm
    exact (div_eq_iff (D.u_positive x).ne').mp (mul_left_cancel₀ Rpos.ne' E)
  have sep(z:ℝ)(hz:z∈I):μ*R₂=
      (deriv D.Y z)^2*D.α z^2/(2*R₂^2*D.f z)-Λ*R₂*(D.α z^2)-
        deriv (fun y=>D.f y*deriv (fun t=>D.α t^2) y) z/2:=by
    rw [mul_comm μ]
    exact hrawsep z hz 0
  have asmooth:∀z∈K₀,ContDiffAt ℝ ∞ D.α z:=fun z hz=>(D.smooth z hz).1
  have fsmooth:∀z∈K₀,ContDiffAt ℝ ∞ D.f z:=fun z hz=>(D.smooth z hz).2.1
  have Ysmooth:∀z∈K₀,ContDiffAt ℝ ∞ D.Y z:=fun z hz=>(D.smooth z hz).2.2
  obtain ⟨C,hC,hL,haEq,hfEq,hsep,htwist⟩:=
    splitCylinder_close_transverse_equations Rpos K.spinNe asmooth fsmooth Ysmooth
      D.α_positive D.f_positive D.f_north D.f_south D.f_north_slope D.f_south_slope
      D.Y_jump hflux hrawα hrawmer sep
  obtain ⟨branch,spin⟩:=splitCylinder_spinPolynomial_and_branch K.lambdaPos Rpos hL hC
    D.α D.f D.Y u asmooth fsmooth Ysmooth D.α_positive haEq
    (D.u_smooth.of_le (by simp)) D.u_positive huEq
    D.f_north D.f_south D.f_north_slope D.f_south_slope hfEq hsep htwist D.Y_jump
  have eq:Λ*R₂=Λ*K.c:=spinPolynomial_mono.injOn branch (Ioo_subset_Icc_self K.c_mem)
    (spin.trans K.c_eq.symm)
  exact mul_left_cancel₀ K.lambdaPos.ne' eq

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
