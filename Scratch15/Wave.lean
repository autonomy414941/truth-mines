import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
import Mathlib.Tactic.FieldSimp

/-! Real addition formula. Identities in the second derivatives
with respect to arc length on the positive quartic. -/
set_option autoImplicit false
noncomputable section
namespace Projection.Wave
variable {K : Type*} [Field K] [CharZero K]

/-- The correction to log sine converts it into a sum of waves. -/
theorem correction (F r c : K) (hf : F ≠ 0) :
    16*c - 4*(1-4*r^2)*(1-1/F)
      - (16*(1-F)-8*(4*r^2-(1-F)^2)/F)/2 =
    16*c - 4*(1-4*r^2)+4*F := by field_simp; ring

omit [CharZero K] in
theorem logSine (s c k d : K) (hs : s ≠ 0) (hc : c^2+s^2 = 1)
    (hd : d = k*(2*s*c)) :
    2*k*(c^2-s^2)*(c/s) - d/s^2 + 2*d = 0 := by
  rw [hd]
  field_simp
  linear_combination 2*k*c*hc

omit [CharZero K] in
/-- Powering a homogeneous wave whose logarithm has prescribed inhomogeneity. -/
theorem power (du dv duu dvv P Q t : K)
    (hlog : duu-dvv = Q-P)
    (hw : duu+du^2 = dvv+dv^2) :
    t*duu+(t*du)^2+t*(1-t)*P = t*dvv+(t*dv)^2+t*(1-t)*Q := by
  linear_combination t^2*hw+t*(1-t)*hlog

omit [CharZero K] in
theorem wronskian (u v du dv ddu ddv A : K)
    (hu : ddu = A*u) (hv : ddv = A*v) :
    ddu*v + du*dv - du*dv - u*ddv = 0 := by rw [hu,hv]; ring

end Projection.Wave
