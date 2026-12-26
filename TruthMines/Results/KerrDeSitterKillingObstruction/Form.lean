module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Inverse
public import TruthMines.Results.KerrDeSitterKillingObstruction.Flat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Vanishing of the scalar numerator gives a genuine null Killing form.
For nonzero angular velocity the two-form itself is nonzero. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters

private theorem contraction (D z k a A e f : ℝ) :
    let m : Mat :=
      !![D/z,0,0,0;
         0,1/z,0,0;
         0,0,k*(a^2*D-A^2),k*a*(D-A);
         0,0,k*a*(D-A),k*(D-a^2)]
    let w : Mat := !![0,0,e,f;0,0,0,0;-e,0,0,0;-f,0,0,0]
    ((m*w)*(m*w)).trace = 2*(D/z)*k*((A*e+a*f)^2-D*(a*e+f)^2) := by
  simp [Matrix.trace,Fin.sum_univ_four]
  ring

variable {b : Parameters} {l u r ω : ℝ}

theorem legs (hr : 0 < r) (h : b.Exterior l u) (ω : ℝ) :
    b.Ξ^2*(b.A r*b.e ω r + b.a*b.f ω r) = b.electric ω r ∧
    b.Ξ^2*(b.a*b.e ω r + b.f ω r) = ω*r := by
  have := h.xi
  unfold e f electric A
  constructor <;> field_simp <;> ring

theorem Exterior.equator_square (h : b.Exterior l u) (hr : r ∈ Ioo l u) (ω : ℝ) :
    square b ω ![r,0,0,0] = 2*b.N ω r / (b.Ξ^2*r^4) := by
  let p : V := ![r,0,0,0]
  have rr : p 0 ∈ Ioo l u := hr
  have xx : p 1 = 0 := rfl
  have hx : p 1 ∈ Ioo (-1) 1 := by rw [xx]; constructor <;> norm_num
  have j : b.J 0 = 1 := by simp [J]
  have pr : p 0 = r := rfl
  have a := h.rad (Ioo_subset_Icc_self hr)
  obtain ⟨x,y⟩ := legs a h ω
  have fact : b.N ω r = (b.Ξ^2)^2*
      ((b.A r*b.e ω r + b.a*b.f ω r)^2 - b.Δ r * (b.a*b.e ω r + b.f ω r)^2) := by
    rw [mul_sub,← mul_pow,x,mul_left_comm _ (b.Δ r),← mul_pow,y,N]
    ring
  change square b ω p = _
  unfold square
  rw [h.form rr xx ω,h.inv rr hx]
  simp only [inverse,pr,xx,j,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one,one_mul]
  rw [contraction,fact,sigma_zero]
  have := h.delta hr
  have := h.xi
  field_simp

theorem Exterior.null_form (h : b.Exterior l u) (hr : r ∈ Ioo l u)
    (hn : b.N ω r = 0) :
    NullForm b ω ![r,0,0,0] ∧ (ω ≠ 0 → killingForm b ω ![r,0,0,0] ≠ 0) := by
  have v := h.equator_square hr ω
  rw [hn,mul_zero,zero_div] at v
  have eq := h.form (p := ![r,0,0,0]) hr rfl ω
  refine ⟨⟨v,?_⟩,?_⟩
  · unfold wedge
    rw [eq]
    simp
  intro w hz
  have E := congrArg (fun M : Mat => M 0 2) hz
  have F := congrArg (fun M : Mat => M 0 3) hz
  simp [eq] at E F
  have a := h.rad (Ioo_subset_Icc_self hr)
  have key := (legs a h ω).2
  rw [E,F,mul_zero,add_zero,mul_zero] at key
  exact mul_ne_zero w a.ne' key.symm

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
