module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeodesicMotion
import Mathlib.Tactic

/-! # The unique prescribed endpoint arc in Ernst upper half-plane coordinates

Translate and dilate the first point to (0,1). The hyperboloid coordinates
of the second point then give the initial radial and twist velocities in
closed form. No choice of arc or initial velocities is required. -/
@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial

def ch (x y : ℝ) := (1+x^2+y^2)/(2*x)
def qr (x y : ℝ) := ch x y - 1/x
def qb (x y : ℝ) := y/x
def rr (x y : ℝ) := lengthFactor (ch x y) * qr x y
def bb (x y : ℝ) := lengthFactor (ch x y) * qb x y
def kk (x y : ℝ) := squaredLength (ch x y)

theorem ch_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) : 1 ≤ ch x y := by
  apply (le_div_iff₀ (by positivity : 0<2*x)).2
  nlinarith [sq_nonneg (x-1),sq_nonneg y]

theorem frame_energy {x : ℝ} (hx : 0<x) (y : ℝ) : (rr x y)^2+(bb x y)^2=kk x y := by
  have e : qr x y^2+qb x y^2=ch x y^2-1 := by
    unfold qr qb ch; field_simp [hx.ne']; ring
  unfold rr bb kk
  rw [mul_pow,mul_pow,← mul_add,e,lengthFactor_sq (ch_ge_one hx y)]

theorem frame_ends {x : ℝ} (hx : 0<x) (y : ℝ) :
    den (kk x y) (rr x y) 1 = 1/x ∧ num (kk x y) (bb x y) 1 = y/x := by
  obtain ⟨h,j⟩ := endpoint_factors (ch_ge_one hx y)
  unfold den num kk rr bb
  rw [h,show lengthFactor (ch x y)*qr x y*oddFlow (squaredLength (ch x y)) 1 =
      qr x y*(lengthFactor (ch x y)*oddFlow (squaredLength (ch x y)) 1) by ring,
      show lengthFactor (ch x y)*qb x y*oddFlow (squaredLength (ch x y)) 1 =
      qb x y*(lengthFactor (ch x y)*oddFlow (squaredLength (ch x y)) 1) by ring,
      j,mul_one,mul_one]
  unfold qr qb
  constructor <;> ring

def relX (u v : ℝ) := exp (v-u)
def relY (u Y Z : ℝ) := (Z-Y)/exp u

def arcU (u Y v Z t : ℝ) :=
  let x := relX u v; let y := relY u Y Z
  pathU u (kk x y) (rr x y) t

def arcY (u Y v Z t : ℝ) :=
  let x := relX u v; let y := relY u Y Z
  pathY u Y (kk x y) (rr x y) (bb x y) t

theorem arc_endpoints (u Y v Z : ℝ) :
    arcU u Y v Z 0 = u ∧ arcY u Y v Z 0 = Y ∧ arcU u Y v Z 1 = v ∧ arcY u Y v Z 1 = Z := by
  let x := relX u v; let y := relY u Y Z
  have hx : 0<x := exp_pos _
  obtain ⟨d,n⟩ := frame_ends hx y
  constructor
  · simp [arcU,pathU,den]
  constructor
  · simp [arcY,pathY,den,num]
  constructor
  · change u-log (den (kk x y) (rr x y) 1)=v
    rw [d,one_div,log_inv]; change u-(-log (exp (v-u)))=v
    rw [log_exp]; ring
  · change Y+exp u*(num (kk x y) (bb x y) 1/den (kk x y) (rr x y) 1)=Z
    rw [d,n]
    dsimp [y,relY]
    field_simp [hx.ne',(exp_pos u).ne']; ring

theorem arc_ode (u Y v Z t : ℝ) :
    HasDerivAt (deriv (arcU u Y v Z))
      (-exp (-2*arcU u Y v Z t)*(deriv (arcY u Y v Z) t)^2) t ∧
    HasDerivAt (deriv (arcY u Y v Z))
      (2*(deriv (arcU u Y v Z) t*deriv (arcY u Y v Z) t)) t :=
  path_ode (frame_energy (exp_pos _) _) _ _ _

theorem arc_initial (u Y v Z : ℝ) :
    deriv (arcU u Y v Z) 0 = rr (relX u v) (relY u Y Z) ∧
    deriv (arcY u Y v Z) 0 = exp u*bb (relX u v) (relY u Y Z) := by
  let x := relX u v; let y := relY u Y Z
  have h:=frame_energy (x:=x) (exp_pos _) y
  change deriv (pathU u (kk x y) (rr x y)) 0 = rr x y ∧
    deriv (pathY u Y (kk x y) (rr x y) (bb x y)) 0 = exp u * bb x y
  constructor
  · simpa only [arcU,denRate,evenFlow_at_zero,oddFlow_at_zero,den,mul_zero,mul_one,zero_sub,
      neg_neg,sub_zero,div_one] using (pathU_deriv h u 0).deriv
  · simpa only [arcY,evenFlow_at_zero,oddFlow_at_zero,den,mul_zero,sub_zero,one_pow,div_one] using
      (pathY_deriv h u Y 0).deriv

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial
