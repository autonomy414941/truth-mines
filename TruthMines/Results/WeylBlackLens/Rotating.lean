module

public import TruthMines.Results.WeylBlackLens.StaticVacuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit extremal rotating metric with two equal spins
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace ExtremeMP

/- In the notation of arXiv:1111.1903 (1.66)–(1.68), μ = 4 and a = b = 1.
Our r is the squared Boyer–Lindquist radius minus 1. Our t = cos(2θ).
Then y² = r²(1−t²) and x = rt. The matrix of coefficients is written
as a sum of dyads with the angular polynomials collected below. -/

structure Angular where
  c₀ : Mat
  c₁ : Mat
  c₂ : Mat

def Angular.val (a : Angular) (t : ℝ) := a.c₀ + t • a.c₁ + t^2 • a.c₂
def Angular.slope (a : Angular) (t : ℝ) := a.c₁ + (2*t) • a.c₂

def clock : Mat := !![-1,0,0; 0,0,0; 0,0,0]
def D : Mat := !![0,0,0; 0,1,0; 0,0,1]
def E : Mat := !![0,0,0; 0,-1,0; 0,0,1]

/-- Dyad of (2, 1-t, 1+t). -/
def spin : Angular :=
  ⟨!![4,2,2; 2,1,1; 2,1,1], !![0,-2,2; -2,-2,0; 2,0,2], !![0,0,0; 0,1,-1; 0,-1,1]⟩

def column : Angular :=
  ⟨!![4,0,0; 4,0,0; 4,0,0], !![0,0,0; -4,0,0; 4,0,0], 0⟩

def drag : Angular :=
  ⟨!![0,-4,4; 0,-2,2; 0,-2,2], !![0,-4,-4; 0,0,-4; 0,-4,0], !![0,0,0; 0,2,2; 0,-2,-2]⟩

def H (r : ℝ) := 1/(r+2)
def G (r t : ℝ) := clock + ((r+2)/2) • (D + t • E) + H r • spin.val t
def Gr (r t : ℝ) := (1/2:ℝ) • (D + t • E) - H r ^ 2 • spin.val t
def Gt (r t : ℝ) := ((r+2)/2) • E + H r • spin.slope t

/-- r² Gᵣ G⁻¹ and (1-t²) Gₜ G⁻¹ in regular form. -/
def P (r t : ℝ) := (r-2) • D + column.val t + H r • drag.slope t
def Q (r t : ℝ) := E - t • D + H r ^ 2 • drag.val t
def Pr (r t : ℝ) := D - H r ^ 2 • drag.slope t
def Pt (r t : ℝ) := column.slope t + (2*H r) • drag.c₂
def Qr (r t : ℝ) := (-(2*H r^3)) • drag.val t

def U (r t s : ℝ) := (s^2/r) • P r t - t • Q r t
def V (r t s : ℝ) := (s*t/r) • P r t + s • Q r t

def gram (p : Plane) := G (rad 0 p) (cs 0 p)
def radial (p : Plane) := U (rad 0 p) (cs 0 p) (sn 0 p)
def axial (p : Plane) := V (rad 0 p) (cs 0 p) (sn 0 p)
def factor (p : Plane) := (rad 0 p + 2) / (4*rad 0 p^2)

def field : Weyl where
  g := gram
  U := radial
  V := axial
  Uy p := fderiv ℝ radial p (dir 0)
  Ux p := fderiv ℝ radial p (dir 1)
  Vy p := fderiv ℝ axial p (dir 0)
  Vx p := fderiv ℝ axial p (dir 1)

def generator : Vec := ![1,-1/2,-1/2]
def profile (t : ℝ) : Vec := ![2,2*(1-t),2*(1+t)]

end ExtremeMP

/-! ## Area and radial and angular logarithmic derivatives -/

namespace ExtremeMP

variable {r t : ℝ} {p : Plane}

theorem G_form (r t : ℝ) :
    G r t = !![-1+4*H r, 2*(1-t)*H r, 2*(1+t)*H r;
      2*(1-t)*H r, (r+2)/2*(1-t)+(1-t)^2*H r, (1-t^2)*H r;
      2*(1+t)*H r, (1-t^2)*H r, (r+2)/2*(1+t)+(1+t)^2*H r] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G,clock,D,E,spin,Angular.val] <;> ring

theorem symmetry (r t : ℝ) : (G r t)ᵀ = G r t := by
  rw [G_form]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem determinant (hr : 0 < r) (t : ℝ) : (G r t).det = -r^2*(1-t^2)/4 := by
  rw [G_form,det_fin_three]
  simp [H]
  field_simp
  ring

theorem area (hp : 0 < p.1) : (gram p).det = -p.1^2/4 := by
  have hr := rad_open 0 hp
  have he := trig hr.ne'
  rw [gram,determinant hr,show 1-cs 0 p^2 = sn 0 p^2 by linarith,sn]
  field_simp

theorem polar_radial (hr : 0 < r) (t : ℝ) :
    P r t * G r t = (r^2) • Gr r t := by
  rw [G_form]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P,Gr,D,E,column,drag,spin,Angular.val,Angular.slope,
      Matrix.mul_apply,Fin.sum_univ_succ,H] <;> field_simp <;> ring

theorem polar_angle (hr : 0 < r) (t : ℝ) :
    Q r t * G r t = (1-t^2) • Gt r t := by
  rw [G_form]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q,Gt,D,E,drag,spin,Angular.val,Angular.slope,
      Matrix.mul_apply,Fin.sum_univ_succ,H] <;> field_simp <;> ring

end ExtremeMP

end

end TruthMines.Results.WeylBlackLens
