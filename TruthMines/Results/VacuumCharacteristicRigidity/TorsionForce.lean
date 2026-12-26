module
public import TruthMines.Results.VacuumCharacteristicRigidity.FrameAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Canceling angular derivatives in the torsion equation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace TruthMines.Results.VacuumCharacteristicRigidity

namespace Spin
variable (s : Spin ℝ) (d : Fin 4 → Spin ℝ)

/-- Work in an outgoing parallel screen. Subtracting the angular
rotation absorbs the derivatives of the exterior shear in the mixed
vacuum equations. -/
def force₁ : ℝ :=
  -(3*s.a/2+s.x)*s.p - s.y*s.q + (s.a/2-s.x)*s.w₃ + s.y*s.w₂

def force₂ : ℝ :=
  -(3*s.a/2-s.x)*s.q - s.y*s.p - (s.a/2+s.x)*s.w₂ - s.y*s.w₃

private theorem first :
    s.contraction d 0 2 =
      (d 0).p - (d 0).w₃ - s.force₁ - s.q*s.w₀ - s.w₀*s.w₂ + (d 3).w₀ := by
  simp [contraction, component, Γ, Fin.sum_univ_four, force₁]
  ring

private theorem second :
    s.contraction d 0 3 =
      (d 0).q + (d 0).w₂ - s.force₂ + s.p*s.w₀ - s.w₀*s.w₃ - (d 2).w₀ := by
  simp [contraction, component, Γ, Fin.sum_univ_four, force₂]
  ring

theorem torsion (h : ∀ i j, s.contraction d i j = 0)
    (h0 : s.w₀ = 0) (h2 : (d 2).w₀ = 0) (h3 : (d 3).w₀ = 0) :
    (d 0).p - (d 0).w₃ = s.force₁ ∧ (d 0).q + (d 0).w₂ = s.force₂ := by
  have a := s.first d
  have b := s.second d
  rw [h,h0,h3] at a
  rw [h,h0,h2] at b
  constructor <;> linarith

private theorem force_product {z d ε u v : ℝ} (hd : 0 < d) (hz : 0 < z)
    (hd' : d ≤ ε) (hz' : z ≤ ε)
    (hu : |z*u| ≤ 256*ε) (hv : |z*v| ≤ ε) :
    |4*d*z^3*u*v| ≤ 1024*ε^4 := by
  have he := hd.trans_le hd'
  rw [show 4*d*z^3*u*v = 4*d*z*((z*u)*(z*v)) by ring,abs_mul,abs_of_pos (by positivity),
    abs_mul]
  have h1 := mul_le_mul hu hv (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul hd' hz' hz.le he.le
  linarith only [mul_le_mul h2 h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (by positivity)]

theorem force_bounds {z b ε : ℝ} (hb : 0 < b) (hz : 0 < z)
    (hb' : b ≤ ε) (hz' : z ≤ ε) (he : ε ≤ 1)
    (ht : z*s.torsionSq ≤ ε) (ho : z^2*s.square ≤ 32768*ε^2)
    (h₂ : |s.w₂| ≤ ε) (h₃ : |s.w₃| ≤ ε) :
    |4*b*z^3*s.force₁| ≤ 6144*ε^4 ∧ |4*b*z^3*s.force₂| ≤ 6144*ε^4 := by
  have ep := hb.trans_le hb'
  have small {u : ℝ} (h : u^2 ≤ s.torsionSq) : |z*u| ≤ ε := by
    have h1 := (mul_le_mul_of_nonneg_left h hz.le).trans ht
    apply le_of_sq_le_sq _ ep.le
    rw [sq_abs]
    linarith only [mul_le_mul_of_nonneg_left h1 hz.le,mul_le_mul_of_nonneg_left hz' ep.le]
  have zw {w : ℝ} (h : |w| ≤ ε) : |z*w| ≤ ε := by
    rw [abs_mul,abs_of_pos hz]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hz'.trans he)).trans h
  have ext {u : ℝ} (h : u^2 ≤ 2*s.square) : |z*u| ≤ 256*ε := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg z),ho]
  have hX := ext (u := s.x) (by
    unfold square; nlinarith [sq_nonneg s.a,sq_nonneg s.y])
  have hY := ext (u := s.y) (by
    unfold square; nlinarith [sq_nonneg s.a,sq_nonneg s.x])
  have hA := ext (u := s.a) (by unfold square; nlinarith [sq_nonneg s.x,sq_nonneg s.y])
  have hp := small (u := s.p) (by unfold torsionSq; nlinarith)
  have hq := small (u := s.q) (by unfold torsionSq; nlinarith)
  have h {u v : ℝ} (hu : |z*u| ≤ 256*ε) (hv : |z*v| ≤ ε) :=
    force_product hb hz hb' hz' hu hv
  have e₁ := abs_le.mp (h hA hp)
  have e₂ := abs_le.mp (h hX hp)
  have e₃ := abs_le.mp (h hY hq)
  have e₄ := abs_le.mp (h hA (zw h₃))
  have e₅ := abs_le.mp (h hX (zw h₃))
  have e₆ := abs_le.mp (h hY (zw h₂))
  have f₁ := abs_le.mp (h hA hq)
  have f₂ := abs_le.mp (h hX hq)
  have f₃ := abs_le.mp (h hY hp)
  have f₄ := abs_le.mp (h hA (zw h₂))
  have f₅ := abs_le.mp (h hX (zw h₂))
  have f₆ := abs_le.mp (h hY (zw h₃))
  unfold force₁ force₂
  constructor
  · rw [abs_le]; constructor <;> linarith only [e₁,e₂,e₃,e₄,e₅,e₆]
  · rw [abs_le]; constructor <;> linarith only [f₁,f₂,f₃,f₄,f₅,f₆]

end Spin

end TruthMines.Results.VacuumCharacteristicRigidity
