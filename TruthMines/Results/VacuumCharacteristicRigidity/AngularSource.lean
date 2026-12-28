module
public import TruthMines.Results.VacuumCharacteristicRigidity.Equations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Angular source terms without a bound on either null second fundamental form -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace TruthMines.Results.VacuumCharacteristicRigidity

namespace Spin
variable (s : Spin ℝ) (d : Fin 4 → Spin ℝ)

def pair : ℝ := 2*(s.x*s.h+s.y*s.k)
def drift (i j : ℝ) : ℝ := 4*(s.p*i+s.q*j - s.t₁₁ d - s.t₂₂ d)
def shearForce : ℝ := 4*(s.h*s.diagSource d 1+s.k*s.mixSource d 1)
def exteriorForce : ℝ :=
  s.a*s.trSource d (-1) + 4*(s.x*s.diagSource d (-1)+s.y*s.mixSource d (-1))

theorem square_nonneg : 0 ≤ s.square := by unfold square; positivity
theorem shear_nonneg : 0 ≤ s.shear := by unfold shear; positivity
theorem trace_le : s.a^2 ≤ 2*s.square := by
  unfold square
  nlinarith [sq_nonneg s.x,sq_nonneg s.y]

theorem pair_le : s.pair ^ 2 ≤ s.square*s.shear := by
  unfold pair square shear
  linarith only [sq_nonneg (s.a*s.h),sq_nonneg (s.a*s.k),
    sq_nonneg (s.x*s.k - s.y*s.h)]

private theorem mix_le {u v r t c : ℝ} (hr : |r| ≤ 3*c) (ht : |t| ≤ 3*c) :
    (4*(u*r+v*t))^2 ≤ (16*c)^2 * (2*(u^2+v^2)) := by
  have sq {x : ℝ} (h : |x| ≤ 3*c) : x^2 ≤ (3*c)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg x) h 2
  linarith only [mul_le_mul_of_nonneg_left (sq hr) (sq_nonneg u),
    mul_le_mul_of_nonneg_left (sq ht) (sq_nonneg v),
    sq_nonneg (u*r-v*t),sq_nonneg (u*c),sq_nonneg (v*c)]

private theorem split {z x c : ℝ} (hz : 0 ≤ z) (h : z*|x| ≤ c) :
    -c ≤ z*x ∧ z*x ≤ c := by
  rw [← abs_of_nonneg hz,← abs_mul,abs_le] at h
  exact h

private theorem angular_basic {z ε i j : ℝ} (hz : 0 < z)
    (a : Angular s d z ε i j) :
    z * |s.trSource d 1| ≤ 16*ε ∧ z * |s.trSource d (-1)| ≤ 16*ε ∧
    z * |s.drift d i j| ≤ 16*ε ∧ z * |s.lapseSource d| ≤ 16*ε ∧
    |z*s.diagSource d 1| ≤ 3*ε ∧ |z*s.mixSource d 1| ≤ 3*ε ∧
    |z*s.diagSource d (-1)| ≤ 3*ε ∧ |z*s.mixSource d (-1)| ≤ 3*ε := by
  obtain ⟨hp,hK,h₁,h₂,h₃,h₄,h₅⟩ := a
  have hε := (mul_nonneg hz.le (abs_nonneg _)).trans hK
  have hτ : z*(s.p^2+s.q^2) ≤ ε :=
    hp
  have hp' := mul_nonneg hz.le (sq_nonneg s.p)
  have hq' := mul_nonneg hz.le (sq_nonneg s.q)
  have hlo := mul_nonneg hz.le (sq_nonneg (s.p+s.q))
  have hhi := mul_nonneg hz.le (sq_nonneg (s.p-s.q))
  have c₀ := split hz.le hK
  have c₁ := split hz.le h₁
  have c₂ := split hz.le h₂
  have c₃ := split hz.le h₃
  have c₄ := split hz.le h₄
  have c₅ := split hz.le h₅
  simp only [trSource,diagSource,mixSource,lapseSource,drift,torsionSq]
  repeat' apply And.intro
  all_goals
    try rw [← abs_of_nonneg hz.le,← abs_mul]
    rw [abs_le]
    constructor <;> linarith only [hε,hτ,hp',hq',hlo,hhi,c₀,c₁,c₂,c₃,c₄,c₅]

theorem angular_bounds {z ε i j : ℝ} (hz : 0 < z)
    (a : Angular s d z ε i j) :
    z * |s.trSource d 1| ≤ 16*ε ∧ z * |s.drift d i j| ≤ 16*ε ∧
    z * |s.lapseSource d| ≤ 16*ε ∧
    (z*s.shearForce d)^2 ≤ (32*ε)^2 * s.shear ∧
    (z*s.exteriorForce d)^2 ≤ (64*ε)^2 * s.square := by
  obtain ⟨h₁,h₂,h₃,h₄,c₁,c₂,c₃,c₄⟩ := s.angular_basic d hz a
  refine ⟨h₁,h₃,h₄,?_,?_⟩
  · have h := mix_le (u := s.h) (v := s.k) c₁ c₂
    unfold shearForce shear
    linarith only [h,sq_nonneg (s.h*ε),sq_nonneg (s.k*ε)]
  · have h := mix_le (u := s.x) (v := s.y) c₃ c₄
    rw [← abs_of_nonneg hz.le,← abs_mul] at h₂
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h₂ 2) (sq_nonneg s.a)
    rw [sq_abs] at ht
    unfold exteriorForce square
    linarith only [h,ht,sq_nonneg (s.a*ε),sq_nonneg (s.x*ε),sq_nonneg (s.y*ε),
      sq_nonneg (z*(s.a*s.trSource d (-1)-4*(s.x*s.diagSource d (-1)+s.y*s.mixSource d (-1))))]

end Spin

end TruthMines.Results.VacuumCharacteristicRigidity
