module

public import TruthMines.MixedRamification.Mobius

/-!
# The holomorphic conic and its orthonormal real planes

The real and imaginary parts lie in the real tensor product used to
define Clifford multiplication. The linear functionals on this tensor
product give the complex holomorphic coordinates.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

def nullVec (z : ℂ) : Fin 3 → ℂ := ![1+z^2,1-z^2,2*z]

def realPart (v : Fin 3 → ℂ) : space := fun i => (v i).re
def imagPart (v : Fin 3 → ℂ) : space := fun i => (v i).im

def horizontal (z : ℂ) := frame (realPart (nullVec z))
def vertical (z : ℂ) := frame (imagPart (nullVec z))

def first (z : ℂ) := (2*z.im)⁻¹ • horizontal z
def second (z : ℂ) := (2*z.im)⁻¹ • vertical z

theorem conic_norm (z : ℂ) :
    qR (horizontal z) = (2*z.im)^2 ∧ qR (vertical z) = (2*z.im)^2 ∧
    qR.polarBilin (horizontal z) (vertical z) = 0 := by
  rw [horizontal, vertical, frame_norm, frame_norm, frame_pair]
  refine ⟨?_,?_,?_⟩ <;> simp [lorentz, realPart, imagPart, nullVec, sq] <;> ring

theorem conic_plane {z : ℂ} (hz : 0 < z.im) : UnitPlane Q (first z) (second z) := by
  obtain ⟨hx,hy,hp⟩ := conic_norm z
  have hn : 2*z.im ≠ 0 := (mul_pos (by norm_num) hz).ne'
  constructor
  · rw [first, QuadraticMap.map_smul, smul_eq_mul, ← sq, inv_pow, hx, inv_mul_cancel₀
      (pow_ne_zero _ hn)]
  · rw [second, QuadraticMap.map_smul, smul_eq_mul, ← sq, inv_pow, hy, inv_mul_cancel₀
      (pow_ne_zero _ hn)]
  · rw [first, second, map_smul, map_smul, LinearMap.smul_apply, hp, smul_zero, smul_zero]

theorem conic_eigen (z : ℂ) :
    sqrtFive.baseChange ℝ (first z) = t • first z ∧
    sqrtFive.baseChange ℝ (second z) = t • second z := by
  constructor
  · rw [first, horizontal, map_smul, frame_eigen, smul_comm]
  · rw [second, vertical, map_smul, frame_eigen, smul_comm]

def extend (f : RV →ₗ[ℝ] ℝ) (v : Fin 3 → ℂ) : ℂ :=
  (f timeAxis : ℂ)*v 0 + (f east : ℂ)*v 1 + (f north : ℂ)*v 2

def periodLine (z : ℂ) (f : RV →ₗ[ℝ] ℝ) : ℂ := extend f (nullVec z)

theorem period_re (z : ℂ) (f : RV →ₗ[ℝ] ℝ) : (periodLine z f).re = f (horizontal z) := by
  simp [periodLine, extend, horizontal, frame, realPart, mul_comm]

theorem period_im (z : ℂ) (f : RV →ₗ[ℝ] ℝ) : (periodLine z f).im = f (vertical z) := by
  simp [periodLine, extend, vertical, frame, imagPart, mul_comm]

theorem holomorphic (f : RV →ₗ[ℝ] ℝ) : Differentiable ℂ fun z => periodLine z f := by
  change Differentiable ℂ fun z : ℂ => (f timeAxis : ℂ)*(1+z^2) +
    (f east : ℂ)*(1-z^2) + (f north : ℂ)*(2*z)
  simp only [sq]
  fun_prop

theorem null_injective {z w c : ℂ} (h : nullVec z = c • nullVec w) : c = 1 ∧ z = w := by
  have ha := congrFun h 0
  have hb := congrFun h 1
  have hc := congrFun h 2
  simp [nullVec] at ha hb hc
  have he : c = 1 := by linear_combination -(ha + hb) / 2
  rw [he, one_mul] at hc
  exact ⟨he, mul_left_cancel₀ (two_ne_zero (α := ℂ)) hc⟩

end Family

end

end TruthMines.MixedRamification
