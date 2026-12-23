module

public import TruthMines.SevenMonodromy.Eigenspace

/-!
# Uniformizing the conic

A change of coordinates takes the ternary form to a multiple of the
Lorentz form. Its null conic has a common parametrization for the
three polarizations.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

variable {K : Type} [Field K]

/-- The square roots S² = t−1 and R² = t+1 diagonalize the form. -/
def frame (t S R : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun x := ![S*x 0 - (t-1)*x 2, R*x 1 - x 2, 2*(t-1)*x 2]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by funext i; fin_cases i <;> simp <;> ring

theorem lorentz {t S R : K} (ht : t^2 = -1 + 5*t) (hs : S^2 = t-1) (hr : R^2 = t+1)
    (x y : Fin 3 → K) :
    ternary t (frame t S R x) (frame t S R y) =
      2*(t+1)*(t-1)*(x 0*y 0 - x 1*y 1 - x 2*y 2) := by
  simp [ternary, frame]
  grind

def nullVec (z : K) : Fin 3 → K := ![1+z^2, 1-z^2, 2*z]

def conic (t S R z : K) : Fin 6 → K := embed t (frame t S R (nullVec z))

theorem conic_pair {t S R : K} (ht : t^2 = -1 + 5*t) (hs : S^2 = t-1) (hr : R^2 = t+1)
    (z w : K) :
    pair untwisted (conic t S R z) (conic t S R w) =
      -4*(1-t^2)^2*(t+1)*(t-1)*(z-w)^2 := by
  unfold conic
  rw [trace_pair ht, lorentz ht hs hr]
  simp [nullVec]
  ring

theorem embed_injective (t : K) : Function.Injective (embed t) := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 2
  · exact congrFun h 4

variable [CharZero K]

theorem frame_injective {t S R : K} (ht : t-1 ≠ 0) (hs : S ≠ 0) (hr : R ≠ 0) :
    Function.Injective (frame t S R) := by
  intro x y h
  have ha := congrFun h 0
  have hb := congrFun h 1
  have hc := congrFun h 2
  simp [frame] at ha hb hc
  have e := hc.resolve_right ht
  rw [e, sub_left_inj] at ha hb
  funext i
  fin_cases i
  · exact mul_left_cancel₀ hs ha
  · exact mul_left_cancel₀ hr hb
  · exact e

theorem conic_injective {t S R : K} (ht : t-1 ≠ 0) (hs : S ≠ 0) (hr : R ≠ 0)
    {z w c : K} (h : conic t S R z = c • conic t S R w) : c = 1 ∧ z = w := by
  unfold conic at h
  rw [← map_smul, ← map_smul] at h
  have e := frame_injective ht hs hr (embed_injective t h)
  have ha := congrFun e 0
  have hb := congrFun e 1
  have hc := congrFun e 2
  simp [nullVec] at ha hb hc
  have he : c = 1 := by linear_combination -(ha + hb) / 2
  rw [he, one_mul] at hc
  exact ⟨he, mul_left_cancel₀ (two_ne_zero (α := K)) hc⟩

end Period

end

end TruthMines.SevenMonodromy
