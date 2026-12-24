import TruthMines.BoussinesqPlaneBlowup.StepBase

/-!
# The pressure coefficient of a wave

For a wave with amplitude `c` on a flow driven by buoyancy, the main part of the change of the pressure
Hessian is `ψ'(z) Q |K|⁻² K ⊗ K` with `Q = c β K₂ - 2 c' K · T' + σ · K` and `K = (T₂, -T₁)`. Near the centre it
is close to its value at the centre times the envelope.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ} {hτ : 0 < τ} {W : WaveData τ} {ϑ : WaveField}

/-- The pressure coefficient of the wave, computed with the amplitude equation, the symmetry of the pressure
Hessian and the area condition. -/
theorem WaveData.Good.q_mul_Tsq (h : W.Good hτ) (hf : W.f = buoy τ ϑ) (sϑ : IsSmooth ϑ) (t : Time τ)
    (x : Lab) : ev W.q t x * W.Tsq t x =
      -(ev (d0 W.c) t x * buoyAt (slope ϑ x) W.n) * stretch W.n (gradAt hτ W.ξ x t) 0 -
        2 * ev (d1 W.c) t x * (stretch W.n (gradAt' hτ W.ξ x t) 0 * stretch W.n (gradAt hτ W.ξ x t) 1 -
          stretch W.n (gradAt' hτ W.ξ x t) 1 * stretch W.n (gradAt hτ W.ξ x t) 0) +
        (ev (W.σ 0) t x * stretch W.n (gradAt hτ W.ξ x t) 1 -
          ev (W.σ 1) t x * stretch W.n (gradAt hτ W.ξ x t) 0) := by
  have hp0 : W.pn 0 = -W.n 1 := rfl
  have hp1 : W.pn 1 = W.n 0 := rfl
  have hu := h.unit
  have hamp := congrArg (fun a => ev a t x) h.amp
  have hsym := congrArg (fun a => ev a t x) h.symm_GF
  have hdet := congrArg (fun a => ev a t x) h.jac
  have g0 := ev_Gn (hτ := hτ) hf h.smooth_ξ sϑ x t 0
  have g1 := ev_Gn (hτ := hτ) hf h.smooth_ξ sϑ x t 1
  have t0 : ∀ k, ev (d0 (W.t k)) t x =
      -W.n 1 * ev (d0 (grad lab W.ξ k 0)) t x + W.n 0 * ev (d0 (grad lab W.ξ k 1)) t x := fun k => by
    rw [WaveData.t, d0_add, d0_smul, d0_smul, ev_add, ev_smul, ev_smul, hp0, hp1]
  have t2 : ∀ k, stretch W.n (gradAt'' hτ W.ξ x t) k = ev (d2 (W.t k)) t x := stretch_gradAt'' W x t
  rw [t2] at g0 g1
  simp only [WaveData.Gn, ev_add, ev_smul, hp0, hp1, zero_ne_one, ite_true, ite_false, neg_zero,
    zero_sub] at g0 g1
  rw [Tsq_eq (hτ := hτ)]
  simp only [stretch_gradAt, stretch_gradAt', hp0, hp1]
  simp only [WaveData.q, WaveData.E, WaveData.e, WaveData.V, jacE, d0_add, d0_smul, d2_add, d2_smul,
    d0_jmul, d2_jmul, ev_add, ev_sub, ev_smul, ev_mul, ev_neg, ev_zero, hp0, hp1] at hamp hsym hdet ⊢
  rw [t0 0, t0 1] at hamp ⊢
  set c0 := ev (d0 W.c) t x
  set c1 := ev (d1 W.c) t x
  set c2 := ev (d2 W.c) t x
  set F00 := ev (d0 (grad lab W.ξ 0 0)) t x
  set F01 := ev (d0 (grad lab W.ξ 0 1)) t x
  set F10 := ev (d0 (grad lab W.ξ 1 0)) t x
  set F11 := ev (d0 (grad lab W.ξ 1 1)) t x
  set b0 := ev (d1 (W.t 0)) t x
  set b1 := ev (d1 (W.t 1)) t x
  set f0 := ev (d2 (W.t 0)) t x
  set f1 := ev (d2 (W.t 1)) t x
  set s0 := ev (W.σ 0) t x
  set s1 := ev (W.σ 1) t x
  set g00 := ev (W.G 0 0) t x
  set g01 := ev (W.G 0 1) t x
  set g10 := ev (W.G 1 0) t x
  set g11 := ev (W.G 1 1) t x
  set n0 := W.n 0
  set n1 := W.n 1
  set β := buoyAt (slope ϑ x) W.n
  set T0 := -n1 + (-n1 * F00 + n0 * F01) with hT0
  set T1 := n0 + (-n1 * F10 + n0 * F11) with hT1
  set X := T1 * (T0 * c2 + 2 * (b0 * c1) + f0 * c0 - s0 + c0 * (-n1 * g00 + n0 * g01)) -
    T0 * (T1 * c2 + 2 * (b1 * c1) + f1 * c0 - s1 + c0 * (-n1 * g10 + n0 * g11)) with hX
  linear_combination -((n0 + n0 * F00 + n1 * F01) * T0 + (n1 + n0 * F10 + n1 * F11) * T1) * hamp -
    ((1 + F00) * (1 + F11) - F01 * F10) * X * hu - X * hdet -
    c0 * (n0 ^ 2 + n1 ^ 2) * (T0 ^ 2 + T1 ^ 2) * hsym - c0 * T1 * g0 + c0 * T0 * g1

end TruthMines.BoussinesqPlaneBlowup
