module

public import TruthMines.MixedRamification.Displacement
public import TruthMines.MixedRamification.Conic

/-!
# The sign in the automorphy law

Each local operator fixes the period at its centre. Its action on
the holomorphic line times the complex derivative is minus one.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

variable {a : Sq 6} {v : Six} {u : space}

theorem Reflects.positive (h : Reflects a v) (e : frame u = project v) :
    0 < discriminant u := by
  have hh := h.time
  rw [← e, frame_norm] at hh
  unfold discriminant
  unfold lorentz at hh
  simpa only [sq] using (neg_neg_iff_pos.mp hh)

theorem Reflects.action_on_frame (h : Reflects a v) (e : frame u = project v) (x : space) :
    discriminant u • realAction a (frame x) =
      discriminant u • frame x - (2 * lorentz u x) • frame u := by
  obtain ⟨b,hb⟩ := h.displacement x
  have ht : realAction a (frame u) = -frame u := by rw [e, h.reverse]
  have hs := h.polar (frame u) (frame x)
  rw [ht, map_neg, LinearMap.neg_apply, frame_pair] at hs
  rw [← e] at hb
  have hz := congrArg (qR.polarBilin (frame u)) hb
  rw [map_sub, map_smul, smul_eq_mul, frame_pair, frame_pair] at hz
  have he : discriminant u * b = 2 * lorentz u x := by
    simp only [discriminant, sq, lorentz] at *
    linarith
  have hd := congrArg (fun z : RV => discriminant u • z) hb
  simp only [smul_sub, smul_smul, he] at hd
  rw [← hd]
  abel

def toC (x : space) : Fin 3 → ℂ := fun i => x i

def polarC (x y : Fin 3 → ℂ) : ℂ := x 0*y 0 - x 1*y 1 - x 2*y 2

theorem null_action {x : space} (hx : 0 < discriminant x)
    {z : ℂ} (hz : 0 < z.im) :
    den x z ^ 2 • nullVec (half x z) =
      (2 * polarC (toC x) (nullVec z)) • toC x - (discriminant x : ℂ) • nullVec z := by
  have hd := den_nonzero hx hz
  funext i
  fin_cases i <;> simp [half, nullVec, toC, polarC, discriminant] <;>
    field_simp <;> unfold den num <;> ring

theorem extend_re (f : RV →ₗ[ℝ] ℝ) (w : Fin 3 → ℂ) :
    (extend f w).re = f (frame (realPart w)) := by
  simp [extend, frame, realPart, mul_comm]

theorem extend_im (f : RV →ₗ[ℝ] ℝ) (w : Fin 3 → ℂ) :
    (extend f w).im = f (frame (imagPart w)) := by
  simp [extend, frame, imagPart, mul_comm]

theorem Reflects.extend_action (h : Reflects a v) (e : frame u = project v)
    (f : RV →ₗ[ℝ] ℝ) (w : Fin 3 → ℂ) :
    (discriminant u : ℂ) * extend (f.comp (realAction a)) w =
      (discriminant u : ℂ) * extend f w - (2 * polarC (toC u) w) * (f (frame u) : ℂ) := by
  have hh (x : space) := congrArg f (h.action_on_frame e x)
  simp only [map_sub, map_smul, smul_eq_mul] at hh
  apply Complex.ext
  · simpa [extend_re, polarC, toC, realPart, lorentz] using hh (realPart w)
  · simpa [extend_im, polarC, toC, imagPart, lorentz] using hh (imagPart w)

theorem equivariant (h : Reflects a v) (e : frame u = project v)
    {z : ℂ} (hz : 0 < z.im) (f : RV →ₗ[ℝ] ℝ) :
    deriv (half u) z * periodLine z (f.comp (realAction a)) = -periodLine (half u z) f := by
  have hp := h.positive e
  have hh := congrArg (extend f) (null_action hp hz)
  have he : extend f (toC u) = (f (frame u) : ℂ) := by
    simp [extend, toC, frame, mul_comm]
  have hs (c : ℂ) (w : Fin 3 → ℂ) : extend f (c • w) = c * extend f w := by
    simp [extend]
    ring
  have hd (w y : Fin 3 → ℂ) : extend f (w-y) = extend f w - extend f y := by
    simp [extend]
    ring
  rw [hs, hd, hs, hs, he] at hh
  rw [(automorphy hp hz).deriv, periodLine, periodLine, div_mul_eq_mul_div,
    div_eq_iff (pow_ne_zero _ (den_nonzero hp hz)), h.extend_action e]
  linear_combination hh

end Family

end

end TruthMines.MixedRamification
