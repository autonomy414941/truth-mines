module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Radius


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Complex (I)

/-- Ordinary and magnetic entries in compact radial coordinates. -/
def rayLap (s t : ℝ) (u : X) : Jet :=
  jet (radial t u)
    (2 * (s : ℂ) * u 0 * Real.sinc (t*u 0)) (2 * (s : ℂ) * u 1 * Real.sinc (t*u 1))
    (2 * (s : ℂ)^2 * Real.cos (t*u 0)) 0 (2 * (s : ℂ)^2 * Real.cos (t*u 1)) 0 0 0 0

def magnetic (d : ℝ) (p : X) : Block := fun i j =>
  vector d p i j - if i = j then lap d p else 0

def rayA (s t : ℝ) (u : X) : Block := fun i j =>
  (if i = j then rayLap s t u else 0) + (s : ℂ)^2 • magnetic (s*t) (t • u) i j

def rayG (t : ℝ) (u : X) (i : Axis) : Jet :=
  let z := t * u i
  let a := phase z
  line i ((u i * Real.sinc (z/2) * Real.sin (z/2) : ℝ) -
    I * (u i * Real.sinc z : ℝ)) (-I * a) (t * a)

lemma lap_rescale {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (u : X) :
    (s : ℂ)^2 • lap (s*t) (t • u) = rayLap s t u := by
  have ha : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hb : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hfirst (i : Axis) :
      (s : ℂ)^2 * ((2 * Real.sin (t*u i/2) / (s*t) : ℝ) : ℂ)^2 =
      (((u i * Real.sinc (t*u i/2))^2 : ℝ) : ℂ) := by
    rw [two_sin_half]
    push_cast
    field_simp
  have hsecond (i : Axis) :
      (s : ℂ)^2 * (2 * Real.sin (t*u i) / ((s*t : ℝ) : ℂ)) =
        2 * (s : ℂ) * u i * Real.sinc (t*u i) := by
    rw [sin_sinc]
    push_cast
    field_simp
  funext k
  fin_cases k <;>
    simp [lap, rayLap, radial, jet, PiLp.smul_apply, Finset.mul_sum, -Complex.ofReal_mul,
      -Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_div, -Complex.ofReal_pow,
      hfirst, hsecond] <;> ring

lemma vector_rescale {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (u : X) :
    (s : ℂ)^2 • vector (s*t) (t • u) = rayA s t u := by
  funext i j
  by_cases h : i = j
  · simp [rayA, magnetic, h, smul_sub, lap_rescale hs ht]
  · simp [rayA, magnetic, h]

lemma grad_rescale {t : ℝ} (ht : t ≠ 0) (u : X) : grad t (t • u) = rayG t u := by
  funext i
  have hx : (1 - Real.cos (t*u i))/t =
      u i * Real.sinc (t*u i/2) * Real.sin (t*u i/2) := by
    rw [cos_half, sq, ← mul_assoc, two_sin_half]
    field_simp
  have hy : Real.sin (t*u i)/t = u i * Real.sinc (t*u i) := by
    rw [sin_sinc]
    field_simp
  simp only [grad, rayG, PiLp.smul_apply, smul_eq_mul]
  congr 1
  rw [← hx, ← hy, phase]
  push_cast
  ring

lemma rayLead (s t : ℝ) (u : X) (i : Axis) :
    rayA s t u i i 0 = (radial t u : ℂ) := by
  simp only [rayA, magnetic, vector, ite_true, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    rayLap]
  split_ifs <;> simp [jet]

lemma ray_zero (t : ℝ) (u : X) :
    rayA 0 t u = (radial t u : ℂ) • eye := by
  funext i j k
  by_cases h : i = j
  · fin_cases k <;> simp [rayA, rayLap, h, eye, atom, jet]
  · simp [rayA, h, eye]

lemma rayLap_limit {u : X} (hu : ‖u‖ = 1) : rayLap 1 0 u = flatLap (u 0) (u 1) := by
  simp [rayLap, flatLap, radial_zero, hu]

lemma rayG_limit (u : X) : rayG 0 u = flatG u := by
  funext i
  simp [rayG, flatG, phase_zero]

set_option maxHeartbeats 800000 in
lemma rayA_limit {u : X} (hu : ‖u‖ = 1) : rayA 1 0 u = flatA (u 0) (u 1) := by
  funext i j
  simp only [rayA, magnetic, vector, rayLap_limit hu, one_mul, zero_smul, Complex.ofReal_one,
    one_pow, one_smul]
  fin_cases i <;> fin_cases j <;>
    simp [diag, flatA, flatLap, spin, pol, phase_zero] <;>
    funext k <;> fin_cases k <;> simp [jet] <;> ring

end

end TruthMines.Results.WilsonThinSlope
