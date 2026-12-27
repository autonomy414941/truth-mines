module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-!
# Two strict interior midpoint violations for the commuting pair slice

The one-variable slice varies only the in-plane link parameter, keeping
both transverse angles fixed. The zero of energy is arbitrary.
-/

@[expose] public section
namespace PairCap
noncomputable section
open Real

def a (t : ℝ) := 2 * arctan t
def C (t : ℝ) := (1-t^2)/(1+t^2)
def S (t : ℝ) := 2*t/(1+t^2)

theorem cs (t : ℝ) : cos (a t) = C t ∧ sin (a t) = S t := by
  have h : 0 < 1+t^2 := by positivity
  unfold a C S
  rw [cos_two_mul, sin_two_mul, cos_arctan, sin_arctan, div_pow, sq_sqrt h.le]
  constructor
  · field_simp
    ring
  · rw [mul_assoc, div_mul_div_comm, mul_self_sqrt h.le]
    ring

def N (r x : ℝ) := 26 + 24*cos (2*r) + 8*cos (2*r+2*x) + 6*cos (2*x)

def energy (p r x : ℝ) :=
  -(2*p*cos x) + 2*(√(N r x)-cos (2*r+2*x)-cos (r+2*x))

theorem caps (t d u : ℝ) (ht : 0 ≤ t) (hd : 0 ≤ d) (hu : 2*t+2*d < u) :
    a t+a d ∈ Set.Ioo (-u) u ∧ a t-a d ∈ Set.Ioo (-u) u ∧ a t ∈ Set.Ioo (-u) u := by
  have h₁ := arctan_le_self ht
  have h₂ := arctan_le_self hd
  have h₃ := arctan_nonneg.mpr ht
  have h₄ := arctan_nonneg.mpr hd
  simp only [a, Set.mem_Ioo]
  constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

def Test (p t d u y : ℝ) :=
  a t ∈ Set.Ioo (-u) u ∧
  a t+a d ∈ Set.Ioo (-u) u ∧ a t-a d ∈ Set.Ioo (-u) u ∧
  energy p (a t) (a t+a d) + energy p (a t) (a t-a d) + y <
     2*energy p (a t) (a t)

theorem nonconvex {p t d u y : ℝ} (h : Test p t d u y) (hy : 0 ≤ y) :
    ¬ConvexOn ℝ (Set.Ioo (-u) u) (energy p (a t)) := by
  rintro ⟨_, hc⟩
  obtain ⟨_, h₁, h₂, h₃⟩ := h
  have hh := hc h₁ h₂ (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show 1/2*(a t+a d)+1/2*(a t-a d) = a t by ring] at hh
  linarith only [hy, hh, h₃]

theorem test {p t d u y e f g : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (hu : 2*t+2*d < u)
    (he : 0 ≤ e) (hf : 0 ≤ f)
    (hp : N (a t) (a t+a d) ≤ e^2) (hm : N (a t) (a t-a d) ≤ f^2)
    (hz : g^2 ≤ N (a t) (a t))
    (hc : let E := fun x z => -(2*p*cos x) + 2*(z-cos (2*a t+2*x)-cos (a t+2*x))
          E (a t+a d) e+E (a t-a d) f+y < 2*E (a t) g) : Test p t d u y := by
  obtain ⟨h₁,h₂,h₃⟩ := caps t d u ht hd hu
  refine ⟨h₃,h₁,h₂,?_⟩
  dsimp only at hc
  unfold energy
  linarith only [hc, (Real.sqrt_le_iff.mpr ⟨he,hp⟩),
    (Real.sqrt_le_iff.mpr ⟨hf,hm⟩), (Real.le_sqrt_of_sq_le hz)]


set_option maxHeartbeats 1200000 in
theorem violationA : Test 1 0.23 0.009 0.48 0.00020 := by
  have h := cs (23/100)
  have k := cs (9/1000)
  apply test (e := 6.49713940) (f := 6.56596839) (g := 6.53173508) <;>
    norm_num [N, cos_add, sin_add, cos_sub, sin_sub, cos_two_mul, sin_two_mul, h.1, h.2,
      k.1, k.2, C, S]

set_option maxHeartbeats 1200000 in
theorem violationB : Test 2 0.265 0.009 0.55 0.00032 := by
  have h := cs (53/200)
  have k := cs (9/1000)
  apply test (e := 6.08285006) (f := 6.15448019) (g := 6.11872814) <;>
    norm_num [N, cos_add, sin_add, cos_sub, sin_sub, cos_two_mul, sin_two_mul, h.1, h.2,
      k.1, k.2, C, S]

theorem failureA :
    ¬ConvexOn ℝ (Set.Ioo (-0.48) 0.48) (energy 1 (a 0.23)) :=
  nonconvex violationA (by norm_num)

theorem failureB :
    ¬ConvexOn ℝ (Set.Ioo (-0.55) 0.55) (energy 2 (a 0.265)) :=
  nonconvex violationB (by norm_num)

end
end PairCap

