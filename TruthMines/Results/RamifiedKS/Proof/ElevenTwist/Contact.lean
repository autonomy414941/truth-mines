module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.Basic

/-!
# Intersection multiplicity of the tilted mirror with the central leaf

The function B is the local transverse parameter of the moving curves
on the modified surface. Restriction to the mirror has a double zero.
We compare the two second derivatives via their common tangent.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter
open scoped Topology

def arc (a t : ℂ) : ℂ × ℂ := (t,a*t^2)
def speed (a t : ℂ) : ℂ × ℂ := (1,2*a*t)

@[simp] theorem arc_zero (a : ℂ) : arc a 0 = 0 := by simp [arc]
@[simp] theorem speed_zero (a : ℂ) : speed a 0 = (1,0) := by simp [speed]

theorem arc_deriv (a t : ℂ) : HasDerivAt (arc a) (speed a t) t := by
  have hh := (hasDerivAt_id' t).prodMk (((hasDerivAt_id' t).pow 2).const_mul a)
  unfold arc
  simpa [speed,mul_assoc,mul_left_comm,mul_comm] using hh

theorem speed_deriv (a t : ℂ) : HasDerivAt (speed a) (0,2*a) t := by
  unfold speed
  simpa using (hasDerivAt_const t (1:ℂ)).prodMk ((hasDerivAt_id' t).const_mul (2*a))

variable {B : ℂ × ℂ → ℂ} (hB : AnalyticAt ℂ B 0)

include hB

theorem first_contact (a : ℂ) :
    deriv (B ∘ arc a) 0 = fderiv ℂ B 0 (1,0) := by
  have h : AnalyticAt ℂ B (arc a 0) := by simpa
  simpa using (h.differentiableAt.hasFDerivAt.comp_hasDerivAt _ (arc_deriv a 0)).deriv

theorem second_contact (a : ℂ) :
    deriv (deriv (B ∘ arc a)) 0 =
      fderiv ℂ (fderiv ℂ B) 0 (1,0) (1,0) + fderiv ℂ B 0 (0,2*a) := by
  have h : AnalyticAt ℂ B (arc a 0) := by simpa
  have he : deriv (B ∘ arc a) =ᶠ[𝓝 0] fun t => fderiv ℂ B (arc a t) (speed a t) := by
    filter_upwards [(arc_deriv a 0).continuousAt.eventually h.eventually_analyticAt] with t ht
    exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt _ (arc_deriv a t)).deriv
  rw [he.deriv_eq]
  have hd := (h.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt _ (arc_deriv a 0)).clm_apply
    (speed_deriv a 0)
  simpa [Function.comp_def] using hd.deriv

theorem double_contact (hz : ∀ᶠ t : ℂ in 𝓝 0, B (t,0) = 0)
    (hn : fderiv ℂ B 0 (0,1) ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    AnalyticAt ℂ (B ∘ arc a) 0 ∧ analyticOrderAt (B ∘ arc a) 0 = (↑(2:ℕ)) := by
  have h₀ : B ∘ arc 0 =ᶠ[𝓝 0] fun _ => 0 := by
    simpa [EventuallyEq,Function.comp_def,arc] using hz
  have h₁ := h₀.deriv_eq
  have h₂ := h₀.deriv.deriv_eq
  rw [first_contact hB] at h₁
  rw [second_contact hB] at h₂
  simp [show ((0,0) : ℂ × ℂ) = 0 from rfl] at h₁ h₂
  have h₃ : deriv (deriv (B ∘ arc a)) 0 ≠ 0 := by
    have hh : ((0,2*a) : ℂ × ℂ) = (2*a) • ((0,1) : ℂ × ℂ) := by simp
    rw [second_contact hB,h₂,zero_add,hh,map_smul]
    exact smul_ne_zero (mul_ne_zero two_ne_zero ha) hn
  have h₄ : AnalyticAt ℂ (B ∘ arc a) 0 :=
    AnalyticAt.comp (by simpa) (by unfold arc; fun_prop)
  have h₅ : (B ∘ arc a) 0 = 0 := by rw [Function.comp_apply,arc_zero]; exact hz.self_of_nhds
  have h₆ := h₄.deriv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    ((first_contact hB a).trans h₁) h₃
  refine ⟨h₄,?_⟩
  have hc := h₄.analyticOrderAt_deriv_add_one
  rw [h₅,h₆] at hc
  simpa only [sub_zero,Nat.cast_ofNat,one_add_one_eq_two] using hc.symm

end Tilt

end Bend

end

end TruthMines.ElevenTwist
