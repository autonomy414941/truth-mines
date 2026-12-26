module

public import TruthMines.Results.SubWeyl.Collar

/-!
# Integration by parts in the unit window

The denominator suggested by the geometric series will cancel between
the two embeddings. The integration identity here has no singular parameters.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real Set MeasureTheory
open scoped ContDiff

variable {u : ℝ} (hu : 1 < u)

private def scaledDamp (hu : 1 < u) (ρ : ℂ) (x : ℝ) :=
  (absPower ρ u)⁻¹ * mellinWindow (damp hu) ρ (u*x)

private theorem scaled_int (ρ : ℂ) : Integrable (scaledDamp hu ρ) :=
  ((integrable_comp_mul_left_iff _ (zero_lt_one.trans hu).ne').mpr
    ((damp_shape hu).window ρ).int).const_mul _

private theorem scaled_integral (ρ : ℂ) :
    (∫ x, scaledDamp hu ρ x) =
      (absPower (1+ρ) u)⁻¹ * mellinInt (damp hu) ρ := by
  have hp := zero_lt_one.trans hu
  unfold scaledDamp
  rw [integral_const_mul,Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hp),Complex.real_smul,Complex.ofReal_inv,
    shift_one ρ hp,mul_inv_rev,mul_assoc,mellinInt]

private def cutDeriv (hu : 1 < u) (x : ℝ) : ℂ :=
  ↑(deriv (gate hu) x - deriv (gate hu) (u*x)*u)

private theorem pair_deriv (ρ : ℂ) (x : ℝ) :
    (x:ℂ)*absPower ρ x*cutDeriv hu x =
      mellinWindow (damp hu) ρ x - scaledDamp hu ρ x := by
  by_cases hx : x = 0
  · simp [hx,scaledDamp,mellinWindow,damp]
  simp only [cutDeriv,mellinWindow,scaledDamp,damp,absPower_mul ρ (zero_lt_one.trans hu).ne' hx]
  push_cast
  have h := absPower_ne ρ u
  field_simp

theorem band_mellin (ρ : ℂ) :
    (1+ρ)*mellinInt (band hu) ρ =
      -(1-(absPower (1+ρ) u)⁻¹) * mellinInt (damp hu) ρ := by
  let f := fun x : ℝ => (x:ℂ)*absPower ρ x
  let g := fun x : ℝ => (band hu x:ℂ)
  let f' := fun x : ℝ => (1+ρ)*absPower ρ x
  have hf : ∀ x ∈ tsupport g, HasDerivAt f (f' x) x := by
    intro x hx
    have hs : tsupport g ⊆ tsupport (band hu) :=
      closure_mono (fun y hy e => hy (by simp [g,e]))
    exact weighted_deriv ρ (fun e => (band_shape hu).away (e ▸ hs hx))
  have he : (fun x => f x*cutDeriv hu x) =
      fun x => mellinWindow (damp hu) ρ x - scaledDamp hu ρ x := funext (pair_deriv hu ρ)
  have he' : (fun x => f' x*g x) = fun x => (1+ρ)*mellinWindow (band hu) ρ x := by
    ext1 x
    unfold f' g mellinWindow
    ring
  have h₁ : Integrable (f * cutDeriv hu) := by
    change Integrable (fun x => f x*cutDeriv hu x)
    rw [he]
    exact ((damp_shape hu).window ρ).int.sub (scaled_int hu ρ)
  have h₂ : Integrable (f' * g) := by
    change Integrable (fun x => f' x*g x)
    rw [he']
    exact ((band_shape hu).window ρ).int.const_mul _
  have h₃ : Integrable (f * g) := by
    have ee : f*g = fun x : ℝ => (x:ℂ)*mellinWindow (band hu) ρ x := by
      ext1 x
      simp only [Pi.mul_apply,f,g,mellinWindow]
      ring
    rw [ee]
    exact (((band_shape hu).window ρ).left Complex.ofRealCLM.contDiff).int
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable (v' := cutDeriv hu) hf
    (fun x _ => band_deriv hu x) h₁ h₂ h₃
  rw [he,he',integral_sub ((damp_shape hu).window ρ).int (scaled_int hu ρ),
    scaled_integral hu,integral_const_mul] at hi
  change mellinInt (damp hu) ρ - _ = -((1+ρ)*mellinInt (band hu) ρ) at hi
  linear_combination hi


end TruthMines.Results.SubWeyl
