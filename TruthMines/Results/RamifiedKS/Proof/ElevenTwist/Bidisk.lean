module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.DoubleCoord

/-!
# Simultaneous positivity on the full pairs of disks
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Tilt

open scoped ComplexConjugate

def doublePeriod (u : ℝ) (l r : ℂ) :=
  period u (radial u l r,signAxis u l r)

def primary (u : ℝ) (l r : ℂ) : Four ℂ :=
  frame (u:ℂ) (xCoord u * (1 + l*r)) (yCoord u * (1 - l*r))
    (radial u l r) (signAxis u l r)

def opposite (u : ℝ) (l r : ℂ) : Four ℂ :=
  frame (u:ℂ) (xCoord u * (1 + l*r)) (-yCoord u * (1 - l*r))
    (radial u r l) (signAxis u r l)

variable {u : ℝ}

theorem primary_form (hu : u^2 = u+1) (hp : 1 < u) (l r : ℂ) :
    doublePeriod u l r = place (u:ℂ) (primary u l r) := by
  simp only [doublePeriod,period,line,product_chart hu hp,primary]

theorem opposite_form (hu : u^2 = u+1) (hp : 1 < u) (l r : ℂ) :
    (fun i => conj (doublePeriod u l r i)) =
      place (u:ℂ) (opposite u (conj l) (conj r)) := by
  rw [primary_form hu hp]
  have h : conj (xCoord u) = xCoord u := by simp [xCoord]
  have k : conj (yCoord u) = -yCoord u := by simp [yCoord]
  funext i
  fin_cases i <;> simp [place,primary,opposite,frame,map_ofNat,h,k,(signed_conj u l r).1,
    (signed_conj u l r).2,c]

theorem cross_form (hu : u^2 = u+1) (hp : 1 < u) (l r L R : ℂ) :
    pair (u:ℂ) (primary u l r) (opposite u L R) = -2 * ((1-l*L)*(1-r*R)) := by
  have hh : (u:ℂ)^2 = u+1 := by exact_mod_cast hu
  unfold primary opposite
  rw [gram hh]
  linear_combination -(1+l*r)*(1+L*R)*left_unit hp + (1-l*r)*(1-L*R)*right_unit hp +
    signed_pair hu hp l r R L

theorem in_disk (hu : u^2 = u+1) (hp : 1 < u) {l r : ℂ}
    (hl : ‖l‖ < 1) (hr : ‖r‖ < 1) :
    GoodPeriod u (radial u l r, signAxis u l r) := by
  have hc : (u:ℂ)^2 = u+1 := by exact_mod_cast hu
  have h₁ : 0 < 1 - ‖l‖^2 := by nlinarith [norm_nonneg l]
  have h₂ : 0 < 1 - ‖r‖^2 := by nlinarith [norm_nonneg r]
  have h₃ := period_null hu hp (radial u l r, signAxis u l r)
  refine ⟨eigen hc _,h₃.1,h₃.2,?_,?_⟩
  · change 0 < (doublePeriod u l r ⬝ᵥ scalar ℂ eight *ᵥ
      (fun i => conj (doublePeriod u l r i))).re
    rw [opposite_form hu hp,primary_form hu hp,place_pair hc,cross_form hu hp]
    rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    rw [show -(2+(u:ℂ)) * (-2*((1-(↑(‖l‖^2):ℂ))*(1-(↑(‖r‖^2):ℂ)))) =
        Complex.ofReal ((2+u)*2*((1-‖l‖^2)*(1-‖r‖^2))) by push_cast;ring]
    rw [Complex.ofReal_re]
    positivity
  · change 0 < (doublePeriod u l r ⬝ᵥ scalar ℂ scaled *ᵥ
      (fun i => conj (doublePeriod u l r i))).re
    rw [opposite_form hu hp,primary_form hu hp,place_pair_scaled hc,cross_form hu hp]
    rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    rw [show -(3+2*(u:ℂ))*((2+u)*(-2*((1-(↑(‖l‖^2):ℂ))*(1-(↑(‖r‖^2):ℂ))))) =
        Complex.ofReal ((3+2*u)*(2+u)*2*((1-‖l‖^2)*(1-‖r‖^2))) by push_cast;ring]
    rw [Complex.ofReal_re]
    positivity

end Tilt

end Bend

end

end TruthMines.ElevenTwist
