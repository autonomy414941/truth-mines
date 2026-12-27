module

public import TruthMines.Results.RingSpinMoments.RationalImage
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The angular metric and the mixed radial coefficient determine the radial equation. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


namespace RingData

variable {S : Type*} [CommRing S] [IsDomain S] [Algebra ℂ S] (δ : Derivation ℂ S S)
  (r : RingData) {u w d : S} {c : ℂ}

lemma radial_equation (hw : w ≠ 0) (hc : c ≠ 0)
    (h₁ : w*d^2 = algebraMap ℂ S c * aeval u r.G)
    (h₂ : 4*w*aeval u r.P * δ u = d*aeval u r.G * δ w) :
    2*aeval u r.G * δ d - aeval u (derivative r.G) * δ u * d =
      -4*aeval u r.P * δ u := by
  let a := algebraMap ℂ S c
  have ha : a ≠ 0 := by simpa [a] using hc
  change w*d^2 = a * aeval u r.G at h₁
  have hd := congrArg δ h₁
  have hz : δ a = 0 := δ.map_algebraMap c
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, hz, δ.map_aeval] at hd
  apply mul_left_cancel₀ (mul_ne_zero hw ha)
  linear_combination w*d*hd + a*h₂ - (d*δ w + 2*w*δ d)*h₁

lemma no_rational_parameterization (hw : w ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hw' : δ w ≠ 0)
    (h₁ : w*d^2 = algebraMap ℂ S c * aeval u r.G)
    (h₂ : 4*w*aeval u r.P * δ u = d*aeval u r.G * δ w)
    {p q : ℂ[X]} (hq : q ≠ 0) (hp : aeval u p = d * aeval u q) : False := by
  have hg : aeval u r.G ≠ 0 := by
    intro hg
    rw [hg, mul_zero] at h₁
    exact mul_ne_zero hw (pow_ne_zero 2 hd) h₁
  have hu : δ u ≠ 0 := by
    intro hu
    rw [hu, mul_zero] at h₂
    exact mul_ne_zero (mul_ne_zero hd hg) hw' h₂.symm
  exact r.obstruct δ hu (r.radial_equation δ hw hc h₁ h₂) hq hp

end RingData

end TruthMines.Results.RingSpinMoments
