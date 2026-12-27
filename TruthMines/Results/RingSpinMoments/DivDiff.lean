module

public import TruthMines.Results.RingSpinMoments.RingDiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Divided differences commute with restriction to the diagonal. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


variable {S T : Type*} [CommRing S] [Algebra ℂ S] [CommRing T] [Algebra ℂ T]

lemma divided {x y : S} (φ : S →ₐ[ℂ] T) (he : φ y = φ x) (p : ℂ[X]) :
    ∃ b : S, aeval x p - aeval y p = (x-y)*b ∧
      φ b = aeval (φ x) (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0,by simp,by simp⟩
  | add p q ih jh =>
    obtain ⟨b,hb,hb'⟩ := ih
    obtain ⟨c,hc,hc'⟩ := jh
    exact ⟨b+c,by rw [map_add,map_add]; linear_combination hb+hc,
      by rw [map_add,map_add,map_add,hb',hc']⟩
  | monomial k a ih =>
    obtain ⟨b,hb,hb'⟩ := ih
    rw [pow_succ,← mul_assoc]
    refine ⟨b*x + aeval y (C a * X^k),?_,?_⟩
    · rw [map_mul, map_mul (aeval y) (C a * X^k), aeval_X, aeval_X]
      linear_combination x*hb
    · rw [derivative_mul,derivative_X,mul_one,map_add,map_mul,hb',
        ← aeval_algHom_apply, he,map_add (aeval (φ x)) _ (C a * X^k),map_mul _ _ X,aeval_X]

lemma RingData.angular_difference (r : RingData) {x y : S} (φ : S →ₐ[ℂ] T)
    (he : φ y = φ x) [IsDomain T] :
    ∃ b : S, r.fStar y x - r.fStar x y = (x-y)*b ∧ Ratio (φ x) (φ b) := by
  let D := r.fLeft-r.fRight
  obtain ⟨g,hg,hg'⟩ := divided φ he r.G
  obtain ⟨e,hd,hd'⟩ := divided φ he D
  refine ⟨algebraMap ℂ S r.radialFactor * (aeval y r.G * e - g * aeval y D),?_,?_⟩
  · simp only [D,map_sub] at hd
    simp only [fStar,D,map_sub]
    linear_combination algebraMap ℂ S r.radialFactor *
      (aeval y r.G * hd - (aeval y r.fLeft - aeval y r.fRight) * hg)
  · rw [map_mul, AlgHom.commutes,map_sub,map_mul,map_mul,← aeval_algHom_apply,
      ← aeval_algHom_apply,he,hg',hd']
    exact (Ratio.scalar _ _).mul (((Ratio.polynomial _ _).mul
      (Ratio.polynomial _ _)).sub ((Ratio.polynomial _ _).mul (Ratio.polynomial _ _)))

namespace RingData

variable [IsDomain S] (r : RingData)

lemma jStar_ratio (u : S) : Ratio u (r.jStar u u) := by
  simpa only [r.map_jStar,aeval_X] using Ratio.polynomial u (r.jStar X X)

lemma shift_ratio (s : ℂ) (u : S) : Ratio u (r.shiftSq s u u) := by
  simpa only [r.map_shiftSq,aeval_X] using Ratio.polynomial u (r.shiftSq s X X)

lemma lapse_ratio (u : S) : Ratio u (r.lapseFactor u u) := by
  simpa only [r.map_lapseFactor,aeval_X] using Ratio.polynomial u (r.lapseFactor X X)

end RingData

end TruthMines.Results.RingSpinMoments
