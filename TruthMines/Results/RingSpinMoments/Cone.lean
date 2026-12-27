module

public import TruthMines.Results.RingSpinMoments.NullFrame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Both chiralities are tested in a fixed Cartesian frame. -/
@[expose] public noncomputable section
open Matrix Complex
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


def direction (ε : Bool) : Vec := ![1,0,sign ε * I,0]

def tangent (τ ε : Bool) : Vec := ![0,1,0,sign τ * sign ε * I]

lemma direction_null (ε : Bool) : Null (direction ε) := by
  cases ε <;> simp [Null, direction, sign, Fin.sum_univ_four]

lemma direction_ne (ε : Bool) : direction ε ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [direction] at this

lemma tangent_pair (τ ε : Bool) :
    direction ε ⬝ᵥ tangent τ ε = 0 ∧ tangent τ ε ⬝ᵥ tangent τ ε = 0 ∧
      tangent τ ε ⬝ᵥ tangent (!τ) ε = 2 := by
  cases ε <;> cases τ <;>
    simp [direction,tangent,sign,dotProduct,Fin.sum_univ_four] <;> ring

lemma plane_null (τ : Bool) (a b : ℂ) :
    planeOne τ a b ⬝ᵥ planeOne τ a b = 0 ∧
      planeTwo τ a b ⬝ᵥ planeTwo τ a b = 0 ∧
      planeOne τ a b ⬝ᵥ planeTwo τ a b = 0 := by
  cases τ <;>
    simp [planeOne,planeTwo,dotProduct,Fin.sum_univ_four,sign] <;>
    constructor <;> try constructor
  all_goals ring_nf
  all_goals simp [Complex.I_sq]

lemma choose_direction (τ : Bool) {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ ε, direction ε ⬝ᵥ planeOne τ a b ≠ 0 := by
  by_contra! he
  have h₁ := he true
  have h₂ := he false
  simp [direction,planeOne,dotProduct,Fin.sum_univ_four,sign] at h₁ h₂
  have ha : a = 0 := by linear_combination (h₁+h₂)/2
  have hb : I*b = 0 := by linear_combination (h₂-h₁)/2
  exact h.elim (fun ne => ne ha) (fun ne => (mul_ne_zero I_ne_zero ne) hb)

lemma screen_decomposition (τ ε : Bool) (a b : ℂ) :
    let n := direction ε
    let P := planeOne τ a b
    let Q := planeTwo τ a b
    (n ⬝ᵥ P) • Q - (n ⬝ᵥ Q) • P =
      (-sign ε * I * (n ⬝ᵥ P) * (a + sign ε*I*b)) • n +
        (sign ε * (n ⬝ᵥ P)^2) • tangent τ ε := by
  dsimp only
  have hi : I^3 = -I := by rw [pow_succ, I_sq, neg_one_mul]
  funext i
  cases τ <;> cases ε <;> fin_cases i <;>
    simp [planeOne,planeTwo,direction,tangent,dotProduct,Fin.sum_univ_four,sign] <;>
    ring_nf <;> simp [hi, Complex.I_sq] <;> ring

end Kelvin

end TruthMines.Results.RingSpinMoments
