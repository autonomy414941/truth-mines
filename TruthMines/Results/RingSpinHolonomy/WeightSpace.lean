module

public import TruthMines.Results.RingSpinHolonomy.Statement.Frames
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Spin representation at a fixed point of both rotations. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

/-- Signs selected by the nonzero entries of the mixed Clifford product. -/
def parity : Ix → ℂ := ![1, 1, -1, -1]

def opposite : Ix → Ix := ![3, 2, 1, 0]

/-- A four-tuple of coefficients in the weight basis. -/
def entry (F : EndS) (k : Ix) : ℂ := parity (opposite k) * F (opposite k) k

lemma plane₁_sq : plane₁ * plane₁ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [plane₁, one_apply]

lemma anti_support {F : EndS}
    (h : plane₁ * F = -(F * plane₁)) (k : plane₂ * F = -(F * plane₂))
    {i j : Ix} (hne : i ≠ opposite j) : F i j = 0 := by
  have a := congrArg (fun M : EndS => M i j) h
  have b := congrArg (fun M : EndS => M i j) k
  simp only [plane₁, plane₂, diagonal_mul, mul_diagonal, Matrix.neg_apply] at a b
  have elim (x : ℂ) (e : I * x = -(x * I)) : x = 0 := by
    apply (mul_eq_zero.mp (show (2 * I) * x = 0 by linear_combination e)).resolve_left
    exact mul_ne_zero two_ne_zero I_ne_zero
  have elim' (x : ℂ) (e : -I * x = -(x * -I)) : x = 0 :=
    elim x (by linear_combination -e)
  fin_cases i <;> fin_cases j <;> first
    | exact (hne rfl).elim
    | exact elim _ a
    | exact elim _ b
    | exact elim' _ a
    | exact elim' _ b

lemma anti_square {F : EndS} (h : plane₁ * F = -(F * plane₁)) :
    (1 + plane₁) * F = (plane₁ * F) * (1 + plane₁) := by
  have t : plane₁ * F * plane₁ = F := by
    rw [h, neg_mul, mul_assoc, plane₁_sq, mul_neg, mul_one, neg_neg]
  rw [add_mul, mul_add, t, one_mul, mul_one, add_comm]

lemma turn_cancel {F G : EndS} (h : plane₁ * F = -(F * plane₁))
    (k : turn₁ * F = G * turn₁) : G = plane₁ * F := by
  have t : turn₁ * (1 - plane₁) = (2 : EndS) := by
    unfold turn₁
    rw [add_mul, one_mul, mul_sub, mul_one, plane₁_sq]
    rw [← one_add_one_eq_two]
    abel
  have h' := congrArg (fun X : EndS => X * (1 - plane₁))
    (Eq.trans k.symm (anti_square h))
  change G * turn₁ * _ = plane₁ * F * turn₁ * _ at h'
  rw [mul_assoc G, mul_assoc (plane₁ * F), t] at h'
  ext i j
  have e := congrArg (fun X : EndS => X i j) h'
  simp only [mul_two, Matrix.add_apply] at e
  rw [← two_mul, ← two_mul] at e
  exact mul_left_cancel₀ two_ne_zero e

theorem common_zero {F G : EndS}
    (h₁ : plane₁ * F = -(F * plane₁)) (h₂ : plane₂ * F = -(F * plane₂))
    (ht : turn₁ * F = G * turn₁) (hc : CommonLine F G) : ∃ k, entry F k = 0 := by
  obtain ⟨v, hv, a, b, hf, hg⟩ := hc
  have hfg : F * G = -(G * F) := by
    rw [turn_cancel h₁ ht, ← mul_assoc, show F * plane₁ = -(plane₁ * F) by rw [h₁, neg_neg], neg_mul]
  have hab : (a * b) • v = 0 := by
    have z := congrArg (fun X : EndS => X *ᵥ v) hfg
    simp only [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, hf, hg, Matrix.mulVec_smul,
      smul_smul, mul_comm b a] at z
    have hz : (2 : ℂ) • ((a * b) • v) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp z
    exact (smul_eq_zero.mp hz).resolve_left two_ne_zero
  have ha : F *ᵥ v = 0 := by
    rcases mul_eq_zero.mp ((smul_eq_zero.mp hab).resolve_right hv) with h|h
    · simp [hf, h]
    · have t : plane₁ *ᵥ (plane₁ *ᵥ (F *ᵥ v)) = 0 := by
        rw [Matrix.mulVec_mulVec v plane₁ F, ← turn_cancel h₁ ht, hg, h, zero_smul,
          Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec (F *ᵥ v), plane₁_sq, Matrix.neg_mulVec,
        Matrix.one_mulVec, neg_eq_zero] at t
      exact t
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  refine ⟨k, ?_⟩
  have cc := congrFun ha (opposite k)
  change (∑ i, F (opposite k) i * v i) = (0 : ℂ) at cc
  rw [Finset.sum_eq_single k] at cc
  · exact mul_eq_zero_of_right _ ((mul_eq_zero.mp cc).resolve_right hk)
  · intro i _ hi
    have he : opposite k ≠ opposite i := by
      have hh : Function.Injective opposite := by
        have hl : Function.LeftInverse opposite opposite := by
          intro j
          fin_cases j <;> rfl
        exact hl.injective
      exact fun e => hi (hh e.symm)
    rw [anti_support h₁ h₂ he, zero_mul]
  · simp

end TruthMines.Results.RingSpinHolonomy
