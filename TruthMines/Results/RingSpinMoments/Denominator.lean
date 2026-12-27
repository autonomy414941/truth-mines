module

public import TruthMines.Results.RingSpinMoments.MultipleRoot
public import TruthMines.Results.RingSpinMoments.NoRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The only possible finite pole on a balanced ring. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


namespace RingData

variable (r : RingData)

/-- The linear factor of the extremal quartic which has multiplicity two. -/
def repeated : ℂ[X] := 1 + C (r.z:ℂ)*X

lemma repeated_eq {a : ℂ} (ha : 1 + (r.z:ℂ) * a = 0) :
    r.repeated = C (r.z:ℂ) * (X-C a) := by
  have hh := congrArg (C : ℂ →+* ℂ[X]) ha
  simp only [map_add,map_zero,map_one,map_mul] at hh
  unfold repeated
  linear_combination hh

lemma denominator {b p q : ℂ[X]} (h : Solves r.G b p q) (hn : q ≠ 0) (hc : IsCoprime p q) :
    (∃ k : ℂ, k ≠ 0 ∧ q = C k) ∨
    r.l = 2*r.z ∧ 0 < r.z ∧ ∃ k : ℂ, k ≠ 0 ∧ q = C k * r.repeated := by
  by_cases hq : ∀ a, q.eval a ≠ 0
  · exact Or.inl (constant_of_no_roots hq)
  push Not at hq
  obtain ⟨a,ha⟩ := hq
  obtain ⟨h₀,h₁,h₂⟩ := h.pole hn hc ha
  obtain ⟨hl,hz,he,hg⟩ := r.double_root h₀ h₁
  have hnz : (r.z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr (show IsRoot q a from ha)
  have hnu : ∀ x, u.eval x ≠ 0 := by
    intro x hx
    have heq : q.eval x = 0 := by rw [hu, eval_mul, hx, mul_zero]
    obtain ⟨hy,hy',_⟩ := h.pole hn hc heq
    obtain ⟨_,_,hex,_⟩ := r.double_root hy hy'
    have hx' : x = a := by
      apply mul_left_cancel₀ hnz
      linear_combination hex - he
    subst x
    apply hg
    apply h₂
    simp [hu, derivative_mul, hx]
  obtain ⟨k,hk,huk⟩ := constant_of_no_roots hnu
  refine Or.inr ⟨hl,hz,k/(r.z:ℂ),div_ne_zero hk hnz,?_⟩
  rw [hu, r.repeated_eq he, ← mul_assoc, ← map_mul, div_mul_cancel₀ k hnz, huk, mul_comm]

end RingData

end TruthMines.Results.RingSpinMoments
