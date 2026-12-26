module

public import TruthMines.Results.PrimeRank.Counts

/-! If -1 is nonsquare, Gaussian pairs form a field. -/

@[expose] public section

namespace TruthMines.Results.PrimeRank
open Finset SharpBias
open scoped Classical
noncomputable section

variable {F : Type} [Field F]

def norm (a : G F) := a.1^2 + a.2^2

private theorem anisotropic (h : ¬ IsSquare (-1 : F)) (a : G F) :
    norm a = 0 ↔ a = 0 := by
  obtain ⟨x,y⟩ := a
  change x^2 + y^2 = 0 ↔ (x,y) = (0,0)
  by_cases hy : y = 0
  · simp [hy]
  refine iff_of_false (fun he => h ⟨x/y,?_⟩) (by simp [hy])
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hy)]
  linear_combination -he

theorem inert_mul (h : ¬ IsSquare (-1 : F)) (a b : G F) :
    mul a b = 0 ↔ a = 0 ∨ b = 0 := by
  have he : norm (mul a b) = norm a * norm b := by simp [norm,mul]; ring
  rw [← anisotropic h,he,mul_eq_zero,anisotropic h,anisotropic h]

private theorem inert_criterion (h : ¬ IsSquare (-1 : F)) (a b c d : G F) :
    ZeroPair a b c d ↔ (a = 0 ∧ (b = 0 ∨ c = 0)) ∨ (c = 0 ∧ d = 0) := by
  have he : bar c = 0 ↔ c = 0 := by simp [bar,Prod.ext_iff]
  have hl (z : G F) : mul 0 z = 0 := (inert_mul h _ _).mpr (Or.inl rfl)
  have hr (z : G F) : mul z 0 = 0 := (inert_mul h _ _).mpr (Or.inr rfl)
  by_cases ha : a = 0
  · rw [ZeroPair,ha,hl,hl,zero_add,inert_mul h]
    tauto
  by_cases hc : c = 0
  · simp [ZeroPair,hc,hr,inert_mul h,ha,bar]
  · simp [ZeroPair,inert_mul h,he,ha,hc]

variable [Fintype F]

theorem inert_count (h : ¬ IsSquare (-1 : F)) :
    (zeroCount (tensor F) : ℝ) = 3*(Fintype.card F : ℝ)^4 - 2*(Fintype.card F : ℝ)^2 := by
  let Q : ℝ := Fintype.card (G F)
  rw [count (Equiv.refl _)]
  simp only [Equiv.refl_apply,inert_criterion h]
  refine (one_rest _ (Q^2+(Q-1)*Q) Q ?_ ?_).trans ?_
  · apply one_rest _ (Q^2) Q
    · simp [Q,sq,G]
    · intro b hb
      have hh (c d : G F) : (True ∧ (b = 0 ∨ c = 0)) ∨ (c = 0 ∧ d = 0) ↔
          c = 0 := by tauto
      simp only [hh,sum_const,card_univ,nsmul_eq_mul,← mul_sum,single,mul_one]
      rfl
  · intro a ha
    simp only [ha,false_and,false_or,ind_and,single,← mul_sum,mul_one,sum_const,
      card_univ,nsmul_eq_mul]
    simp [Q]
  · simp only [Q,G,Fintype.card_prod,Nat.cast_mul]
    ring

end
end TruthMines.Results.PrimeRank
