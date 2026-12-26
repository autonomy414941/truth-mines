module

public import TruthMines.Results.BetaExpansions.Greedy

/-!
# An integrality obstruction to periodicity

For a nonzero starting value whose reciprocal is an algebraic integer,
divide each state by the initial state. The resulting orbit consists of
values at β of monic polynomials of strictly increasing degrees with
algebraic integer coefficients. A return forces β to be integral.
-/

public section
noncomputable section

namespace TruthMines.BetaExpansions

open Polynomial

variable {β x : ℝ}

private theorem step (β x : ℝ) (i : ℕ) :
    state β x (i+1) = β * state β x i - greedy β x i := rfl

/-- Along any common prefix the difference of the two states is
multiplied by the corresponding power of the base. -/
theorem state_difference {i j k : ℕ}
    (h : ∀ l < k, greedy β x (i+l) = greedy β x (j+l)) :
    state β x (i+k) - state β x (j+k) = β^k * (state β x i - state β x j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc j k, step, step, h k (by omega),
      sub_sub_sub_cancel_right, ← mul_sub, ih (fun l hl => h l (by omega)), pow_succ']
    ring

private theorem return_of_periodic (hβ : 1 < β) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hp : HasPeriodicTail (greedy β x)) :
    ∃ i j, i < j ∧ state β x i = state β x j := by
  obtain ⟨i,p,hp,h⟩ := hp
  have he (k : ℕ) :
      state β x (i+p+k) - state β x (i+k) = β^k * (state β x (i+p) - state β x i) := by
    apply state_difference
    intro l _
    rw [show i+p+l = i+(l+p) by omega]
    exact h l
  refine ⟨i,i+p,by omega,?_⟩
  by_contra hn
  have hd := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / |state β x (i+p) - state β x i|) hβ
  have ht := (div_lt_iff₀ hd).mp hk
  apply ht.not_ge
  rw [← abs_of_pos (pow_pos (zero_lt_one.trans hβ) k), ← abs_mul, ← he]
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (state_mem β hx _).1).trans (state_mem β hx _).2,
     (sub_le_self _ (state_mem β hx _).1).trans (state_mem β hx _).2⟩

private theorem state_polynomial (β : ℝ) (hx : x ≠ 0) (hi : IsIntegral ℤ x⁻¹) (i : ℕ) :
    ∃ P : (integralClosure ℤ ℝ)[X], P.Monic ∧ P.natDegree = i ∧
      aeval β P = x⁻¹ * state β x i := by
  induction i with
  | zero => exact ⟨1,monic_one,natDegree_one,by rw [map_one,state, inv_mul_cancel₀ hx]⟩
  | succ i ih =>
    obtain ⟨P,hP,hdeg,he⟩ := ih
    let a : integralClosure ℤ ℝ := ⟨x⁻¹,hi⟩
    let b := a * (greedy β x i : integralClosure ℤ ℝ)
    have hdeg' : (P * X).natDegree = i+1 := by rw [hP.natDegree_mul monic_X,hdeg,natDegree_X]
    have hlt : (C b).natDegree < (P * X).natDegree := by rw [natDegree_C,hdeg']; omega
    refine ⟨P * X - C b, (hP.mul monic_X).sub_of_left (degree_lt_degree hlt),
      (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hdeg', ?_⟩
    rw [map_sub,map_mul,aeval_X,aeval_C,he,step]
    unfold b
    rw [map_mul,map_intCast,show algebraMap (integralClosure ℤ ℝ) ℝ a = x⁻¹ from rfl]
    ring

/-- In particular, if the greedy expansion of one is ultimately periodic,
the base is an algebraic integer. -/
theorem integral_of_periodic (hβ : 1 < β) (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (hi : IsIntegral ℤ x⁻¹) (hp : HasPeriodicTail (greedy β x)) : IsIntegral ℤ β := by
  obtain ⟨i,j,hij,he⟩ := return_of_periodic hβ ⟨hx.1.le,hx.2⟩ hp
  obtain ⟨P,_,hP,heP⟩ := state_polynomial β hx.1.ne' hi i
  obtain ⟨Q,hQ,hQ',heQ⟩ := state_polynomial β hx.1.ne' hi j
  apply isIntegral_trans (A := integralClosure ℤ ℝ)
  refine ⟨Q-P,hQ.sub_of_left (degree_lt_degree (by rw [hP,hQ']; exact hij)),?_⟩
  rw [← aeval_def,map_sub,heP,heQ,he,sub_self]

end TruthMines.BetaExpansions
