module

public import TruthMines.Results.JacobianConsecutive.Value


/-!
# Differentiating dependence relations along a fiber
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G H J R T : LaurentPolyY K} {m n b g i j : ℕ} {a : ℕ → K} {c : K}

private theorem fiber_deriv (hd : P-C c ∣ G) :
    P-C c ∣ laurentBracket P G := by
  obtain ⟨U,rfl⟩ := hd
  rw [laurentBracket_mul_right,laurentBracket_sub_right,laurentBracket_C_right,
    laurentBracket_self,sub_zero,mul_zero,add_zero]
  exact dvd_mul_right _ _

private theorem times_power (P J : LaurentPolyY K) (k : ℕ) :
    laurentBracket P (J^k)*J = C (k:K)*J^k*laurentBracket P J := by
  cases k with
  | zero => simp [C_zero,laurentBracket_one_right]
  | succ k =>
    rw [laurentBracket_pow_right,Nat.add_sub_cancel,pow_succ]
    ring

private theorem fiber_step {k : ℕ}
    (h : P-C c ∣ val (n+1) a F*(laurentBracket P F)^k) :
    P-C c ∣ val n (grad a) F*(laurentBracket P F)^(k+2) := by
  let J := laurentBracket P F
  let G := val (n+1) a F
  have hx := dvd_sub (dvd_mul_of_dvd_left (fiber_deriv h) J)
    (dvd_mul_of_dvd_left h (C (k:K)*laurentBracket P J))
  have he : laurentBracket P (G*J^k)*J - G*J^k*(C (k:K)*laurentBracket P J) =
      val n (grad a) F*J^(k+2) := by
    rw [laurentBracket_mul_right,show laurentBracket P G = val n (grad a) F * J
      from val_deriv P F n a,pow_add]
    linear_combination G*times_power P J k
  exact he ▸ (show P-C c ∣ laurentBracket P (G*J^k)*J - G*J^k*(C (k:K)*laurentBracket P J) from hx)

private theorem constant_relation {k : ℕ} (h₀ : ∀ i, 0 < i → i ≤ n → a i=0)
    (ha : ∃ i ≤ n, a i ≠ 0) (hd : P-C c ∣ val n a F*J^k) :
    P-C c ∣ J^(k+2*n) := by
  obtain ⟨i,hi,hh⟩ := ha
  have ht : i=0 := Classical.byContradiction fun hn => hh (h₀ i (Nat.pos_of_ne_zero hn) hi)
  subst i
  have hv : val n a F = C (a 0) := by
    rw [val,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)),pow_zero,mul_one]
    intro j hj hn
    rw [h₀ j (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),C_zero,zero_mul]
  rw [hv] at hd
  have hx := dvd_mul_of_dvd_right hd (C ((a 0)⁻¹))
  rw [← mul_assoc,← C_mul,inv_mul_cancel₀ hh,C_one,one_mul] at hx
  rw [pow_add]
  exact dvd_mul_of_dvd_left hx _

/-- No irreducibility or smoothness of the fiber is needed. Each
derivative costs at most two powers of the bracket. -/
theorem fiber_power [CharZero K] {k : ℕ} (ha : ∃ i ≤ n, a i ≠ 0)
    (hd : P-C c ∣ val n a F*(laurentBracket P F)^k) :
    P-C c ∣ (laurentBracket P F)^(k+2*n) := by
  induction n generalizing a k with
  | zero => exact constant_relation (by intros;omega) ha hd
  | succ n ih =>
    by_cases h₀ : ∀ i, 0 < i → i ≤ n+1 → a i=0
    · exact constant_relation h₀ ha hd
    push Not at h₀
    obtain ⟨i,hi,hj,hn⟩ := h₀
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have he : grad a i ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero i) hn
    rw [show k+2*(n+1) = k+2+2*n by omega]
    exact ih ⟨i,by omega,he⟩ (fiber_step hd)

end
end TruthMines.JacobianConsecutive
