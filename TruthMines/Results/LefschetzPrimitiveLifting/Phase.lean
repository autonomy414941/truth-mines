module

public import TruthMines.Results.LefschetzPrimitiveLifting.Poincare

/-!
# Recovering the grading sign from the Poincaré structure

The two weights i and -i have complementary cohomological degrees.
The product of their signs is cohomological parity times the middle
Hodge sign, also for odd cohomological degrees.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module

/-- The sign ++-- in consecutive cohomological degrees. -/
def phase (n : ℕ) (i : ℤ) : ℤ := if ((n : ℤ) + i) % 4 < 2 then 1 else -1

theorem phase_raise (n : ℕ) (i : ℤ) : phase n (i+2) = -phase n i := by
  unfold phase
  split_ifs <;> omega

theorem phase_pair (n : ℕ) (i : ℤ) :
    phase n i * phase n (-i) = (-1 : ℤ)^n * parity n i := by
  unfold phase parity
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow]
    rw [Nat.even_iff] at he
    split_ifs <;> omega
  · rw [ho.neg_one_pow]
    rw [Nat.odd_iff] at ho
    split_ifs <;> omega

variable {K U : Type*} [Field K] [CharZero K] [AddCommGroup U] [Module K U]
  {h e ε x y s : End K U} {D : End K (End K U)} {n : ℕ}
  {I : Finset ℤ} {p : ℤ → End K U}

omit [CharZero K] in
theorem by_weights (hs : ∑ i ∈ I, p i = 1)
    (hp : ∀ i ∈ I, x * p i = y * p i) : x = y := by
  calc
    _ = x * (∑ i ∈ I, p i) := by rw [hs, mul_one]
    _ = y * (∑ i ∈ I, p i) := by rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl hp]
    _ = y := by rw [hs, mul_one]

theorem act_on_weight (f c : ℤ → ℤ)
    (hs : ∑ i ∈ I, p i = 1) (hp : ∀ i ∈ I, p i * h = (f i : K) • p i)
    {j : ℤ} (hx : h*x = (j : K) • x) :
    (∑ i ∈ I, c (f i) • p i) * x = c j • x := by
  calc
    _ = c j • ((∑ i ∈ I, p i)*x) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_mul_assoc]
      by_cases hij : f i = j
      · rw [hij]
      have hz : ((f i : K) - (j : K)) • (p i * x) = 0 := by
        rw [sub_smul, ← smul_mul_assoc, ← hp i hi, mul_assoc, hx, mul_smul_comm, sub_self]
      rw [(smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne hij)),
        smul_zero, smul_zero]
    _ = _ := by rw [hs, one_mul]

variable [Module ℚ U] [IsScalarTower ℚ K U] {R : Subalgebra ℚ (End K U)}

namespace Correspondences

variable (hr : Correspondences n R h e ε D)
include hr

theorem parity_action {i : ℤ} (hx : h*x = (i : K) • x) : ε*x = parity n i • x := by
  apply LinearMap.ext
  intro v
  exact hr.degree i _ (LinearMap.congr_fun hx v)

theorem parity_mem : ε ∈ R := by
  obtain ⟨I, p, hs, hp⟩ := hr.grading
  rw [← mul_one ε, ← hs, Finset.mul_sum]
  refine R.sum_mem fun i hi => ?_
  rw [hr.parity_action (hp i hi).2.1]
  exact R.zsmul_mem (hp i hi).1 _

theorem parity_sq : ε*ε = 1 := by
  obtain ⟨I, p, hs, hp⟩ := hr.grading
  apply by_weights hs
  intro i hi
  rw [mul_assoc, hr.parity_action (hp i hi).2.1, mul_smul_comm, hr.parity_action (hp i hi).2.1,
    smul_smul, show parity n i * parity n i = 1 by unfold parity; split <;> decide,
    one_smul, one_mul]

theorem dual_phase (hs : ∑ i ∈ I, p i = 1)
    (hp : ∀ i ∈ I, h * p i = (i : K) • p i)
    {j : ℤ} (hx : h*x = (j : K) • x) :
    D (∑ i ∈ I, phase n i • p i) * x = phase n (-j) • x := by
  have hu : ∑ i ∈ I, D (p i) = 1 := by rw [← map_sum, hs, hr.unit]
  have hd (i : ℤ) (hi : i ∈ I) : D (p i) * h = ((-i : ℤ) : K) • D (p i) := by
    have h0 := congrArg D (hp i hi)
    rw [hr.anti, hr.weight, mul_neg, map_smul, neg_eq_iff_eq_neg] at h0
    rw [Int.cast_neg, neg_smul, h0]
  simp only [map_sum, map_zsmul]
  simpa only [neg_neg] using act_on_weight (p := fun i => D (p i)) (fun i => -i)
    (fun i => phase n (-i)) hu hd hx

theorem phase_operator (he : h*e - e*h = (2 : K) • e) :
    ∃ s ∈ R, s*s = 1 ∧ s*h = h*s ∧ s*e = -(e*s) ∧ D s*s = ((-1 : K)^n) • ε := by
  obtain ⟨I, p, hs, hp⟩ := hr.grading
  let s := ∑ i ∈ I, phase n i • p i
  have hu {j : ℤ} {a : End K U} (ha : h*a = (j : K) • a) : s*a = phase n j • a :=
    act_on_weight id (phase n) hs (fun i hi => (hp i hi).2.2) ha
  have hmem : s ∈ R := R.sum_mem fun i hi => R.zsmul_mem (hp i hi).1 _
  refine ⟨s, hmem, by_weights hs ?_, by_weights hs ?_, by_weights hs ?_, by_weights hs ?_⟩
  · intro i hi
    rw [mul_assoc, hu (hp i hi).2.1, mul_smul_comm, hu (hp i hi).2.1,
      smul_smul, show phase n i * phase n i = 1 by unfold phase; split <;> decide,
      one_smul, one_mul]
  · intro i hi
    rw [mul_assoc, mul_assoc, (hp i hi).2.1, hu (hp i hi).2.1, mul_smul_comm,
      hu (hp i hi).2.1, mul_smul_comm, (hp i hi).2.1, smul_comm]
  · intro i hi
    have he' : h*(e*p i) = ((i+2 : ℤ) : K) • (e*p i) := by
      rw [← mul_assoc, sub_eq_iff_eq_add.mp he, add_mul, mul_assoc, (hp i hi).2.1,
        mul_smul_comm, smul_mul_assoc, Int.cast_add, Int.cast_ofNat, add_smul, add_comm]
    rw [neg_mul, mul_assoc, mul_assoc, hu he', phase_raise, neg_smul, hu (hp i hi).2.1,
      mul_smul_comm]
  · intro i hi
    rw [mul_assoc, hu (hp i hi).2.1, mul_smul_comm,
      hr.dual_phase hs (fun j hj => (hp j hj).2.1) (hp i hi).2.1,
      smul_smul, phase_pair, mul_smul, smul_mul_assoc, hr.parity_action (hp i hi).2.1,
      ← Int.cast_smul_eq_zsmul K ((-1 : ℤ)^n), Int.cast_pow, Int.cast_neg, Int.cast_one]

end Correspondences
end
end TruthMines.Results.LefschetzPrimitiveLifting
