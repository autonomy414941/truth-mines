module

public import TruthMines.Results.HybridDensity.Local

/-! # From shifted local energies to a uniform estimate in each logarithmic range -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open HybridDensity Finset

variable {d N : ℕ} {F : Family d} {A h R v : ℝ}

private theorem cost_sum (F : Family d) (hh : 0 < h) (r N : ℕ) :
    (∑ i ∈ primeBox N, cost F h r i) ≤ 2 * ∑ i ∈ primeBox N, weightedMass F h i := by
  classical
  let S := (primeBox N).filter fun i => r < i.2
  let shift := fun i : ℕ × ℕ => (i.1,i.2-r)
  have hs : S.image shift ⊆ primeBox N := by
    intro j hj
    obtain ⟨⟨p,k⟩,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hm,hr⟩ := mem_filter.mp hi
    obtain ⟨hp,_,hk⟩ := mem_primeBox.mp hm
    exact mem_primeBox.mpr ⟨hp,by change r < k at hr; omega,
      (Nat.pow_le_pow_right hp.pos (Nat.sub_le k r)).trans hk⟩
  have hinj : Set.InjOn shift ↑S := by
    rintro ⟨p,k⟩ hi ⟨q,l⟩ hj he
    have hr : r < k := (mem_filter.mp hi).2
    have hr' : r < l := (mem_filter.mp hj).2
    have he' : p = q ∧ k-r=l-r := by simpa [shift] using he
    exact Prod.ext he'.1 (show k = l by omega)
  simp only [cost, sum_add_distrib, two_mul]
  apply add_le_add le_rfl
  rw [← sum_filter]
  change (∑ i ∈ S, weightedMass F h (shift i)) ≤ _
  rw [← sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg hs fun ⟨p,k⟩ hi _ =>
    weightedMass_nonneg F hh (mem_primeBox.mp hi).1 k

private theorem primeBox_log (hN : Real.log N ≤ R) (i : ℕ × ℕ) (hi : i ∈ primeBox N) :
    i.1.Prime ∧ 1 ≤ i.2 ∧ Real.log ((i.1:ℝ)^i.2) ≤ R := by
  obtain ⟨hp,hk,hn⟩ := mem_primeBox.mp hi
  have h0 : 0 < (i.1:ℝ) := by exact_mod_cast hp.pos
  exact ⟨hp,hk,(Real.log_le_log (pow_pos h0 _) (by exact_mod_cast hn : (i.1:ℝ)^i.2 ≤ N)).trans hN⟩

def boxConstant (d : ℕ) (A : ℝ) : ℝ := d * ((3*d:ℝ)^2 * A) * (d * (2 * A))

theorem boxConstant_nonneg (d : ℕ) (hA : 0 ≤ A) : 0 ≤ boxConstant d A := by
  unfold boxConstant
  positivity

theorem box_energy (hf : F.Admissible) (hF : PrimeBound F A) (hA : 1 ≤ A)
    (hh : 0 < h) (hv : |v| ≤ h) (n : ℕ) (hR : 0 < R) (hn : h * R ≤ 2 ^ n)
    (hN : Real.log N ≤ R) :
    (∑ m ∈ Icc 1 N, localEnergy F h v m) ≤ Real.exp (boxConstant d A * (1 + 2 * n)) := by
  have ha : 0 ≤ A := by linarith
  have he := PrimeBound.dyadic hF ha hh n hR hn (primeBox N) (primeBox_log hN)
  refine (finite_euler (localEnergy_mult hf h v) (localEnergy_nonneg F hh v) N).trans
    (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ ∑ i ∈ primeBox N, (d * ((3*d : ℝ)^2 * A)) * ∑ r ∈ Ioc 0 d, cost F h r i := by
      refine sum_le_sum fun ⟨p,k⟩ hi => ?_
      obtain ⟨hp,hk,_⟩ := mem_primeBox.mp hi
      exact localEnergy_le hf hF hA hh hv hp hk
    _ = (d * ((3*d : ℝ)^2 * A)) * ∑ r ∈ Ioc 0 d, ∑ i ∈ primeBox N, cost F h r i := by
      rw [← mul_sum, sum_comm]
    _ ≤ (d * ((3*d : ℝ)^2 * A)) * ∑ _r ∈ Ioc 0 d, 2 * (A * (1 + 2 * n)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) (by positivity)
      exact (cost_sum F hh r N).trans (mul_le_mul_of_nonneg_left he (by norm_num))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
      unfold boxConstant
      ring

private theorem polynomial_majorant {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) :
    ∃ (D : ℝ) (m : ℕ), 1 ≤ D ∧ ∀ U : ℝ, 1 ≤ U →
      ∃ n : ℕ, B * U ≤ 2 ^ n ∧ Real.exp (C * (1 + 2 * n)) ≤ D * U ^ m := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < B := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (2*C/Real.log 2)
  let a := 3*C + (2*C/Real.log 2) * Real.log B
  have ha : 0 ≤ a := add_nonneg (by positivity)
    (mul_nonneg (by positivity) (Real.log_nonneg hB))
  refine ⟨Real.exp a, m, Real.one_le_exp_iff.mpr ha, fun U hU => ?_⟩
  have hu : 0 < U := by linarith
  have hbu : 1 ≤ B * U := one_le_mul_of_one_le_of_one_le hB hU
  let t := Real.log (B*U)/Real.log 2
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hbu) h2.le
  refine ⟨⌈t⌉₊, ?_, ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact (div_le_iff₀ h2).mp (Nat.le_ceil t)
  · rw [← Real.exp_log hu, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one ht).le hC
    have he := mul_le_mul_of_nonneg_right hm.le (Real.log_nonneg hU)
    calc
      C * (1 + 2 * (⌈t⌉₊ : ℝ)) ≤ C * (1 + 2 * (t + 1)) := by linarith
      _ = a + 2 * C / Real.log 2 * Real.log U := by
        unfold a t
        rw [Real.log_mul hb.ne' hu.ne']
        ring
      _ ≤ _ := add_le_add le_rfl he

theorem energy_polynomial (hf : F.Admissible) (hF : PrimeBound F A) (hA : 1 ≤ A)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ ∀ (U L h v : ℝ), 1 ≤ U → 0 < L →
      0 < h → |v| ≤ h → h * L ≤ U → ∀ (N : ℕ), Real.log N ≤ B * L →
      (∑ n ∈ Icc 1 N, localEnergy F h v n) ≤ C * U ^ m := by
  obtain ⟨D,m,hD,hd⟩ := polynomial_majorant hB (boxConstant_nonneg d (show 0 ≤ A by linarith))
  refine ⟨D,m,hD,fun U L h v hU hL hh hv he N hN => ?_⟩
  obtain ⟨n,hn,hb⟩ := hd U hU
  have h0 : 0 < B := by linarith
  have hr : h * (B * L) ≤ 2 ^ n := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left he h0.le).trans hn
  exact (box_energy hf hF hA hh hv n (mul_pos h0 hL) hr hN).trans hb

end TruthMines.Results.HybridDensity.LogFree
