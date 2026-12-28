module

public import TruthMines.Results.IntegralTwists.Statement
public import TruthMines.Results.IntegralTwists.Dyadic

/-!
# Summing over the extraction factors

The sum of the ratios y^r/v^r costs T² for r < 1 and T^(1+r)
for r > 1, with a logarithmic loss at the transition.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

def small (T : ℝ) : Finset ℕ := Icc 1 ⌊T⌋₊

lemma mem_small {T : ℝ} (ht : 0 ≤ T) {y : ℕ} : y ∈ small T ↔ 0 < y ∧ (y : ℝ) ≤ T := by
  rw [small,mem_Icc,Nat.le_floor_iff ht]; rfl

lemma card_small {T : ℝ} (ht : 0 ≤ T) : (#(small T) : ℝ) ≤ T := by
  rw [small,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le ht

lemma cost_two (r : ℝ) : 2 ≤ cost r := by unfold cost; linarith [le_max_left (1:ℝ) r]

private lemma ratios {T r ε : ℝ} (ht : 1 ≤ T) (hr : 0 ≤ r) (he : 0 < ε) :
    ∑ y ∈ small T, ∑ v ∈ small T, (y : ℝ)^r / (v : ℝ)^r ≤
      series (1+ε) * T^(cost r + ε) := by
  have ht' := zero_lt_one.trans_le ht
  have hs : Summable (fun j : ℕ => (j : ℝ)^(-(1+ε))) := summable_nat_rpow.mpr (by linarith)
  have hc : 1 ≤ max 1 r := le_max_left ..
  have hd : r ≤ max 1 r := le_max_right ..
  have hu (y : ℕ) (hy : y ∈ small T) (v : ℕ) (hv : v ∈ small T) :
      (y : ℝ)^r / (v : ℝ)^r ≤ T^(max 1 r + ε) * (v : ℝ)^(-(1+ε)) := by
    obtain ⟨hv',hvt⟩ := (mem_small ht'.le).mp hv
    have hv₁ : 1 ≤ (v : ℝ) := by exact_mod_cast hv'
    have hvp : 0 < (v : ℝ) := by positivity
    have hy' := (mem_small ht'.le).mp hy
    rw [div_eq_mul_inv, ← rpow_neg hvp.le]
    have h₁ := rpow_le_rpow (by positivity) hy'.2 hr
    have h₂ : (v : ℝ)^(-r) ≤ T^(max 1 r+ε-r) * (v : ℝ)^(-(1+ε)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (rpow_le_rpow hvp.le hvt (by linarith : 0 ≤ max 1 r+ε-r)) (by positivity))
      rw [← rpow_add hvp]
      exact rpow_le_rpow_of_exponent_le hv₁ (by linarith)
    apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq
    rw [← mul_assoc,← rpow_add ht',show r+(max 1 r+ε-r) = max 1 r+ε by ring]
  apply (sum_le_sum (fun y hy => sum_le_sum (fun v hv => hu y hy v hv))).trans
  rw [sum_const,nsmul_eq_mul,← mul_sum,← mul_assoc]
  have h₁ := mul_le_mul_of_nonneg_right (card_small ht'.le)
    (show (0 : ℝ) ≤ T^(max 1 r + ε) by positivity)
  have h₂ := hs.sum_le_tsum (small T) (fun _ _ => by positivity)
  apply (mul_le_mul h₁ h₂ (sum_nonneg (fun _ _ => by positivity)) (by positivity)).trans_eq
  rw [mul_comm _ (∑' j : ℕ, (j : ℝ)^(-(1+ε))),
    show cost r + ε = 1 + (max 1 r + ε) by unfold cost; ring, rpow_add ht' 1, rpow_one]
  rfl

theorem pair_sum {F : ℤ[X]} {k : ℕ} (hF : Simple F) (hn : 2 ≤ F.natDegree) (hk : 0 < k)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X T : ℝ, 1 ≤ X → 1 ≤ T →
      ∀ S : ℕ → ℕ → Finset (ℤ × ℤ), (∀ y ∈ small T, ∀ v ∈ small T, ∀ i ∈ S y v,
        Collision F k y v (fun H => 1 ≤ H ∧ H ≤ X) i) →
      ∑ y ∈ small T, ∑ v ∈ small T, (#(S y v) : ℝ) ≤
        C * X^ε * T^(cost (exponent F k)+ε) := by
  obtain ⟨K,hK,h⟩ := pairs hF hn hk he
  have hp := series_pos (by linarith : 1 < 1+ε)
  refine ⟨2*K*series (1+ε),by positivity,?_⟩
  intro X T hX ht S hs
  have hy (y) (h : y ∈ small T) := ((mem_small (zero_lt_one.trans_le ht).le).mp h).1
  apply (sum_le_sum (fun y h₁ => sum_le_sum (fun v h₂ =>
    h y v (hy y h₁) (hy v h₂) X hX (S y v) (hs y h₁ v h₂)))).trans
  simp only [← mul_sum,distortion,sum_add_distrib]
  let r := exponent F k
  have hr := ratios ht (exponent_pos (by omega : 0 < F.natDegree) hk).le he
  have hr' : ∑ y ∈ small T, ∑ v ∈ small T, (v : ℝ)^r / (y : ℝ)^r ≤
      series (1+ε) * T^(cost r + ε) := by rw [sum_comm]; exact hr
  apply (mul_le_mul_of_nonneg_left (add_le_add hr hr') (by positivity : 0 ≤ K*X^ε)).trans_eq
  unfold r
  ring

end IntegralTwists
