import TruthMines.IntegralTwists.MainTerm
import TruthMines.IntegralTwists.Balance

/-!
# Power saving for distinct twists

The finite-cover upper bound only needs the actual tail on finite sets.
The lower bound discards that tail and subtracts the collision estimate.
-/


open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists


variable {F : ℤ[X]} {k : ℕ}

theorem distinct_estimate (hF : Simple F) (hn : 2 ≤ F.natDegree) (hk : 2 ≤ k)
    (hg : exponent F k < (k : ℝ)-1) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      let X := T^(balance k (exponent F k))
      |(#(tags F k (X^F.natDegree)) : ℝ) - coefficient F k * X| ≤
        C * T^(cost (exponent F k)+ε) := by
  have hn' : 0 < F.natDegree := by omega
  have hk' : 0 < k := by omega
  obtain ⟨δ,hd,hu,hv,hh⟩ := balance_errors (by exact_mod_cast hk : (2:ℝ) ≤ k)
    (exponent_pos hn' hk') hg he
  obtain ⟨A,hA,h₁⟩ := truncated_error hF hn hk hd
  obtain ⟨B,hB,h₂⟩ := constant_error hF hn' hk hu (sub_lt_self _ hd)
  obtain ⟨C,hC,h₃⟩ := duplicates hF hn hk' hd
  obtain ⟨D,hD,h₄⟩ := large_factors hF hn hk hd hv
  refine ⟨2*A+B+C+D,by positivity,?_⟩
  intro T ht
  let X := T^(balance k (exponent F k))
  let E := T^(cost (exponent F k)+ε)
  have he' : 0 < E := by unfold E; positivity
  have hx : 1 ≤ X :=
    one_le_rpow ht (by linarith [balance_gt hg, cost_two (exponent F k)])
  obtain ⟨s,hs,hup⟩ := cover_by_total hn' k (zero_lt_one.trans_le hx).le
    (zero_lt_one.trans_le ht).le
  obtain ⟨ha,hb,hc,hd'⟩ := hh T ht
  have hi := (h₁ X T hx ht).trans (mul_le_mul_of_nonneg_left ha hA.le)
  have hj := h₂ X T hx ht
  rw [mul_assoc] at hj
  have hj' := hj.trans (mul_le_mul_of_nonneg_left hb hB.le)
  have hl := h₃ X T hx ht
  rw [mul_assoc] at hl
  have hl' := hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hC.le))
  have hm := h₄ X T hx ht s hs
  rw [mul_assoc] at hm
  have hm' := hup.trans (add_le_add le_rfl (hm.trans (mul_le_mul_of_nonneg_left hd' hD.le)))
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp hj'
  change |(#(tags F k (X^F.natDegree)) : ℝ) - coefficient F k * X| ≤ (2*A+B+C+D)*E
  exact abs_le.mpr ⟨by linarith only [hi₁,hj₂,hl',mul_pos hD he'],
    by linarith only [hi₂,hj₁,hm',mul_pos hC he']⟩

/-- Exponent before an arbitrarily small loss, measured in the twist bound D. -/
def rate (F : ℤ[X]) (k : ℕ) :=
  cost (exponent F k) / ((F.natDegree : ℝ) * balance k (exponent F k))

lemma rate_lt (hn : 0 < F.natDegree) (hg : exponent F k < (k : ℝ)-1) :
    rate F k < (F.natDegree : ℝ)⁻¹ := by
  have hb : 0 < balance k (exponent F k) :=
    lt_trans (by linarith [cost_two (exponent F k)]) (balance_gt hg)
  rw [rate,div_lt_iff₀ (by positivity),← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  exact balance_gt hg

/-- The factor for the signed twist count, including both rays and the parity of k. -/
def leading (F : ℤ[X]) (k : ℕ) := signs k * coefficient F k

theorem signed_estimate (hF : Simple F) (hn : 2 ≤ F.natDegree) (hk : 2 ≤ k)
    (hg : exponent F k < (k : ℝ)-1) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D →
      |(#(twists F k D) : ℝ) - leading F k * D^((F.natDegree : ℝ)⁻¹)| ≤
        C * D^(rate F k + ε) := by
  let n : ℝ := F.natDegree
  let b := balance k (exponent F k)
  have hn' : 0 < F.natDegree := by omega
  have hn₀ : 0 < n := by unfold n; positivity
  have hb : 0 < b := lt_trans (by linarith [cost_two (exponent F k)]) (balance_gt hg)
  obtain ⟨C,hC,h⟩ := distinct_estimate hF hn hk hg (mul_pos (mul_pos hn₀ hb) he)
  have hs := signs_pos k
  refine ⟨signs k*C,by positivity,?_⟩
  intro D hD
  have hd := zero_lt_one.trans_le hD
  let X := D^(n⁻¹)
  have hx : 1 ≤ X := one_le_rpow hD (by positivity)
  have heq : X^F.natDegree = D := rpow_inv_natCast_pow hd.le hn'.ne'
  let T := X^(b⁻¹)
  have ht : 1 ≤ T := one_le_rpow hx (by positivity)
  have het : T^b = X := by
    unfold T
    rw [← rpow_mul (by positivity : 0 ≤ X),inv_mul_cancel₀ hb.ne',rpow_one]
  have hw : T^(cost (exponent F k)+n*b*ε) = D^(rate F k+ε) := by
    unfold T X
    rw [← rpow_mul (by positivity : 0 ≤ D^(n⁻¹)),← rpow_mul hd.le]
    congr 1
    change _ = cost (exponent F k) / (n*b) + ε
    field_simp
  have hi := h T ht
  dsimp only at hi
  change |(#(tags F k ((T^b)^F.natDegree)) : ℝ) - coefficient F k * T^b| ≤
      C * T^(cost (exponent F k)+n*b*ε) at hi
  rw [het,heq,hw] at hi
  rw [count_signs,leading,mul_assoc,mul_assoc,← mul_sub,abs_mul,abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left hi hs.le

end IntegralTwists
