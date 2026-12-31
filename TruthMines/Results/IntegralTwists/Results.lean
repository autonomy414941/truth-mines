module

public import TruthMines.Results.IntegralTwists.Estimate

/-!
# Granville's conjecture on integral points on quadratic twists

For every separable integral polynomial F of degree n ≥ 3, the number
of signed squarefree d of absolute value at most D with a solution of
d y² = F(x) in integers, y ≠ 0, is

  leading(F,2) D^(1/n) + O_{F,ε}(D^(2/(3n-2)+ε)).

This proves Conjecture 1(i) of A. Granville, *Rational and integral
points on quadratic twists of a given hyperelliptic curve* (preprint
numbering). The general theorem covers the k-free analogue of §11.
There are no splitting or local-solubility assumptions.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes
open scoped Classical Topology

noncomputable section

namespace IntegralTwists


private lemma normalized {N : ℝ → ℝ} {a r c : ℝ} (hr : r < a)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D →
      |N D - c * D^a| ≤ C * D^(r+ε)) :
    Tendsto (fun D => N D / D^a) atTop (𝓝 c) := by
  let δ := (a-r)/2
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨C,_,hc⟩ := h δ hd
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_rpow_neg_atTop hd).const_mul C
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
  have hp := zero_lt_one.trans_le hD
  rw [Real.dist_eq,div_sub' (by positivity : D^a ≠ 0),mul_comm _ c,abs_div,
    abs_of_pos (by positivity : 0 < D^a),div_le_iff₀ (by positivity),mul_assoc,
    ← rpow_add hp,show -δ+a = r+δ by unfold δ; ring]
  exact hc D hD

/-- Power-free twists of arbitrary separable polynomials in the range
n(k-1) > k. The implicit constant in the error may depend on F, k and ε. -/
theorem power_twists {F : ℤ[X]} {k : ℕ} (hF : (F.map (algebraMap ℤ ℚ)).Separable)
    (hn : 2 ≤ F.natDegree) (hk : 2 ≤ k) (hg : k < F.natDegree * (k-1)) :
    0 < leading F k ∧ rate F k < (F.natDegree : ℝ)⁻¹ ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D →
      |(#(twists F k D) : ℝ) - leading F k * D^((F.natDegree : ℝ)⁻¹)| ≤
        C * D^(rate F k + ε)) ∧
    Tendsto (fun D : ℝ => (#(twists F k D) : ℝ) / D^((F.natDegree : ℝ)⁻¹))
      atTop (𝓝 (leading F k)) := by
  have hn' : 0 < F.natDegree := by omega
  have hv : exponent F k < (k : ℝ)-1 := by
    rw [exponent,div_lt_iff₀ (by positivity),mul_comm]
    have h : (k : ℝ) < ↑(F.natDegree * (k-1)) := by exact_mod_cast hg
    rwa [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one] at h
  have hh (ε : ℝ) (he : 0 < ε) := signed_estimate hF hn hk hv he
  exact ⟨mul_pos (signs_pos k) (coefficient_pos hF hn' hk hv),rate_lt hn' hv,hh,
    normalized (rate_lt hn' hv) hh⟩

/-- Granville's integral-point conjecture, with a power saving.
The twist parameter d is signed. Neither solution coordinate is bounded. -/
theorem quadratic_twists {F : ℤ[X]} (hF : (F.map (algebraMap ℤ ℚ)).Separable)
    (hn : 3 ≤ F.natDegree) :
    let N := fun D : ℝ => (#((Icc (-⌊D⌋) ⌊D⌋).filter (fun d : ℤ =>
      Squarefree d ∧ ∃ x y : ℤ, y ≠ 0 ∧ d*y^2 = F.eval x)) : ℝ)
    let n : ℝ := F.natDegree
    0 < leading F 2 ∧ 2/(3*n-2) < n⁻¹ ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D →
      |N D - leading F 2 * D^(n⁻¹)| ≤ C * D^(2/(3*n-2) + ε)) ∧
    Tendsto (fun D => N D / D^(n⁻¹)) atTop (𝓝 (leading F 2)) := by
  have hp : (3:ℝ) ≤ F.natDegree := by exact_mod_cast hn
  have he : exponent F 2 ≤ 1 := by
    rw [exponent,div_le_iff₀ (by linarith : 0 < (F.natDegree : ℝ))]
    norm_num
    linarith
  have hr : rate F 2 = 2/(3*(F.natDegree : ℝ)-2) := by
    rw [rate,balance,cost,max_eq_left he,exponent]
    norm_num
    congr 1
    have := show (F.natDegree : ℝ) ≠ 0 by linarith
    field_simp
  simpa only [hr,twists,box,free_two,Int.squarefree_natAbs] using
    power_twists (k := 2) hF (by omega) le_rfl (by simpa using (show 2 < F.natDegree from hn))

end IntegralTwists
