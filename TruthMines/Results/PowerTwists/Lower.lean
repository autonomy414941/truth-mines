module

public import TruthMines.Results.PowerTwists.LowerScales
public import TruthMines.Results.PowerTwists.LowerCount

/-!
# A lower bound on a geometric progression of twist heights
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {F : ℤ[X]} {m : ℕ}

theorem lower (hm : 0 < m) (hr : 0 < F.natDegree) (hf : Simple F) (hF : F.Monic)
    (hg : F.natDegree + m + m.gcd F.natDegree < m*F.natDegree) :
    ∃ a b c M Z : ℝ, 0 < a ∧ 1 < b ∧ 0 < c ∧ 0 < M ∧ ∀ n : ℕ,
      c * (b^n)^exponent m F.natDegree * ((n:ℝ)+1)^logarithms m F.natDegree ≤
        #(labels F m (a * b^n)) * M + Z := by
  obtain ⟨A,M,Z,hA,hM,hu⟩ := lower_count hm hf hF hg
  obtain ⟨K,hK,c,hc,h⟩ := many_windows (Option (Fin m))
  obtain ⟨U,V,hV,hv⟩ := lower_scales (optimum hm hr)
  have hk : (1:ℝ) < K := by exact_mod_cast hK
  have hp := zero_lt_one.trans hk
  refine ⟨A * (K:ℝ)^U,(K:ℝ)^V,c,M,Z,by positivity,one_lt_pow₀ hk hV.ne',hc,hM,?_⟩
  intro n
  obtain ⟨S,hS,he⟩ := hv n
  have hb := hu K (U+V*n) hK S (fun t ht => (he t ht).2.1)
  rw [pow_add,pow_mul,← mul_assoc] at hb
  apply le_trans _ hb
  have hs : ((#S):ℝ) = ((n:ℝ)+1)^logarithms m F.natDegree := by
    rw [hS,logarithms,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw [← hs,mul_comm _ (#S:ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro t ht
  obtain ⟨ht',_,hle⟩ := he t ht
  apply le_trans _ (h _ (sides_pos hm ht'))
  rw [sum_sides,← pow_mul,← rpow_natCast_mul hp.le]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [← rpow_natCast _ (grade weight t),mul_comm]
  exact rpow_le_rpow_of_exponent_le hk.le hle

end PowerTwists
