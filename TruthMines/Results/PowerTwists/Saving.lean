module

public import TruthMines.Results.PowerTwists.Budget
public import TruthMines.Results.RationalTwists.LogHeight

/-!
# Distributing the cost of the common twist

Choose a fixed arity k. For each of k points the cover height
then pays for the individual support, one k-th of the twist,
and any prescribed additive constant outside a bounded set.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

open TruthMines.Core.NumberTheory

variable {F : ℤ[X]} (f : Pullback F) {m : ℕ}

theorem saving (hm : 0 < m) (hF : F.Monic)
    (hg : F.natDegree + m + m.gcd F.natDegree < m*F.natDegree) :
    ∃ k : ℕ, 0 < k ∧ ∃ η : ℝ, 0 < η ∧ ∀ C : ℝ, ∃ L : ℝ,
      ∀ (d : ℕ) (p : Point), Free m d → represents F m d p → regular f p → L < ht p →
        ∃ a : ℕ, 0 < a ∧ Supports (raw f p) (d*a) ∧
          log (a:ℝ) + (log (d:ℝ)+C)/k < (1-η) * Arith.height (coverValue f p) := by
  let k := 4*m*(F.natDegree+m)
  let N := (f.P.natDegree:ℝ)
  let η := 1/(2*m*N)
  have hk : 0 < k := by unfold k; positivity
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 1 ≤ N := by unfold N; exact_mod_cast f.positive
  have hn' := zero_lt_one.trans_le hn
  have hη : 0 < η := by unfold η; positivity
  have hu : 0 ≤ (1-η)*m := by
    refine mul_nonneg (sub_nonneg.mpr ?_) (by positivity)
    rw [show η = _ from rfl,div_le_iff₀ (by positivity)]
    nlinarith [one_le_mul_of_one_le_of_one_le hm' hn]
  have hi : (1-η)*m*N = m*N-1/2 := by unfold η; field_simp
  have hj : (m:ℝ)/k*(F.natDegree+m:ℝ) = 1/4 := by
    unfold k
    push_cast
    field_simp
  obtain ⟨A,hA⟩ := log_lower f
  obtain ⟨B,E,hB⟩ := budget f hm hF hg
  refine ⟨k,hk,η,hη,?_⟩
  intro C
  refine ⟨exp (4*(B + (m:ℝ)/k*(E+C) + (1-η)*m*A)),?_⟩
  intro d p hd hp hr hl
  obtain ⟨a,ha,hs,h₁,h₂⟩ := hB d p hd hp hr
  refine ⟨a,ha,hs,?_⟩
  have h₃ := mul_le_mul_of_nonneg_left (hA p hr) hu
  change _ * (N * _) ≤ _ at h₃
  rw [← mul_assoc,hi] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (m:ℝ)/k by positivity)
  rw [mul_add,← mul_assoc _ (_ + _),hj] at h₄
  have h₅ := log_lt_log (exp_pos _) hl
  rw [log_exp] at h₅
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) m)
  rw [mul_add,show (m:ℝ)*((log d+C)/k) = m/(k:ℝ)*(log d+C) by ring]
  unfold N at *
  linarith only [h₁,h₃,h₄,h₅]

end PowerTwists
