module

public import TruthMines.ThreeAdic.Examples
public import TruthMines.ThreeAdic.Integers

/-!
# Strict separation of the three height infima at p = 3

Pottmeyer asks at the end of §1 of *Small totally p-adic algebraic
numbers* for which primes, if any, the three infima are strictly ordered.
The middle infimum is separated from both others for the prime 3.
-/

@[expose] public noncomputable section

namespace TruthMines.ThreeAdic

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Real

/-- All three sets exclude zero and roots of unity. -/
def heights (s : Set A) : Set ℝ :=
  height '' {x : A | x ∈ totallyPadic three ∧ Nontorsion x ∧ x ∈ s}

def numberInf : ℝ := sInf (heights Set.univ)

def integerInf : ℝ := sInf (heights {x | IsIntegral ℤ x})

def unitInf : ℝ := sInf (heights {x | IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹})

private lemma bounded (s : Set A) : BddBelow (heights s) := by
  refine ⟨0,?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact height_nonneg x

theorem separation_bounds :
    numberInf ≤ log 3 / 4 ∧ 401 * log 3 / 1600 ≤ integerInf ∧
    integerInf ≤ log 2 / 2 ∧ (5*log 3 - log 12)/8 ≤ unitInf := by
  obtain ⟨x,hx,hnt,hh⟩ := small_point
  obtain ⟨y,hy,hnt',hi,he⟩ := integer_example
  obtain ⟨z,hz,hnt'',hz',hz''⟩ := unit_example
  refine ⟨(csInf_le (bounded _) ⟨x,⟨hx,hnt,Set.mem_univ _⟩,rfl⟩).trans hh,
    le_csInf ⟨_,y,⟨hy,hnt',hi⟩,rfl⟩ ?_, csInf_le (bounded _) ⟨y,⟨hy,hnt',hi⟩,he⟩,
    le_csInf ⟨_,z,⟨hz,hnt'',hz',hz''⟩,rfl⟩ ?_⟩
  · rintro _ ⟨a,⟨hp,ha,ha'⟩,rfl⟩
    exact integral_lower hp ha' ha
  · rintro _ ⟨a,⟨hp,ha,ha',ha''⟩,rfl⟩
    exact unit_lower hp ha' ha'' ha

/-- The nonzero nontorsion height infima for all totally 3-adic numbers,
algebraic integers and algebraic units are pairwise distinct. -/
theorem totally_padic_separation : numberInf < integerInf ∧ integerInf < unitInf := by
  obtain ⟨ha,hb,hc,hd⟩ := separation_bounds
  refine ⟨ha.trans_lt (lt_of_lt_of_le ?_ hb),hc.trans_lt (lt_of_lt_of_le ?_ hd)⟩
  · linarith [log_pos (by norm_num : (1:ℝ) < 3)]
  · have h := log_lt_log (by norm_num : (0:ℝ) < 12*2^4)
      (by norm_num : (12:ℝ)*2^4 < 3^5)
    rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow] at h
    norm_num at h
    linarith

end TruthMines.ThreeAdic
