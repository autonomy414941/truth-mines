module

public import TruthMines.Results.SquarefulTriples.MassLimit
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Recovering the conic constant by counting unrestricted slopes

The degree two parametrization accounts for the exponent two in
the series. The two signs of a slope pair and the four sign choices
on the conic give the factor eight.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

def term (m d : ℕ) : ℝ := if d.Coprime m then 1 / (d : ℝ)^2 else 0

def series (m : ℕ) := ∑' d, term m d

lemma term_nonneg (m d : ℕ) : 0 ≤ term m d := by
  unfold term
  split <;> positivity

lemma term_summable (m : ℕ) : Summable (term m) := by
  apply Summable.of_nonneg_of_le (term_nonneg m) _
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  intro d
  unfold term
  split
  · exact le_rfl
  · positivity

namespace Form.Slope

variable {f : Form} (h : f.Coprime) {X : ℝ}

def portion (f : Form) (X : ℝ) (d : ℕ) :=
  2 * f.signedMass (X/d) * term (2*f.weight) d

lemma portion_eq (f : Form) (X : ℝ) {d : ℕ} (hd : 0 < d) :
    portion f X d = (if d.Coprime (2*f.weight)
      then (2 : ℝ) * #(f.points (X/d)) else 0) / X^2 := by
  unfold portion term signedMass
  split
  · rw [div_pow]
    have hn : (d : ℝ) ≠ 0 := by positivity
    by_cases hz : X = 0
    · simp [hz]
    field_simp
  · simp

lemma mass_tsum (hX : 0 ≤ X) :
    ((all h X).ncard : ℝ) / X^2 = ∑' d, portion f X d := by
  rw [tsum_eq_sum (s := Icc 1 ⌊X⌋₊) ?_,(all_count h hX).2,Nat.cast_sum,Finset.sum_div]
  · apply sum_congr rfl
    intro d hd
    rw [portion_eq f _ (mem_Icc.mp hd).1]
    simp
  · intro d hd
    by_cases hz : d = 0
    · simp [hz,portion,term]
    have hp : (0 : ℝ) < d := by positivity
    have hl : X/d < 1 := by
      rw [div_lt_iff₀ hp,one_mul]
      exact lt_of_not_ge (fun hu => hd (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz,Nat.le_floor hu⟩))
    have he : f.points (X/d) = ∅ := eq_empty_of_forall_notMem fun _ ht =>
      hl.not_ge (one_of_point (by positivity) ht)
    simp [portion,signedMass,he]

lemma portion_limit (hf : f.Reduced) (d : ℕ) :
    Tendsto (fun n : ℕ => portion f n d) atTop
      (𝓝 (8*f.coefficient * term (2*f.weight) d)) := by
  by_cases hd : d = 0
  · simp [hd,portion,term]
  have ht := (mass_limit hf).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (show 0 < (d : ℝ) by positivity))
  rw [show 8*f.coefficient = 2*(4*f.coefficient) by ring]
  exact (ht.const_mul _).mul_const _

theorem limit (hf : f.Reduced) :
    Tendsto (fun n : ℕ => ((all h n).ncard : ℝ) / (n : ℝ)^2) atTop
      (𝓝 (8*f.coefficient * series (2*f.weight))) := by
  obtain ⟨K,hK,hb⟩ := mass_bound hf
  simp_rw [fun n : ℕ => mass_tsum h (Nat.cast_nonneg (α := ℝ) n)]
  rw [series,← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence
    ((term_summable (2*f.weight)).mul_left (2*K)) (portion_limit hf) ?_
  filter_upwards with n
  intro d
  have ht := term_nonneg (2*f.weight) d
  have hp : 0 ≤ f.signedMass ((n : ℝ)/d) := by unfold signedMass; positivity
  rw [Real.norm_eq_abs,portion,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb _ (by positivity)) (by norm_num)) ht

end Form.Slope
end SquarefulTriples
