module

public import TruthMines.Results.SquarefulTriples.Coefficient

/-!
# A uniform asymptotic for every squarefree-part label

Only polynomial dependence on the product of the three coefficients is
needed. The crude power 14 keeps the period count elementary.
-/

open Finset Real

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form} (s : Seed f)

lemma Seed.denominator_bound : s.bound ≤ 1024 * f.weight^4 := by
  have ha := Nat.le_of_dvd f.weight_pos f.weight_dvd.1
  have hb := Nat.le_of_dvd f.weight_pos f.weight_dvd.2.1
  have hz : s.p.z.toNat ≤ 8*f.weight := by have := s.small; omega
  calc
    _ ≤ 2*f.weight * (8*f.weight)^3 := by unfold bound; gcongr
    _ = _ := by ring

lemma Seed.period_bound : s.period ≤ 1024 * f.weight^5 := by
  rw [period,pow_succ f.weight 4,← mul_assoc]
  exact Nat.mul_le_mul_right _ s.denominator_bound

def cost : ℝ := 2*1024^3 * sieveCost + 6

lemma cost_pos : 0 < cost := by
  have := sieveCost_nonneg
  unfold cost
  positivity

lemma Seed.cost_bound {X : ℝ} (hX : 1 ≤ X) :
    2*(s.period : ℝ)^2 * (sieveCost * s.bound * X^(3/2 : ℝ)) + 6 ≤
      cost * (f.weight : ℝ)^14 * X^(3/2 : ℝ) := by
  have h₁ : (s.bound : ℝ) ≤ 1024 * (f.weight : ℝ)^4 := by exact_mod_cast s.denominator_bound
  have h₂ : (s.period : ℝ) ≤ 1024 * (f.weight : ℝ)^5 := by exact_mod_cast s.period_bound
  have h₃ : (1 : ℝ) ≤ f.weight := by exact_mod_cast f.weight_pos
  have h₄ : 1 ≤ X ^ (3/2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have hc := sieveCost_nonneg
  calc
    _ ≤ 2*(1024*(f.weight : ℝ)^5)^2 * (sieveCost * (1024*(f.weight : ℝ)^4) * X^(3/2 : ℝ)) +
        6*(f.weight : ℝ)^14 * X^(3/2 : ℝ) := by
      apply add_le_add
      · gcongr
      · exact le_trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h₃))
          (le_mul_of_one_le_right (by positivity) h₄)
    _ = _ := by unfold cost; ring

theorem uniform (f : Form) {X : ℝ} (hX : 1 ≤ X) :
    |(#(f.fiber (X^4)) : ℝ) - f.coefficient * X^2| ≤
      cost * (f.weight : ℝ)^14 * X^(3/2 : ℝ) := by
  classical
  have hpos := zero_lt_one.trans_le hX
  rw [coefficient]
  split
  next h =>
    let s := Classical.choice h.2
    have hl := (Nat.cast_le (α := ℝ)).mpr (f.four_le X)
    have hu := (Nat.cast_le (α := ℝ)).mpr (le_four h.1 X)
    push_cast at hl hu
    obtain ⟨h₁,h₂⟩ := abs_le.mp (s.signed_error hpos)
    have hb := s.cost_bound hX
    have hc := cost_pos
    have hn : 0 ≤ cost * (f.weight : ℝ)^14 * X^(3/2 : ℝ) := by positivity
    change |(#(f.fiber (X^4)) : ℝ) - s.leading / 4 * X^2| ≤ _
    rw [abs_le]
    constructor <;> linarith
  next h =>
    rw [no_seed_empty h,card_empty,Nat.cast_zero,zero_mul,sub_zero,abs_zero]
    have := cost_pos
    positivity

end SquarefulTriples.Form
