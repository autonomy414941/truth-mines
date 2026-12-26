module

public import TruthMines.Results.BlackwellShannon.Polygon

/-!
# A uniform one-use guarantee after fixing the left message

The left input d can be arbitrary. The right rule uses just the
fraction y of right messages that are active within a local history
class. The same choice works for either d.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Asymmetric

open Finset Filter Real
open scoped Classical

abbrev Fraction := Set.Icc (0 : ℝ) 1

def alpha (e : Bool) : ℝ := if e then 805/1000 else 782/1000

def base : ℝ := 29/50

theorem base_pos : 0 < base := by norm_num [base]

def Valid (b : Bool → ℝ) : Prop := (∀ d, 0 ≤ b d) ∧ (b false)^3 + (b true)^3 ≤ 1

theorem alpha_valid : Valid alpha := by
  constructor
  · intro d
    cases d <;> norm_num [alpha]
  · norm_num [alpha]

def factor (b : Bool → ℝ) (d e : Bool) := if d then b e else (1 : ℝ)

theorem factor_nonneg {b : Bool → ℝ} (hb : Valid b) (d e : Bool) : 0 ≤ factor b d e := by
  unfold factor
  split
  · exact hb.1 e
  · exact zero_le_one

def prob (y : Fraction) (e : Bool) := if e then y.val else 1-y.val

theorem prob_nonneg (y : Fraction) (e : Bool) : 0 ≤ prob y e := by
  cases e
  · exact sub_nonneg.mpr y.property.2
  · exact y.property.1

def score (b : Bool → ℝ) (d e : Bool) := (factor alpha d e)^2 * factor b e d

theorem score_nonneg {b : Bool → ℝ} (h : Valid b) (d e : Bool) : 0 ≤ score b d e :=
  mul_nonneg (sq_nonneg _) (factor_nonneg h e d)

structure Rule where
  beta : Fraction → Bool → ℝ
  valid : ∀ y, Valid (beta y)
  bound : ∀ y d, base ≤ ∑ e : Bool, power (prob y e) * score (beta y) d e

private theorem normalize {u v r : ℝ} (h : Cone u v r) :
    ∃ b, Valid b ∧ r * b false = u ∧ r * b true = v := by
  obtain ⟨hu,hv,hr,he⟩ := h
  rcases hr.eq_or_lt with hz | hp
  · subst r
    have hu' : u ≤ 0 := le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) le_rfl
      (by linarith [pow_nonneg hv 3])
    have hv' : v ≤ 0 := le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) le_rfl
      (by linarith [pow_nonneg hu 3])
    exact ⟨alpha,alpha_valid,by rw [zero_mul,hu.antisymm hu'],by rw [zero_mul,hv.antisymm hv']⟩
  refine ⟨fun d ↦ if d then v/r else u/r,⟨?_,?_⟩,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne'⟩
  · intro d
    cases d
    · exact div_nonneg hu hr
    · exact div_nonneg hv hr
  · simp only [Bool.false_eq_true,ite_false,ite_true,div_pow,← add_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa using he)

private theorem choose_beta (y : Fraction) :
    ∃ b, Valid b ∧ ∀ d, base ≤ ∑ e : Bool, power (prob y e) * score b d e := by
  obtain ⟨u,v,h,h₀,h₁⟩ := Vertex.sound Vertex.verified y.property.1 y.property.2
  obtain ⟨b,hb,hu,hv⟩ := normalize h
  refine ⟨b,hb,?_⟩
  rw [← hu] at h₀
  rw [← hv] at h₁
  intro d
  cases d <;> norm_num [Fintype.sum_bool,base,prob,score,factor,alpha] <;> linarith

theorem rule_exists : Nonempty Rule := by
  choose b h₁ h₂ using choose_beta
  exact ⟨⟨b,h₁,h₂⟩⟩


end TruthMines.BMC.Asymmetric
