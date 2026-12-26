module

public import TruthMines.Results.TwistDisks.Solution
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The logarithmic scale from a simple-pole majorant

For the full-level application the extra coefficient inequality here
follows from the Rankin–Selberg simple pole, as explained in the paper.
This checks the change of scale and the uniformity on the whole disk.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks.Witness

open HybridDensity Finset
open scoped Classical

variable {F : Family 3} {B Q : ℝ}

def Majorant (F : Family 3) (B : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ X : ℕ,
    (∑ n ∈ Icc 1 X, ‖F.b n‖^2/(n:ℝ)^(1+u)) ≤ B/u

private theorem energy_bound (h : Majorant F B) (hL : 1 ≤ Real.log Q) (hQ : 2 ≤ Q) :
    inverseEnergy F Q ≤ (1 + Real.exp 1 * B) * Real.log Q := by
  have hl : 0 < Real.log Q := by linarith
  let u := 1 / Real.log Q
  have he := h u (by unfold u; positivity) (one_div_le_one_div_of_le zero_lt_one hL
    |>.trans (by norm_num)) ⌊Q⌋₊
  have he' : (∑ n ∈ Icc 1 ⌊Q⌋₊, ‖F.b n‖^2/(n:ℝ)) ≤ Real.exp 1 * (B/u) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    have hq := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le
      (by linarith : 0 ≤ Q))
    have hn₁ : (n:ℝ)^u ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hn',Real.exp_le_exp,show u = 1/Real.log Q from rfl,mul_one_div,div_le_iff₀ hl,one_mul]
      exact Real.log_le_log hn' hq
    rw [Real.rpow_add hn',Real.rpow_one]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hn₁ (by positivity))
    field_simp
  unfold inverseEnergy
  unfold u at he'
  rw [div_div_eq_mul_div,div_one] at he'
  linarith

theorem logarithmic_floor (hf : F.Admissible) (hp : ∃ A : ℝ, 1 ≤ A ∧ PrimeBound F A)
    (ha : ∀ x, x ∈ F.twists)
    (hs : ∀ x y : Twist, x.q = y.q → (x.χ.Even ↔ y.χ.Even) →
      F.conductor x = F.conductor y ∧ F.shift x = F.shift y)
    (hd : ShiftedDivisor F.a) (hr : RootCancellation F.root)
    (hB : 0 < B) (h : Majorant F B) :
    ∃ τ c η b₀ Q₀ : ℝ, 0 < τ ∧ 0 < c ∧ 0 < η ∧ 0 < b₀ ∧ 2 ≤ Q₀ ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ t : ℝ, |t| ≤ Q^τ →
        ∃ S : Finset Twist, η * Q^2 ≤ (S.card:ℝ) ∧
          ∀ x ∈ S, x ∈ F.twists ∧ (x.q:ℝ) ≤ Q ∧
            ∀ z : ℂ, ‖z - (1/2 + t * Complex.I)‖ ≤ c / Real.log Q →
              F.Λ x z ≠ 0 ∧ b₀ / Real.sqrt (Real.log Q) ≤ ‖F.L x z‖ := by
  obtain ⟨τ,c,η,b,Q₀,hτ,hc,hη,hb,hQ₀,H⟩ := manyClearDisks F hf hp ha hs hd hr
  refine ⟨τ,c,η,b/Real.sqrt (1+Real.exp 1*B),max Q₀ (Real.exp 1),
    hτ,hc,hη,by positivity,hQ₀.trans (le_max_left _ _),?_⟩
  intro Q hQ t ht
  obtain ⟨hQ',he⟩ := max_le_iff.mp hQ
  have hq := hQ₀.trans hQ'
  have hL : 1 ≤ Real.log Q := (Real.le_log_iff_exp_le (by linarith)).mpr he
  have hl : 0 < Real.log Q := by linarith
  obtain ⟨S,hS,hs⟩ := H Q hQ' t ht
  refine ⟨S,hS,fun x hx => ⟨(hs x hx).1,(hs x hx).2.1,fun z hz => ?_⟩⟩
  obtain ⟨h₁,h₂⟩ := (hs x hx).2.2 z hz
  refine ⟨h₁,?_⟩
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity),mul_assoc,
    mul_comm (Real.sqrt (Real.log Q))]
  have hu := Real.sqrt_le_sqrt (energy_bound h hL hq)
  rw [Real.sqrt_mul (by positivity)] at hu
  exact h₂.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))

end TruthMines.Results.TwistDisks.Witness
