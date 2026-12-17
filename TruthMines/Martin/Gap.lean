module

public import TruthMines.Martin.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Uniform contraction of centered square sums on finite blocks -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin

variable {n : ℕ}


variable {Ω : Type} [Fintype Ω]

def normSq (v : Ω → ℝ) := ∑ x, v x ^ 2
theorem normSq_nn (v : Ω → ℝ) : 0 ≤ normSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _

def average (g : Step → Ω → Ω) (v : Ω → ℝ) (x : Ω) := (∑ i, v (g i x))/22

theorem step_card : (Fintype.card Step : ℝ) = 22 := by simp [Step]

theorem average_sum (g : Step → Ω → Ω) (h : ∀ i, Function.Involutive (g i)) (v : Ω → ℝ) :
    ∑ x, average g v x = ∑ x, v x := by
  simp only [average,← Finset.sum_div]
  rw [Finset.sum_comm]
  have hh (i : Step) : ∑ x, v (g i x) = ∑ x, v x := Equiv.sum_comp (h i).toPerm v
  simp_rw [hh]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,step_card]
  ring

theorem residual (g : Step → Ω → Ω) (h : ∀ i, Function.Involutive (g i)) (v : Ω → ℝ) :
    (∑ i, ∑ x, (v (g i x) - average g v x)^2) =
      22 * (normSq v - normSq (average g v)) := by
  have he (x : Ω) : ∑ i, (v (g i x) - average g v x)^2 =
       (∑ i, v (g i x)^2) - 22*(average g v x)^2 := by
    simp_rw [show ∀ z b : ℝ, (z-b)^2 = z^2 - z*(2*b)+b^2 by intros; ring]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,step_card]
    unfold average
    ring
  have hs (i : Step) : ∑ x, (v (g i x))^2 = normSq v :=
    Equiv.sum_comp (h i).toPerm (fun x => v x^2)
  rw [Finset.sum_comm]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_comm,← Finset.mul_sum]
  simp_rw [hs]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,step_card,mul_sub]
  rfl

theorem motion_le (v : Block n → ℝ) (s : Step) :
    energy v (finiteAct s) ≤ 88 * (normSq v - normSq (average finiteAct v)) := by
  let r (i : Step) := ∑ x, (v (finiteAct i x) - average finiteAct v x)^2
  have h (i : Step) : r i ≤ 22 * (normSq v - normSq (average finiteAct v)) := by
    rw [← residual _ finiteAct_inv]
    exact Finset.single_le_sum (f:=r) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ _)
  have he : energy v (finiteAct s) ≤ 2*r s + 2*r none := by
    rw [energy]
    unfold r
    rw [Finset.mul_sum, Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [show finiteAct none x = x from rfl]
    nlinarith [sq_nonneg (v (finiteAct s x)+v x-2*average finiteAct v x)]
  linarith [h s,h none]

theorem shifted_sum [AddCommGroup Ω] (v : Ω → ℝ) (hz : ∑ x, v x = 0) :
    ∑ b, energy v (fun x => x+b) = (Fintype.card Ω : ℝ) * (2 * normSq v) := by
  unfold energy
  rw [Finset.sum_comm]
  have he (x : Ω) : ∑ b, (v (x+b)-v x)^2 = normSq v + Fintype.card Ω * v x ^ 2 := by
    have hh : ∑ b, (v (x+b)-v x)^2 = ∑ b, (v b-v x)^2 :=
      Equiv.sum_comp (Equiv.addLeft x) (fun u => (v u-v x)^2)
    rw [hh]
    simp_rw [show ∀ z b : ℝ, (z-b)^2 = z^2 - z*(2*b)+b^2 by intros; ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,← Finset.sum_mul, hz,zero_mul,sub_zero,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rfl
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  unfold normSq
  ring

def ratio : ℝ := 43999 / 44000

theorem finite_gap {v : Block n → ℝ} (hz : ∑ x, v x = 0) :
    normSq (average finiteAct v) ≤ ratio * normSq v := by
  have he := Finset.sum_le_sum (s:=Finset.univ) fun b _ =>
    shift_bound v (motion_le v) b
  rw [shifted_sum v hz,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  have hp : (0:ℝ) < Fintype.card (Block n) := by positivity
  have hh := le_of_mul_le_mul_left he hp
  unfold ratio
  linarith

end TruthMines.Martin
