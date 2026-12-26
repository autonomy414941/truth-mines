module

public import TruthMines.Results.LiftComposition.Assemble
public import TruthMines.Results.LiftComposition.Connected
public import TruthMines.Results.LiftComposition.Parallel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Attainment on the same two covers from constant to logarithmic locality. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace Grid

variable {I R : Type} [Fintype I] [Fintype R] {q : ℕ}

set_option synthInstance.maxSize 256

private theorem homogeneous (τ : Twist R) (w : Wave R) (a : ℂ) :
    logical τ (a • w) = ‖a‖^2 * logical τ w := by
  simp only [logical,reject,Pi.smul_apply,smul_eq_mul,← mul_add,norm_mul,mul_pow,
    ← mul_sum,mul_div_assoc]

private theorem any_state [Nonempty R] (w : Wave R) :
    (1 / 88) * (∑ x, ‖w x‖^2) ≤ logical (crossed R) w := by
  let n := ∑ x, ‖w x‖^2
  by_cases hn : 0 < n
  · let a := (Real.sqrt n)⁻¹
    have ha : ‖(a : ℂ)‖^2 = n⁻¹ := by
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
      unfold a
      rw [inv_pow,Real.sq_sqrt hn.le]
    have hu : unit ((a : ℂ) • w) := by
      simp only [unit,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← mul_sum,ha]
      exact inv_mul_cancel₀ hn.ne'
    have hb := connected_bound _ hu
    rw [homogeneous,ha,mul_comm,← div_eq_mul_inv] at hb
    exact (le_div_iff₀ hn).mp hb
  have he : n = 0 := le_antisymm (le_of_not_gt hn) (sum_nonneg fun _ _ => sq_nonneg _)
  change 1 / 88 * n ≤ _
  rw [he,mul_zero]
  unfold logical reject mass
  positivity

theorem attain (R I : Type) [Fintype R] [Fintype I] [Nonempty R] [Nonempty I]
    (q : ℕ) (h : Fintype.card (Letter R) = 2^q) :
    ∃ H : Replacement (I × R) Unit (Width I q) (Width I q) (q+q),
        (∃ ψ, unit ψ ∧ H.energy (parallel (I × R)) ψ = 0) ∧
        ∀ ψ, unit ψ → 1 / 88 ≤ H.energy (crossed (I × R)) ψ := by
  let e : Bits q ≃ Letter R := Fintype.equivOfCardEq (by simp [Bits,h])
  have hp : 0 < Fintype.card (Cell I) * mult R := by
    unfold mult
    positivity
  refine ⟨model I R q,?_,?_⟩
  · obtain ⟨w,hw,he⟩ := parallel_zero R
    obtain ⟨ψ,hψ,hs⟩ := product_state e w hw I
    refine ⟨ψ,hψ,?_⟩
    have hg (c : Cell I) (z : Packed I R q) : logical (parallel R) (sectionAt e ψ c z) = 0 := by
      obtain ⟨a,ha⟩ := hs c z
      rw [ha,homogeneous,he,mul_zero]
    apply mul_left_cancel₀ hp.ne'
    change _ * (model I R q).energy (copyTwist I (parallel R)) ψ = _
    rw [← assemble e]
    simp only [hg,mul_zero,sum_const_zero]
  intro ψ hψ
  apply le_of_mul_le_mul_left _ hp
  change _ ≤ _ * (model I R q).energy (copyTwist I (crossed R)) ψ
  rw [← assemble e]
  have h1 (c : Cell I) : mult R * (1/88) ≤
      ∑ z, logical (crossed R) (sectionAt e ψ c z) := by
    have hb := sum_le_sum (s := univ) fun z _ => any_state (sectionAt e ψ c z)
    rw [← mul_sum,section_unit e ψ hψ c,mul_comm] at hb
    exact hb
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc] using
    sum_le_sum (s := univ) (fun c _ => h1 c)

end Grid

end TruthMines.Results.LiftComposition
