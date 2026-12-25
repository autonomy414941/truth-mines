module

public import TruthMines.Results.UserGap.MarkedBudget
public import TruthMines.Results.UserGap.Plain

/-!
# The marked bound with positive slope in the excess of constant columns
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder
open TruthMines.Core.InformationTheory.ExponentialPacking

variable {h n : ℕ} {R : Fin h → Type} [∀ i, Fintype (R i)] {β : ℝ} (X : Books R n)

private theorem witness (hd : Decodes X) (hh : 3 ≤ h) (hβ : 0 ≤ β) (m : labels n) :
    ∃ F : Messages R → ℝ,
      ∑ z, joint X β m z * charge X m z ≤ ∑ z, joint X β m z * F z ∧
      ∑ z, joint X β m z * exp (F z) ≤ budget h β m := by
  by_cases hn : ∀ z, raw X β m z = 0
  · exact ⟨fun _ ↦ 0, by simp [joint,hn], by simpa [joint,hn] using budget_nonneg (h:=h) hβ m⟩
  let S := ∑ z, raw X β m z
  have hs : 0 < S := by
    obtain ⟨z,hz⟩ := not_forall.mp hn
    exact sum_pos' (fun z _ ↦ raw_nonneg X hβ m z)
      ⟨z,mem_univ _,lt_of_le_of_ne (raw_nonneg X hβ m z) (Ne.symm hz)⟩
  let p : Law (Messages R) := ⟨fun z ↦ S⁻¹ * raw X β m z,
    fun z ↦ mul_nonneg (by positivity) (raw_nonneg X hβ m z),
    by rw [← mul_sum]; exact inv_mul_cancel₀ hs.ne'⟩
  have hp : Separates p.w := by
    obtain ⟨c,u,hu⟩ := raw_separates X β m
    exact ⟨S⁻¹*c,u,fun z ↦ by change S⁻¹*raw X β m z = _; rw [hu,mul_assoc]⟩
  obtain ⟨s,u,he⟩ := score_exists X p m hh hp (β := β) (by
    intro z hz h0
    simp [p,h0] at hz)
  refine ⟨_,?_,paid_sum X hd hβ m s u⟩
  simp only [p,Law.mean,mul_assoc,← mul_sum] at he
  simp only [joint,mul_assoc,← mul_sum]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left he
    (by positivity : 0 < S⁻¹)) (exp_pos _).le

private theorem mass (hh : 3 ≤ h) (hβ : 0 ≤ β) :
    ∑ v : labels n × Messages R, joint X β v.1 v.2 = partition X (t β) := by
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun z _ ↦ joint_total X hh hβ z

def drift (h : ℕ) (β : ℝ) := slope h-improvement h*fraction β

def saving (h : ℕ) (β : ℝ) := improvement h*fraction β*q h-cost h β

omit [∀ i, Fintype (R i)] in
private theorem average (hh : 3 ≤ h) (hβ : 0 ≤ β) (z : Messages R) :
    ∑ m, joint X β m z * charge X m z =
      tilt X (t β) z * (n * (-benchmark h + improvement h*fraction β*q h)) -
        drift h β * (tilt X (t β) z * dev X z) := by
  have he (m) : joint X β m z * charge X m z =
      joint X β m z * (-(n*benchmark h)-slope h*dev X z) +
      improvement h * (joint X β m z * markCount m) := by unfold charge; ring
  rw [sum_congr rfl fun m _ ↦ he m, sum_add_distrib, ← sum_mul, ← mul_sum,
    joint_total X hh hβ, joint_count X hh hβ,drift,dev]
  ring

theorem marked [∀ i, Nonempty (R i)] (hd : Decodes X) (hh : 3 ≤ h) (hβ : 0 ≤ β) :
    partition X (t β) * (log (partition X (t β)) - n*benchmark h) ≤
      drift h β * excess X (t β) - partition X (t β) * (n * saving h β) := by
  choose F ha hc using witness X hd hh hβ
  let ρ (v : labels n × Messages R) := joint X β v.1 v.2
  have he := weighted_log ρ (fun v ↦ F v.1 v.2)
    (fun _ ↦ joint_nonneg X hβ ..)
    (by unfold ρ; rw [mass _ hh hβ]; exact partition_pos ..)
    (exp_pos (n*cost h β)) (by
      rw [Fintype.sum_prod_type, ← total_budget hβ n]
      exact sum_le_sum fun m _ ↦ hc m)
  unfold ρ at he
  rw [mass _ hh hβ, log_exp, Fintype.sum_prod_type] at he
  have ht := (sum_le_sum (s := univ) (fun m _ ↦ ha m)).trans he
  rw [sum_comm] at ht
  simp only [average X hh hβ,sum_sub_distrib,← sum_mul,← mul_sum] at ht
  unfold partition excess saving
  unfold partition at ht
  linarith

end TruthMines.Results.UserGap
