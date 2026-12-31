module

public import TruthMines.Results.EFunctions.RecurrenceHeight

/-! # Simultaneous integral jets for a finite set of formal local solutions -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Filter Finset
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers (integers)

variable {I : Type} [Fintype I]

def IntegralJets (f : I → Series) (n : ℕ) (H : ℝ) : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧ q ∈ integers ∧ ‖q‖ ≤ H ∧
    ∀ i m, m ≤ n → q * jet m (f i) ∈ integers ∧ ‖q * jet m (f i)‖ ≤ H

lemma IntegralJets.combine {f : I → Series} {n : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ i, BoundedDen (fun m => jet m (f i)) n H) :
    IntegralJets f n (H^Fintype.card I) := by
  classical
  choose q hq hi hb hc using h
  have hp (s : Finset I) : ∏ i ∈ s, q i ∈ integers :=
    integers.prod_mem fun i _ => hi i
  have hn (s : Finset I) : ‖∏ i ∈ s, q i‖ ≤ ∏ _i ∈ s, H := by
    rw [norm_prod]
    exact prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hb i)
  rw [← card_univ, ← prod_const]
  refine ⟨∏ i, q i, prod_ne_zero_iff.mpr (fun i _ => hq i), hp _, hn _,fun i m hm => ?_⟩
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ (fun _ => H) (mem_univ i),
    mul_assoc,norm_mul]
  exact ⟨integers.mul_mem (hp _) (hc i m hm).1,
    mul_le_mul (hn _) (hc i m hm).2 (norm_nonneg _) (prod_nonneg fun _ _ => hH)⟩

theorem integral_jets {f : I → Series} (h : ∀ i, EulerEquation (f i)) (J : ℕ) (hJ : 0 < J) :
    ∃ C : ℕ, ∀ᶠ t : ℕ in atTop, IntegralJets f (J*t) ((t : ℝ)^(C*t)) := by
  choose d hd using fun i => (h i).height
  obtain ⟨D,hD⟩ := Finite.exists_le d
  refine ⟨2*(D*J)*Fintype.card I,?_⟩
  have ht : Tendsto (fun t : ℕ => J*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t hJ) tendsto_id
  filter_upwards [ht.eventually (eventually_all.mpr hd), eventually_ge_atTop J]
    with t hh hlt
  rw [mul_right_comm _ (Fintype.card I),pow_mul]
  refine IntegralJets.combine (by positivity) fun i => (hh i).mono ?_
  have h1 : 1 ≤ (t:ℝ) := by exact_mod_cast hJ.trans_le hlt
  have h₂ : (↑(J*t) : ℝ) ≤ (t:ℝ)^2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (by positivity)
  rw [mul_assoc 2, mul_assoc D,pow_mul _ 2]
  exact (pow_le_pow_left₀ (by positivity) h₂ _).trans
    (pow_le_pow_right₀ (one_le_pow₀ h1) (Nat.mul_le_mul_right _ (hD i)))

end TruthMines.EFunctions
