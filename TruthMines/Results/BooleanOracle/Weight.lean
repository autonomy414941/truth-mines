-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Compression

/-!
# Counting compressed restrictions

A tape cut off at twice the certificate width suffices. The alphabet has
polynomial size in that width. A fixed variable carries weight R compared to
a free variable of weight one.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Switch
open Finset
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] {w R : ℕ} {f : Cube A → Bool}

abbrev Message (w : ℕ) := Fin (w+w) → Token w

def price (w : ℕ) := 2 * (Fintype.card (Token w))^2

lemma price_formula (w : ℕ) : price w = 2 * ((w+1)*((w+1)*2))^2 := by
  simp [price, Token, Fintype.card_prod]

lemma price_pos (w : ℕ) : 0 < price w := by rw [price_formula]; positivity

lemma enough (hr : price w ≤ R) :
    2^w * Fintype.card (Message w) ≤ R^w := by
  rw [Fintype.card_fun, Fintype.card_fin, ← two_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left hr w

open Classical in
def difficult (w : ℕ) (f : Cube A → Bool) (ρ : Partial A) : Bool :=
  decide (¬ FullQuery w (pin ρ f))

omit [Fintype A] [DecidableEq A] in
lemma difficult_iff (w : ℕ) (f : Cube A → Bool) (ρ : Partial A) :
    difficult w f ρ = true ↔ ¬ FullQuery w (pin ρ f) := by
  classical
  simp [difficult]

lemma weigh_injection {X Y : Type} [Fintype X] [Fintype Y] (e : X → Y)
    (hi : Function.Injective e) (g : Y → ℕ) :
    ∑ x, g (e x) ≤ ∑ y, g y := by
  classical
  rw [← sum_image (f := g) hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)

lemma compression_bound (hf : PositiveQuery w f) (hr : price w ≤ R) :
    2^w * (∑ ρ : Partial A, if difficult w f ρ then R^(fixed ρ).card else 0) ≤
      ∑ σ : Partial A, R^(fixed σ).card := by
  classical
  obtain ⟨D⟩ := has_terms hf
  let S := univ.filter fun ρ ↦ difficult w f ρ = true
  have ex (ρ : ↥S) : ∃ σ z, D.Record w ρ.val σ z :=
    D.compress w ((difficult_iff _ _ _).mp (mem_filter.mp ρ.property).2)
  choose σ z hs using ex
  let e (ρ : ↥S) : Partial A × Message w := (σ ρ, fun j ↦ z ρ j.val)
  have hinj : Function.Injective e := by
    intro ρ τ he
    have he' : σ ρ = σ τ := congrArg Prod.fst he
    have hz : z ρ = z τ := by
      funext j
      by_cases hj : j < w+w
      · exact congrFun (congrArg Prod.snd he) ⟨j,hj⟩
      · rw [(hs ρ).2.2.1 j (by omega), (hs τ).2.2.1 j (by omega)]
    apply Subtype.ext
    rw [← (hs ρ).2.2.2 (w+1) (by omega), ← (hs τ).2.2.2 (w+1) (by omega), he', hz]
  let g (y : Partial A × Message w) := R^(fixed y.1).card
  have hp : 0 < R := (price_pos _).trans_le hr
  have hcost (ρ : ↥S) : Fintype.card (Message w) * (2^w * R^(fixed ρ.val).card) ≤ g (e ρ) := by
    rw [← mul_assoc, mul_comm (Fintype.card (Message w))]
    refine le_trans (Nat.mul_le_mul_right _ (enough hr)) ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp (by have hh := (hs ρ).2.1; dsimp [e]; omega)
  have hsum := (sum_le_sum (s := univ) (fun ρ _ ↦ hcost ρ)).trans (weigh_injection e hinj g)
  rw [← mul_sum, ← mul_sum, Fintype.sum_prod_type] at hsum
  simp only [g, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hsum
  rw [← sum_filter]
  change 2^w * ∑ ρ ∈ S, R^(fixed ρ).card ≤ _
  rw [← sum_attach S]
  exact Nat.le_of_mul_le_mul_left hsum Fintype.card_pos

end
end TruthMines.Results.BooleanOracle.Switch
