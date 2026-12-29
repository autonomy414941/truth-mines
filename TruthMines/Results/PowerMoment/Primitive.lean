module

public import TruthMines.Results.PowerMoment.Powers

/-! # The primitive sixth moment at all heights -/

@[expose] public section

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PowerMoment

lemma enlarge {B K : ℕ} (T : ℕ) (hb : 0 < B) (hk : 0 < K) :
    ∃ X ≥ T, B ≤ X^K ∧ X^K ≤ (T+2)^K*B := by
  have he : ∃ X : ℕ, T ≤ X ∧ B ≤ X^K :=
    ⟨T+B,by omega,le_trans (by omega : B ≤ T+B) (Nat.le_self_pow hk.ne' _)⟩
  let X := Nat.find he
  obtain ⟨ht,hx⟩ := Nat.find_spec he
  change T ≤ X at ht
  change B ≤ X ^ K at hx
  refine ⟨X,ht,hx,?_⟩
  by_cases h : X ≤ T+2
  · exact (Nat.pow_le_pow_left h K).trans (Nat.le_mul_of_pos_right _ hb)
  have hl : (X-1)^K ≤ B := le_of_not_gt fun h' =>
    Nat.find_min he (show X-1 < X by omega) ⟨by omega,h'.le⟩
  calc
    _ ≤ (2*(X-1))^K := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hl

theorem primitive_bound {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Triple,
      (∀ x ∈ s, Box B x ∧ Primitive x) → energy (sumPow ℓ) s ≤ C * (B:ℝ)^(3+ε) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (10/ε)
  have hk : 0 < K := by exact_mod_cast (show (0:ℝ) < K from (by positivity : 0 < 10/ε).trans hK)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (primitive_powers hℓ hk)
  let A := (↑((T+2)^K:ℕ):ℝ)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨((K+1:ℕ):ℝ)^2 * A^(3+ε),by positivity,?_⟩
  intro B hB s hs
  obtain ⟨X,hx,hb,hu⟩ := enlarge T hB hk
  have hp : (1:ℝ) ≤ X := by
    have := lt_of_lt_of_le hB hb
    have hh := Nat.pos_of_ne_zero (show X ≠ 0 from fun e => by
      rw [e,zero_pow hk.ne'] at this
      exact lt_irrefl _ this)
    exact_mod_cast (show 1 ≤ X from hh)
  have he : ((3*K+10:ℕ):ℝ) ≤ (K:ℝ)*(3+ε) := by
    push_cast
    linarith only [(div_lt_iff₀ hε).mp hK]
  apply le_trans (hT X hx s fun x h =>
    ⟨fun i => ⟨((hs x h).1 i).1,((hs x h).1 i).2.trans hb⟩,(hs x h).2⟩)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← Real.rpow_natCast,← Real.mul_rpow ha.le (Nat.cast_nonneg _)]
  apply (rpow_le_rpow_of_exponent_le hp he).trans
  rw [rpow_natCast_mul (by positivity)]
  apply rpow_le_rpow (by positivity) _ (by positivity)
  unfold A
  exact_mod_cast hu

end PowerMoment
