module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.WidthsProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit separation of packet widths and the input tensor product gap
-/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

variable {r L : ℕ}

private theorem width_min (r : ℕ) (i : Fin r) : 48*r ≤ widthAt r i := by
  unfold widthAt
  exact Nat.le_mul_of_pos_right _ (by positivity)

private theorem width_step {i j : Fin r} (h : i < j) : 4 * widthAt r i ≤ widthAt r j := by
  unfold widthAt
  rw [mul_left_comm, ← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

private theorem scale_ineq {r a b : ℕ} (k : ℕ) (h : a + 24*r*k ≤ b) :
    (2:ℝ)^a * (24*(r : ℝ))^k ≤ 2^b := by
  have he : 24*(r : ℝ) ≤ (2:ℝ)^(24*r) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := 24*r)).le
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) he k) (by positivity))
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

public theorem explicit_widths (hr : 0 < r) (hL : 0 < L)
    (hd : ∀ i : Fin r, 2^(4 * widthAt r i * L) ≤ d+1) :
    separated d (occupied r L) (chartRatio d r L) (24*(r : ℝ))⁻¹ := by
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  · intro i
    unfold chartRatio occupied
    refine ⟨by positivity, by positivity, ?_⟩
    have hh : 2 * (widthAt r i + 1) * L + 24*r*2 ≤ 4 * widthAt r i * L := by
      have h1 := Nat.mul_le_mul_right L (width_min r i)
      have h2 := Nat.le_mul_of_pos_right (24*r) hL
      have h3 := Nat.mul_le_mul_right L (show 2 ≤ 48*r by omega)
      nlinarith
    rw [inv_pow, div_le_iff₀ (by positivity), mul_comm (((24*(r:ℝ))^2)⁻¹), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have he : (2:ℝ)^(4*widthAt r i*L) ≤ (d+1 : ℝ) := by exact_mod_cast hd i
    exact (scale_ineq 2 hh).trans he
  · intro i j hij
    let a := (widthAt r j - 1) * L
    let b := 2 * (widthAt r i + 1) * L
    have hh : b + 24*r*3 ≤ a := by
      have h1 := Nat.mul_le_mul_right L (width_min r i)
      have h2 := Nat.le_mul_of_pos_right (24*r) hL
      have h3 := Nat.mul_le_mul_right L (show 3 ≤ 24*r by omega)
      have h4 := Nat.mul_le_mul_right L (width_step hij)
      unfold a b
      rw [Nat.sub_mul]
      zify [show 1*L ≤ widthAt r j * L from
        Nat.mul_le_mul_right _ (by have := width_min r j; omega)]
      nlinarith
    have e : (d+1 : ℝ) * occupied r L j * chartRatio d r L i = (2:ℝ)^b / 2^a := by
      unfold occupied chartRatio a b
      field_simp
    rw [e, inv_pow, div_le_iff₀ (by positivity)]
    rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact scale_ineq 3 hh

private theorem source_tensor (hr : 0 < r) {A : Instance n}
    (h : ∀ ψ : Input n → ℂ, vectorNormSq ψ / 16 ≤ energy (source A) ψ)
    (v : (Fin r → Input n) → ℂ) (hv : vectorNormSq v = 1) :
    1/16 ≤ energy (assembled fun _ : Fin r => source A) v := by
  have hk (i : Fin r) : 1/16 ≤
      energy (inflate (Equiv.piSplitAt i (fun _ => Input n)) (source A)) v := by
    obtain ⟨u,hu,he⟩ := choose_slice (Equiv.piSplitAt i (fun _ => Input n)) (source A) v hv
    exact (by simpa only [hu] using (h u).trans he)
  rw [assembled, energy_weighted]
  apply le_trans (b := ∑ _i : Fin r, (r:ℝ)⁻¹ * (1/16))
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (show (r:ℝ) ≠ 0 by positivity), one_mul]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hk i) (by positivity))

public theorem packet_family_verified : Claim.packet_family := by
  intro n hn
  obtain ⟨A,hsp,hA,hs,h⟩ := widths_verified n hn
  refine ⟨A,hsp,hs,?_⟩
  intro r hr
  refine ⟨source_tensor hr hA,?_⟩
  intro L b d c q m hL hd W N Y w ρ hp hall ψ hψ
  obtain ⟨φ,hφ,he⟩ := h b d c q r m hr W N Y w _ _ _ ρ
    (explicit_widths hr hL hd) hp hall ψ hψ
  refine ⟨φ,hφ,he.trans_eq ?_⟩
  rw [add_assoc, show 24 * (24 * (r:ℝ))⁻¹ + (r:ℝ)⁻¹ = 2/(r:ℝ) by field_simp; ring]

end
end TruthMines.Results.DistributedReadoutBarrier
