import TruthMines.SpinTransport.ConeParity
import TruthMines.SpinTransport.Product

/-!
# Cancellation between distant terms in the ordered sum

A product of a transferred spin and a transverse block is nearly odd
or even under the same half turn, according to which side contains the
block. Opposite parities make the inner product at most one. Polynomial
bounds suffice to absorb the exponentially small errors in this step.
-/

open Matrix Real Finset
noncomputable section
namespace TruthMines.SpinTransport

variable {n l p q k c : ℕ} {a b : Axis} {s t u v w : ℝ}

private lemma block_action (X : Chain n) (b : Axis) (q l : ℕ) (s : ℝ) :
    size (X * flow (generator n) s (block n b q l)) ≤ l * size X := by
  rw [block, flow_sum, mul_sum]
  refine (size_sum_le _ _ (c := size X) ?_).trans_eq (by rw [card_range])
  intro i _
  rw [← size_adj, conjTranspose_mul, flow_adj (generator_adj n), spin_adj]
  have he : (flow (generator n) s (spin n b (q+i+1)))ᴴ *
      flow (generator n) s (spin n b (q+i+1)) = 1 := by
    rw [flow_adj (generator_adj n), ← flow_mul, spin_unit, flow, mul_one, exp_cancel]
  rw [size_unit_left he, size_adj]

def Parity (a : Axis) (c l : ℕ) (u : ℝ) (X : Chain n) :=
  size X ≤ 2*(l:ℝ)^4 ∧ size (flipPrefix a c X - u • X) ≤ 10*(l:ℝ)^4*leakage l

theorem product_parity (hab : b ≠ a) (hl : 2 ≤ l) (hk : k ≤ l^2)
    (hp : Buffer n l p) (hr : Buffer n l (p+k)) (hq : Buffer n l q)
    (h : Side c l p v) (h' : Side c l (p+k) w) (hb : Side c l q u)
    (ht : 0 < t) (ht' : t ≤ l) (hs : 0 ≤ s) (hs' : s ≤ l) :
    Parity a c l u (step (generator n) t (box n a p k l) *
      flow (generator n) s (block n b q l)) := by
  let X := step (generator n) t (box n a p k l)
  let Y := flow (generator n) s (block n b q l)
  have he (A : Chain n) : size (X * A) ≤ 2*(l:ℝ)^3 * size A := by
    refine (box_step_action ..).trans (mul_le_mul_of_nonneg_right ?_ (size_nn _))
    have hh : (k:ℝ) ≤ (l:ℝ)^2 := by exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg l)).trans_eq (by ring)
  have hn : 0 ≤ leakage l := by unfold leakage; positivity
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
  constructor
  · have hh := he (1 : Chain n)
    rw [mul_one, size_unit (show (1 : Chain n)ᴴ * 1 = 1 by simp), mul_one] at hh
    exact (block_action X b q l s).trans
      ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg l)).trans_eq (by ring))
  · have hh : flipPrefix a c (X*Y) - u • (X*Y) =
        (flipPrefix a c X-X)*flipPrefix a c Y + X*(flipPrefix a c Y-u • Y) := by
      unfold flipPrefix
      rw [flip_mul, sub_mul, mul_sub, mul_smul_comm]
      abel
    change size (flipPrefix a c (X*Y) - u • (X*Y)) ≤ _
    rw [hh]
    have h₁ : size ((flipPrefix a c X-X)*flipPrefix a c Y) ≤ l*(8*(l:ℝ)^2*leakage l) := by
      have hh' (Z : Chain n) : size (Z * flipPrefix a c Y) ≤ l * size Z := by
        unfold flipPrefix
        rw [← flip_size a (fun i => decide (i < c)) (Z*_),
          flip_mul, flip_twice]
        exact (block_action _ b q l s).trans_eq (by rw [flip_size])
      exact (hh' _).trans (mul_le_mul_of_nonneg_left (transfer_parity a hp hr h h' ht ht')
        (Nat.cast_nonneg l))
    have h₂ := (he _).trans (mul_le_mul_of_nonneg_left
      (block_parity hab hq hb hs hs') (by positivity : 0 ≤ 2*(l:ℝ)^3))
    refine (size_add ..).trans ((add_le_add h₁ h₂).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl' (by norm_num : 3 ≤ 4)) hn]

private lemma tiny (hl : 2 ≤ l) : 20*(l:ℝ)^8 * leakage l ≤ 1 := by
  have hl' : 2 ≤ (l:ℝ) := by exact_mod_cast hl
  have hp : (l:ℝ) ≤ exp l := by linarith [add_one_le_exp (l:ℝ)]
  have he : exp (-16 * l) = ((exp l)^16)⁻¹ := by
    rw [neg_mul, exp_neg, ← exp_nat_mul]
    norm_num
  rw [leakage, he, ← mul_assoc, mul_inv_le_iff₀ (by positivity), one_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hp 16)
  have hh : 40 ≤ (l:ℝ)^8 := by
    exact (by norm_num : (40:ℝ) ≤ 2^8).trans (pow_le_pow_left₀ (by norm_num) hl' 8)
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (l:ℝ)^8 by positivity)]

theorem opposite {X Y : Chain n} (hl : 2 ≤ l) (hx : Parity a c l (-1) X)
    (hy : Parity a c l 1 Y) : |pair X Y| ≤ 1 := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  rw [neg_one_smul, sub_neg_eq_add] at hx'
  rw [one_smul] at hy'
  have hn : 0 ≤ leakage l := by unfold leakage; positivity
  have he : 2 * pair X Y =
      pair (flipPrefix a c X + X) Y - pair X (flipPrefix a c Y - Y) := by
    unfold flipPrefix
    rw [pair_add_l, pair_sub_r, flip_pair]
    ring
  have hu := (abs_sub _ _).trans (add_le_add
    ((pair_le _ _).trans (mul_le_mul hx' hy (size_nn _) (by positivity)))
    ((pair_le _ _).trans (mul_le_mul hx hy' (size_nn _) (by positivity))))
  rw [← he, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
  linarith only [hu, tiny hl]

end TruthMines.SpinTransport
