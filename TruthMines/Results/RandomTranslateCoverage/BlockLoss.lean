module

public import TruthMines.Results.RandomTranslateCoverage.Frequency
public import TruthMines.Results.RandomTranslateCoverage.Parameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concentration for the weighted loss of a single block
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset Real
open scoped BigOperators Pointwise

noncomputable section

variable {N s : ℕ} [NeZero N] (W : ZMod N → ℝ) (R : Finset (ZMod N))

def mass (W : ZMod N → ℝ) := (∑ x, W x) / N

lemma mass_bound (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) :
    mass W ∈ Set.Icc (0 : ℝ) 1 := by
  rw [show mass W = 𝔼 x, W x by rw [mass, expect_eq_sum_div_card, card_univ, ZMod.card]]
  exact ⟨le_expect univ_nonempty fun x _ => (hW x).1,
    expect_le univ_nonempty fun x _ => (hW x).2⟩

private lemma one_row (P : Finset (ZMod N)) :
    𝔼 a, loss W R (insert a P) = (1 - R.card / (N : ℝ)) * loss W R P := by
  have he : (𝔼 a, gain W R P a) = R.card * loss W R P := by
    unfold gain loss
    rw [expect_sum_comm]
    have he (b : ZMod N) : (𝔼 a, residual W R P (b+a)) = (∑ x, residual W R P x) / N := by
      rw [expect_eq_sum_div_card, card_univ, ZMod.card]
      exact congrArg (· / (N : ℝ)) (Equiv.sum_comp (Equiv.addLeft b) _)
    simp_rw [he, sum_const, nsmul_eq_mul]
  simp_rw [loss_insert, div_eq_mul_inv]
  rw [expect_sub_distrib, Fintype.expect_const, ← expect_mul, he]
  ring

lemma mean_loss (s : ℕ) :
    (𝔼 y : Word N s, loss W (univ.image y) R) =
      (1 - R.card / (N : ℝ)) ^ s * mass W := by
  have hc (P : Finset (ZMod N)) : loss W P R = loss W R P := by
    simp [loss, residual, add_comm P]
  simp_rw [hc]
  induction s with
  | zero => simp [loss, residual, mass]
  | succ s ih =>
    rw [expect_cons, expect_comm]
    simp_rw [cons_rows, one_row]
    rw [← mul_expect, ih, pow_succ']
    ring

private lemma insert_cost (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    (P : Finset (ZMod N)) (a : ZMod N) :
    loss W R P - R.card / N ≤ loss W R (insert a P) ∧
    loss W R (insert a P) ≤ loss W R P := by
  rw [loss_insert]
  have h : gain W R P a ≤ R.card := by
    simpa [gain] using sum_le_card_nsmul R (fun b => residual W R P (b+a)) 1
      (fun b _ => (residual_bound W R P hW _).2)
  exact ⟨sub_le_sub_left (div_le_div_of_nonneg_right h (by positivity)) _,
    sub_le_self _ (div_nonneg (sum_nonneg fun _ _ => (residual_bound W R P hW _).1)
      (by positivity))⟩

lemma changes_loss (s : ℕ) (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) :
    ChangesBy (fun y : Word N s => loss W (univ.image y) R) (R.card / (N : ℝ)) := by
  intro i x y hxy
  let P := (univ.erase i).image x
  have he (z : Word N s) (h : ∀ j, j ≠ i → x j = z j) :
      loss W (univ.image z) R = loss W R (insert (z i) P) := by
    have hu : univ.image z = insert (z i) P := by
      conv_lhs => rw [← insert_erase (mem_univ i), image_insert]
      exact congrArg (insert (z i)) (image_congr fun j hj => (h _ (mem_erase.mp hj).1).symm)
    simp [hu, loss, residual, add_comm R]
  dsimp only
  rw [he x (by simp), he y hxy]
  obtain ⟨h₁,h₂⟩ := insert_cost W R hW P (x i)
  obtain ⟨h₃,h₄⟩ := insert_cost W R hW P (y i)
  rw [abs_le]
  constructor <;> linarith

lemma excess_identity (Q : Finset (ZMod N)) :
    excess Q R = Q.card * (R.card / (N : ℝ)) - 1 + loss (fun _ => 1) Q R := by
  have ht := hitMean_eq_sum (fun _ => 1) Q R
  simp only [hitMean, one_mul, sum_const, nsmul_eq_mul, mul_one] at ht
  rw [excess, sum_sub_distrib, sub_div, ht, loss_one, holes]
  simp only [sum_boole, filter_mem_eq_inter, univ_inter]
  ring


def Accurate (W : ZMod N → ℝ) (Q R : Finset (ZMod N)) (ξ : ℝ) : Prop :=
  excess Q R ≤ 2 * ξ ∧
  exp (-((Q.card : ℝ) * R.card / N)) * mass W ≤ loss W Q R + 2 * ξ

private lemma loss_tail {k c ξ : ℝ} (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    (hk : 0 < k) (hc : 0 < c) (hs : (s : ℝ) ≤ k)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 2 * k * c) (hR : R.card / (N : ℝ) ≤ c) :
    Typically (fun y : Word N s =>
      |loss W (univ.image y) R - (1 - R.card / (N : ℝ)) ^ s * mass W| ≤ ξ)
      (2 * exp (-(ξ ^ 2) / (4 * k * c ^ 2))) := by
  intro bad hb
  have hc' : ChangesBy (fun y : Word N s => loss W (univ.image y) R) c :=
    fun i x y h => (changes_loss W R s hW i x y h).trans hR
  rw [word_size, mul_left_comm]
  apply le_trans (two_sided_tail _ hc' hc hk hs hξ hξ' bad ?_) (by rw [ZMod.card])
  intro y hy
  rw [mean_loss]
  exact (not_le.mp (hb y hy)).le

/-- Both collision loss and the weighted contribution used in the next
step are controlled by concentration of the same statistic. -/
theorem accurate_typically {k c ξ : ℝ} (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    (hk : 0 < k) (hc : 0 < c) (hs : (s : ℝ) ≤ k)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hm : ξ ≤ 2 * k * c)
    (hR : R.card / (N : ℝ) ≤ c) (hsmall : (s * c) ^ 2 ≤ ξ) :
    Typically (fun y : Word N s => Function.Injective y → Accurate W (univ.image y) R ξ)
      (4 * exp (-(ξ ^ 2) / (4 * k * c ^ 2))) := by
  have hone (x : ZMod N) : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine (((loss_tail W R hW hk hc hs hξ hm hR).and
    (loss_tail _ R hone hk hc hs hξ hm hR)).mono ?_).weaken (by linarith)
  rintro y ⟨h₁,h₂⟩ hy
  have hn := NeZero.pos N
  have hd : R.card / (N : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (card_le_univ R).trans_eq (ZMod.card N)
  let d := R.card / (N : ℝ)
  let u := s * d
  have hd' : 0 ≤ d := by unfold d; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ^ 2 ≤ ξ := (pow_le_pow_left₀ hu
    (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg s)) 2).trans hsmall
  have he : exp (-u) ≤ 1 - u + ξ := by
    have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |-u| ≤ 1 by
      rw [abs_neg, abs_of_nonneg hu]; nlinarith))).2
    linarith
  have hpow : (1 - d) ^ s ≤ exp (-u) := by
    rw [show -u = (s : ℝ) * -d by simp [u], exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hd) (by linarith [add_one_le_exp (-d)]) _
  have hlow : exp (-u) ≤ (1 - d) ^ s + ξ := by
    rw [sub_eq_add_neg]
    linarith [one_add_mul_le_pow (show -2 ≤ -d from by change d ≤ 1 at hd; linarith) s]
  rw [Accurate, excess_identity, word_card hy, mul_div_assoc]
  have hunit : mass (N := N) (fun _ => 1) = 1 := by simp [mass, hn.ne']
  rw [hunit, mul_one] at h₂
  constructor
  · change u - 1 + _ ≤ _
    change (1 - R.card / (N : ℝ)) ^ s ≤ _ at hpow
    linarith only [he, hpow, (abs_le.mp h₂).2]
  · have hh := mul_le_mul_of_nonneg_right hlow (mass_bound W hW).1
    have hl := mul_le_of_le_one_right hξ (mass_bound W hW).2
    change exp (-u) * mass W ≤ _
    change |_ - (1 - d) ^ s * _| ≤ _ at h₁
    linarith only [hh, hl, (abs_le.mp h₁).1]

end

end TruthMines.Results.RandomTranslateCoverage
