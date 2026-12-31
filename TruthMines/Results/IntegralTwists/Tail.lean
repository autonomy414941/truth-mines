module

public import TruthMines.Results.IntegralTwists.Windows

/-!
# Large extraction factors

On Y ≤ y ≤ 2Y the input height is O(X Y^(k/n)). Each input
contributes at least Y^(k-1) to the power-divisor moment on one
of the two rays. This works even for arbitrarily large Y.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

def cutoff (F : ℤ[X]) (k B : ℕ) (X T : ℝ) :=
  endpoint B (radius F * (X * T^(exponent F k)))

def width (F : ℤ[X]) (B : ℕ) := radius F + B + 1

variable {F : ℤ[X]} {X Y : ℝ} {k : ℕ}

lemma width_pos (hn : 0 < F.natDegree) (B : ℕ) : 0 < width F B := by
  have := radius_pos hn
  unfold width
  positivity

lemma cutoff_pos (F : ℤ[X]) (k B : ℕ) (X T : ℝ) : 1 ≤ cutoff F k B X T :=
  Nat.succ_pos _

lemma cutoff_le (hn : 0 < F.natDegree) (hk : 0 < k) (B : ℕ) (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    (cutoff F k B X Y : ℝ) ≤ width F B * (X * Y^(exponent F k)) := by
  have hr := radius_pos hn
  have ht := one_le_mul_of_one_le_of_one_le hX (one_le_rpow hY (exponent_pos hn hk).le)
  apply (endpoint_bounds B (by positivity : 0 ≤ radius F * (X * Y^(exponent F k)))).2.trans
  rw [width,add_mul,add_mul,one_mul]
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) B) ht]

lemma cutoff_mono (hn : 0 < F.natDegree) (hk : 0 < k) (B : ℕ)
    (hX : 0 ≤ X) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ Y) :
    cutoff F k B X t ≤ cutoff F k B X Y := by
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow ht h (exponent_pos hn hk).le) hX) (radius_pos hn).le
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.floor_mono hh) _) _

private lemma moment_bound (hF : Simple F) (hn : 2 ≤ F.natDegree) {l : ℕ} (hl : 1 ≤ l)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y → ∀ s : Finset ℕ,
      (∀ y ∈ s, Y ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2*Y) →
      Y^l * total F (l+1) X s ≤ C * (cutoff F (l+1) B X (2*Y) : ℝ)^(1+δ) := by
  obtain ⟨B,h⟩ := input_windows hn (l+1)
  obtain ⟨C,hC,hc⟩ := power_divisors hF δ hd
  obtain ⟨D,hD,hd'⟩ := power_divisors (simple_reflected hF) δ hd
  refine ⟨B,C+D,by positivity,?_⟩
  intro X Y hX hY s hs
  let M := cutoff F (l+1) B X (2*Y)
  have hp := (zero_lt_one.trans_le hX).le
  have hm : 1 ≤ M := cutoff_pos ..
  rw [add_mul]
  apply le_trans _ (add_le_add (hc M l hm hl s) (hd' M l hm hl s))
  rw [total,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  obtain ⟨ha,hb⟩ := hs y hy
  have hy' := Nat.cast_pos (α := ℝ) |>.mp ((zero_lt_one.trans_le hY).trans_le ha)
  have he := (h X hp y hy').1
  have hu := cutoff_mono (show 0 < F.natDegree by omega) (Nat.succ_pos l) B hp
    (Nat.cast_nonneg _) hb
  rw [← mul_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) ha l)
    (he.trans (add_le_add (actual_mono _ _ _ hu) (actual_mono _ _ _ hu)))
    (by positivity) (by positivity)

theorem large_factors (hF : Simple F) (hn : 2 ≤ F.natDegree) (hk : 2 ≤ k)
    {δ : ℝ} (hd : 0 < δ) (hg : exponent F k * (1+δ) < (k : ℝ)-1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X T : ℝ, 1 ≤ X → 1 ≤ T → ∀ s : Finset ℕ, (∀ y ∈ s, T < (y : ℝ)) →
      total F k X s ≤ C * X^(1+δ) * T^(exponent F k * (1+δ) - ((k : ℝ)-1)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨B,C,hC,h⟩ := moment_bound hF hn (show 1 ≤ l by omega) hd
  let r := exponent F (l+1)
  let q := r * (1+δ) - (l : ℝ)
  have hq : q < 0 := by
    unfold q r
    rw [Nat.cast_succ,add_sub_cancel_right] at hg
    exact sub_neg.mpr hg
  have hn' : 0 < F.natDegree := by omega
  have hw := width_pos hn' B
  let A := C * (width F B * (2:ℝ)^r)^(1+δ)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨geometric q * A,mul_pos (geometric_pos hq) ha,?_⟩
  intro X T hX ht s hs
  rw [Nat.cast_succ,add_sub_cancel_right,mul_assoc (geometric q) A]
  apply dyadic_sum (fun y => (#(inputs F (l+1) X y) : ℝ)) Nat.cast hq
    (by positivity : 0 ≤ A * X^(1+δ)) ht s (fun y hy => (hs y hy).le)
  intro Y hY t _ hu
  have hy := ht.trans hY
  have hy' := zero_lt_one.trans_le hy
  apply le_of_mul_le_mul_left _ (pow_pos hy' l)
  apply (h X Y hX hy t hu).trans
  apply (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    (cutoff_le hn' (Nat.succ_pos l) B hX (show 1 ≤ 2*Y by linarith))
    (show 0 ≤ 1+δ by positivity)) hC.le).trans_eq
  change C * (width F B * (X * (2*Y)^r))^(1+δ) = Y^l * (A * X^(1+δ) * Y^q)
  unfold q A
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy'.le,
    mul_rpow hw.le (by positivity),mul_rpow (by positivity : 0 ≤ X) (by positivity),
    mul_rpow (by positivity : 0 ≤ (2:ℝ)^r) (by positivity),
    mul_rpow hw.le (by positivity),rpow_sub hy',rpow_natCast,rpow_mul hy'.le]
  field_simp

end IntegralTwists
