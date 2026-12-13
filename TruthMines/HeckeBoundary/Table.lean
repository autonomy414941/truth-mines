module

public import TruthMines.HeckeBoundary.Primes

/-!
# An obstruction to approximation by Frobenius tables

There are arbitrarily large full shells on which **every** table with
the specified size has large mean absolute error. All choices of prime
generators and all assignments to labels may depend on the shell.
-/

@[expose] public noncomputable section

open Filter Fintype

namespace TruthMines.HeckeBoundary

variable {B : ℕ}

private theorem geometric {r : ℝ} (h : 0 ≤ r) (hr : r < 1) :
    Summable fun n : ℕ => ((n:ℝ)+1)^2 * r^n := by
  have t := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ)
  have a : ‖r‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg h]
  refine (((t 2 a).add ((t 1 a).mul_left 2)).add (t 0 a)).congr fun n => ?_
  ring

/-- A table can have exponentially many labels and still fail. If
`1 ≤ t < min B (1/r)`, even `D (k+1) t^k` labels cannot achieve
mean absolute error at most `r^k` on all sufficiently large shells.
In particular the assignment need not be algebraic or multiplicative. -/
theorem frequently_large_error (hB : 1 < B) (D : ℝ)
    {t r : ℝ} (ht : 0 ≤ t) (htB : t < B) (hr : 0 < r) (htr : t*r < 1) :
    ∃ᶠ k in atTop, ∀ (x : ↥(shell B k) → Point), (∀ i, (x i).p = i.val) →
      ∀ (G : Type) [Fintype G] (g : ↥(shell B k) → G) (f : G → ℂ),
        (card G : ℝ) ≤ D * ((k:ℝ)+1) * t^k →
        (card ↥(shell B k) : ℝ) * r^k < ∑ i, ‖(x i).ratio - f (g i)‖ := by
  have b : 1 < (B:ℝ) := by exact_mod_cast hB
  have b0 : 0 < (B:ℝ) := by positivity
  let u := fun k : ℕ => 8 * (D * ((k:ℝ)+1) * t^k) * (4 * B * r^k + (1/(B:ℝ))^k)
  have hs : Summable fun k : ℕ => u k * ((k:ℝ)+1) := by
    have sa := geometric (mul_nonneg ht hr.le) htr
    have sb := geometric (div_nonneg ht b0.le) ((div_lt_one b0).mpr htB)
    refine ((sa.mul_left (32 * D * B)).add (sb.mul_left (8 * D))).congr fun k => ?_
    dsimp [u]
    rw [mul_pow,div_pow,one_div_pow]
    ring
  refine (not_eventually.mp (no_sparse hB u hs)).mono ?_
  intro k hk x hx G inst g f hg
  by_contra! h
  have inj : Function.Injective fun i => (x i).p := by
    intro i j hij
    exact Subtype.ext ((hx i).symm.trans (hij.trans (hx j)))
  have ub (i : ↥(shell B k)) : ((x i).p:ℝ) ≤ (B:ℝ)^(k+1) := by
    rw [hx i]
    exact_mod_cast (shell_bounds i.property).2.le
  have a := mean_error x inj g f (by positivity) (pow_pos hr _) ub h
  rw [Fintype.card_coe] at a
  apply hk
  refine a.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 8)) (by positivity :
      0 ≤ 4 * (B:ℝ)^(k+1) * r^k + 1)).trans_eq ?_)
  dsimp [u]
  rw [one_div_pow,pow_succ]
  field_simp

/-- On arbitrarily large shells there is no mean-absolute approximation
at a geometric rate compatible with the unmodified middle inequality
and a log scale growing at most linearly in the shell number. -/
theorem middle_obstruction (hB : 1 < B)
    {A C R r : ℝ} (ha : 0 ≤ A) (hc : 0 < C) (hr : 0 < r) (hr1 : r < 1) :
    ∃ᶠ k in atTop, ∀ (x : ↥(shell B k) → Point), (∀ i, (x i).p = i.val) →
      ∀ (G : Type) [Fintype G] (g : ↥(shell B k) → G) (f : G → ℂ),
      ∀ (L gain : ℝ), 0 < L → L ≤ R * ((k:ℝ)+1) → 0 < (card G:ℝ) → 2 ≤ gain →
        C * √L + gain + 2 ≤ A * L / card G →
        (card ↥(shell B k) : ℝ) * r^k < ∑ i, ‖(x i).ratio - f (g i)‖ := by
  refine (frequently_large_error hB (A*(R+1)/C) (t := 1) zero_le_one
    (by exact_mod_cast hB) hr (by simpa)).mono ?_
  intro k hk x hx G inst g f L gain hL hR hd hg hm
  apply hk x hx G g f
  rw [one_pow,mul_one,div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ C]
  have s : √L ≤ L + 1 := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have u : √L ≤ (R+1)*((k:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [mul_assoc]
  exact (middle_cap hL hd hg hm).trans (mul_le_mul_of_nonneg_left u ha)

end TruthMines.HeckeBoundary
