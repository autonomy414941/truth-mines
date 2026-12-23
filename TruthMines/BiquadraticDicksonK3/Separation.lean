module

public import TruthMines.BiquadraticDicksonK3.Places
public import TruthMines.BiquadraticDicksonK3.Persistence
import Mathlib.Tactic.NormNum

/-!
# Distinct square classes after every positive power

In the second example the quartic splits locally. To exclude repeated
roots after taking powers we transfer a putative equality of squared
traces from the fixed 449-adic place to a 31-adic place, where the
two discriminants have different square classes.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

variable {K : Type*} [Field K] {a b m : K} {n : ℕ}

theorem nonsquare_scale {a u : K} (ha : ¬IsSquare a) (hu : u ≠ 0) :
    ¬IsSquare (a*u^2) := by
  intro h
  have hv := h.div (show IsSquare (u^2) from ⟨u, sq u⟩)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hu)] at hv
  exact ha hv

theorem preserve_nonsquare (hm : m ≠ 0) (ha : ¬IsSquare (delta a m))
    (hu : seq a m n ≠ 0) : ¬IsSquare (powerTrace a m n ^ 2 - 4) := by
  rw [power_delta a m hm]
  exact nonsquare_scale ha (div_ne_zero hu (pow_ne_zero _ hm))

theorem preserve_square (hm : m ≠ 0) (ha : IsSquare (delta a m)) :
    IsSquare (powerTrace a m n ^ 2 - 4) := by
  rw [power_delta a m hm]
  exact ha.mul ⟨_, sq _⟩

theorem preserve_independence (hm : m ≠ 0) (hab : ¬IsSquare (delta a m * delta b m))
    (hu : seq a m n ≠ 0) (hv : seq b m n ≠ 0) :
    ¬IsSquare ((powerTrace a m n ^ 2 - 4) * (powerTrace b m n ^ 2 - 4)) := by
  rw [power_delta a m hm, power_delta b m hm, mul_mul_mul_comm, ← mul_pow]
  exact nonsquare_scale hab (mul_ne_zero (div_ne_zero hu (pow_ne_zero _ hm))
    (div_ne_zero hv (pow_ne_zero _ hm)))

theorem preserve_nonzero (hm : m ≠ 0) (ha : delta a m ≠ 0)
    (hu : seq a m n ≠ 0) : powerTrace a m n ^ 2 - 4 ≠ 0 := by
  rw [power_delta a m hm]
  exact mul_ne_zero ha (pow_ne_zero _ (div_ne_zero hu (pow_ne_zero _ hm)))

variable [CharZero K] {x y : K}

theorem separate281 (hx : x^2 = 2) (hy : y^2 = 5) (hn : 0 < n) :
    powerTrace (first281.atPoint x y) (2*281) n ^ 2 ≠
    powerTrace (second281.atPoint x y) (2*281) n ^ 2 := by
  intro e
  obtain ⟨u,v,hu,hv,hA,hB⟩ := distinguish31
  have h := (persist281 hu hv hn).1
  have ha : ¬IsSquare (powerTrace (first281.atPoint u v) (2*281) n ^ 2 - 4) :=
    preserve_nonsquare (by norm_num) (by simpa [Coordinates.disc] using hA) h
  have hb : IsSquare (powerTrace (second281.atPoint u v) (2*281) n ^ 2 - 4) :=
    preserve_square (by norm_num) (by simpa [Coordinates.disc] using hB)
  have he : (first281.numer (2*281) n).atPoint x y ^ 2 =
      (second281.numer (2*281) n).atPoint x y ^ 2 := by
    unfold powerTrace at e
    rw [div_pow, div_pow] at e
    rw [Coordinates.at_numer hx hy, Coordinates.at_numer hx hy]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [div_eq_mul_inv, div_eq_mul_inv] at e
    have hd : (2:K)*281 ≠ 0 := by norm_num
    exact mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 2 (pow_ne_zero n hd))) e
  have hf := Coordinates.transfer_sq hx hy he hu hv
  rw [Coordinates.at_numer hu hv, Coordinates.at_numer hu hv] at hf
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hf
  apply ha
  unfold powerTrace at hb ⊢
  rw [div_pow, hf, ← div_pow]
  exact hb

end Sample


end TruthMines.BiquadraticDicksonK3
