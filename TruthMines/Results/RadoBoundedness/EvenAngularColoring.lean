module

public import Mathlib.Data.Nat.Totient
public import TruthMines.Results.RadoBoundedness.PadicColoring

/-!
# Two angular colours at the prime two

The units modulo a power of two form a finite group of order a power of two.
Each nonidentity multiplier therefore has even order. Its two alternating
angular colours reduce the width of the circular valuation palettes.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

/-- Every nonidentity unit modulo a positive power of two has even order. -/
theorem two_dvd_orderOf_unit_two_pow (e : ℕ) {g : (ZMod (2^(e+1)))ˣ} (hg : g ≠ 1) :
    2 ∣ orderOf g := by
  have hd : orderOf g ∣ 2^e := by
    have h := orderOf_dvd_card (x := g)
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ (by decide : Nat.Prime 2)] at h
    simpa using h
  obtain ⟨k, _, heq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hd
  cases k with
  | zero => exact (hg (orderOf_eq_one_iff.mp (by simpa using heq))).elim
  | succ k => exact heq ▸ dvd_pow_self 2 (Nat.succ_ne_zero k)

/-- A two-adic shared prime needs only two angular colours per valuation layer. -/
theorem avoidsThree_of_two_equal_two_adic {M : ℕ} (hM : 4 ≤ M)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a+b ≠ 0)
    (hvc : vp 2 c = 0) (hd : 0 < vp 2 a) (hvab : vp 2 a = vp 2 b)
    (hbound : 2 * vp 2 (a+b) ≤ (M-2) * vp 2 a) : AvoidsThree a b c M := by
  exact avoidsThree_of_two_equal_vp_with_tags (by decide) (by decide : 0 < 2) hM
    (fun e _ hg => cayley_two_coloring_of_even_order (two_dvd_orderOf_unit_two_pow e hg))
    ha hb hc hab hvc hd hvab hbound

/-- A two-adic singleton needs only two angular colours per valuation layer. -/
theorem avoidsThree_of_one_pos_two_adic {M : ℕ} (hM : 4 ≤ M)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a+b ≠ 0)
    (hva : vp 2 a = 0) (hvb : vp 2 b = 0) (hvc : 0 < vp 2 c)
    (hbound : (M-2) * vp 2 (a+b) ≤ (M-4) * vp 2 c) : AvoidsThree a b c M := by
  exact avoidsThree_of_one_pos_vp_with_tags (by decide) (by decide : 0 < 2) hM
    (fun e _ hg => cayley_two_coloring_of_even_order (two_dvd_orderOf_unit_two_pow e hg))
    ha hb hc hab hva hvb hvc hbound

end TruthMines.RadoBoundedness
