module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Global supports at the computed centre

The hypotheses on the radial energy encode the two Taylor bounds.
E is the change in the radial energy, c its initial slope, T the
tangent part of the pin change, H the initial pin distance, h its
final distance, and L the sum of the two half squared chords.
-/
@[expose] public section
namespace PairSupport

open Real

theorem radial {E c T H h L : ℝ}
    (hL : 0 ≤ L) (hL' : L ≤ 4)
    (hH : 0 ≤ H) (hH' : H ≤ 0.005^2)
    (hT : |T| ≤ 0.01*√L)
    (hp : (1-0.005^2/2)*L ≤ h-H-T) (hp' : h-H-T ≤ L)
    (hc : 2-H ≤ c) (hc' : c ≤ 2+3/32)
    (localSupport : c*(h-H)-(h-H)^2/2 ≤ E)
    (floor : H ≤ h → ((2-H)^2 - (max 0 (2-h))^2)/2 ≤ E) :
    0.48*L ≤ E-c*T := by
  obtain ⟨t1,t2⟩ := abs_le.mp hT
  by_cases small : L ≤ 2
  · have hs : √L ≤ 1.415 := by
      nlinarith [sq_sqrt hL]
    have hr : |h-H| ≤ 1.425*√L := by
      rw [abs_le]
      constructor
      · linarith [sqrt_nonneg L]
      · nlinarith [sq_sqrt hL, sqrt_nonneg L]
    have hb : (h-H)^2 ≤ 1.425^2*L := by
      calc
        _ = |h-H|^2 := (sq_abs _).symm
        _ ≤ (1.425*√L)^2 := pow_le_pow_left₀ (abs_nonneg _) hr _
        _ = _ := by rw [mul_pow, sq_sqrt hL]
    have hl : 1.999*L ≤ c*(h-H-T) := by
      have cl : 1.9999 ≤ c := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ c by linarith)]
    linarith
  · have hs : √L ≤ 2 := by nlinarith [sq_sqrt hL]
    have ha : 1.9799 ≤ h := by linarith
    have hb : max 0 (2-h) ≤ 0.0201 := by rw [max_le_iff]; constructor <;> linarith
    have hm : (max 0 (2-h))^2 ≤ 0.0201^2 :=
      pow_le_pow_left₀ (le_max_left _ _) hb _
    have hy : 1.9999^2 ≤ (2-H)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have ht : c*T ≤ (2+3/32)*0.02 := by
      calc
        _ ≤ c*0.02 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc' (by norm_num)
    linarith [floor (by linarith)]

theorem total {X g E : ℝ} (hx : 0 ≤ X) (hg : 0 ≤ g)
    (support : 0.48*X + 1.99*g - (0.021+0.021^2/2)*(3*X+4*g) -
      0.011^2/2*(2*X) ≤ E) :
    0.41*X + 1.9*g ≤ E := by
  linarith

end PairSupport

