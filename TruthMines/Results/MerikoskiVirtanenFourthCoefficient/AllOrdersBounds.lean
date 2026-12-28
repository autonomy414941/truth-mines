module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrdersChecks
public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.DenseSound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-! A uniform complex inequality for every feasible matching code and every
positive natural parameter. There is no numerical approximation in the large
parameter regime: its real polynomial is nonnegative on the entire ray. -/

@[expose] public section

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders

def base (q : ℕ) : G := if q < 8 then gi 135 (-100) else gi 8 (-116)
def slope (q : ℕ) : G := if q < 8 then 0 else gi 600 230

theorem clearing_nonneg (p : Code) (hp : valid p = true) (q : ℕ)
    (hq : 0 < q) (ht : countStar p ≤ q) :
    0 ≤ (clear cOps p (q : ℂ) (base q) (slope q)).re := by
  by_cases hs : q < 8
  · have hm : q ∈ ([1,2,3,4,5,6,7] : List ℕ) := by interval_cases q <;> decide
    have hall := small_checked p hp
    simp only [shortTest, List.all_eq_true, decide_eq_true_eq] at hall
    have bound := (hall q hm).resolve_left (Nat.not_lt.mpr ht)
    have hw := integer_hom.clear_eq p (q : G) (gi 135 (-100)) 0
    simp only [map_natCast] at hw
    simp only [base,slope,ite_eq_left hs]
    rw [← hw, ← GaussianInt.intCast_re]
    exact_mod_cast bound
  · have hx : 0 ≤ (q : ℝ) - 8 := by
      apply sub_nonneg.mpr
      exact_mod_cast (Nat.le_of_not_gt hs)
    have ha := reflected_nonneg ((q : ℝ) - 8) hx (atEight p) (large_checked p hp)
    have hw := (dense_hom (((q : ℝ) - 8 : ℝ) : ℂ)).clear_eq p [8,1] (gi 8 (-116)) (gi 600 230)
    have he : denseEval (((q : ℝ) - 8 : ℝ) : ℂ) [8,1] = (q : ℂ) := by
      simp [denseEval]
      rw [map_ofNat]
      ring
    rw [he] at hw
    change 0 ≤ (denseEval _ (clear dOps p [8,1] _ _)).re at ha
    rw [hw] at ha
    simpa only [base,slope,ite_eq_right hs] using ha

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders
