import TruthMines.CubicSurfaces.Smooth
import TruthMines.CubicSurfaces.Supply

/-! # Paying for logarithmic poles with the three retained coordinates -/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
noncomputable section
namespace CubicSurfaces

lemma triple_cost (v : Place ℚ) {a b d : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (ua : v.abv a ≤ 1) (ub : v.abv b ≤ 1) (ud : v.abv d ≤ 1) :
    penalty v ![a/d,b/d] ≤ -log (v.abv (a*b*d)) := by
  have hp := v.abv.pos (mul_ne_zero (mul_ne_zero ha hb) hd)
  have he : v.abv (a*b*d) ≤ 1 := by
    rw [map_mul,map_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (v.abv.nonneg a) (v.abv.nonneg b)) ud).trans
      ((mul_le_of_le_one_right (v.abv.nonneg a) ub).trans ua)
  have hn := neg_nonneg.mpr (log_nonpos hp.le he)
  cases v with
  | inf w => exact (penalty_le _ _).trans hn
  | fin w =>
    by_cases h : w.abv (a*b*d) < 1
    · refine (penalty_le w.place _).trans ?_
      rw [step_eq_log]
      exact AbcCounting.log_step_le w (mul_ne_zero (mul_ne_zero ha hb) hd) h
    have hu : w.abv a = 1 ∧ w.abv b = 1 ∧ w.abv d = 1 := by
      change ¬ (Place.fin w).abv (a*b*d) < 1 at h
      rw [map_mul,map_mul] at h
      have ha' : (Place.fin w).abv a = 1 := ua.eq_or_lt.resolve_right fun H =>
        h (((mul_le_of_le_one_right (mul_nonneg (w.abv.nonneg a) (w.abv.nonneg b)) ud).trans
          (mul_le_of_le_one_right (w.abv.nonneg a) ub)).trans_lt H)
      rw [ha',one_mul] at h
      have hb' : (Place.fin w).abv b = 1 := ub.eq_or_lt.resolve_right fun H =>
        h ((mul_le_of_le_one_right (w.abv.nonneg b) ud).trans_lt H)
      rw [hb',one_mul] at h
      exact ⟨ha',hb',le_antisymm ud (not_lt.mp h)⟩
    rw [penalty,ite_eq_left]
    · exact hn
    · intro i
      change (w.place).abv _ = _
      fin_cases i <;> simp [hu.1,hu.2.1,hu.2.2,show w.place.abv = w.abv from rfl]

def retained (k : Fin 4) : Fin 3 → Fin 4 :=
  ![![1,2,3],![2,0,3],![0,1,3],![0,1,2]] k

lemma rescale_ratio (k : Fin 4) (x g : Vec ℚ) (hx : x 3 = 1)
    (t : ℚ) (ht : t ≠ 0) (v : Place ℚ) :
    let a := fun j => t * x (retained k j)
    ordinary k x = ![a 0 / a 2,a 1 / a 2] ∧
    v.abv (ratio k x g) =
      v.abv (t * (t^2 * g k) / (a 0 * a 1 * a 2)) := by
  dsimp only
  constructor
  · fin_cases k <;> simp [ordinary,retained,hx,ht,mul_div_mul_left]
  · have eq' (a b d u : ℚ) : t*(t^2*u)/(t*a*(t*b)*(t*d)) = u/(a*b*d) := by
      rw [show t*a*(t*b)*(t*d)=t^3*(a*b*d) by ring, show t*(t^2*u)=t^3*u by ring,
        mul_div_mul_left _ _ (pow_ne_zero _ ht)]
    rw [eq']
    fin_cases k <;> simp [retained,ratio,hx]

end CubicSurfaces
