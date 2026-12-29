module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrdersBounds
public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.VertexModel
public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.PaddedWitness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the uniform reflected polynomial inequality with the actual
matching model. The clearing factor is strictly positive and real. -/

@[expose] public section

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders

noncomputable def tilt (q : ℕ) : ℂ := (base q : ℂ)+(slope q : ℂ)/(q : ℂ)
private noncomputable def κ (q : ℕ) : ℂ := 1130*((q : ℂ)*(q : ℂ))

private lemma conjugate_product : (cBar : ℂ)*(c₀ : ℂ) = 1130 := by
  have h : cBar*c₀ = 1130 := by decide
  simpa only [map_mul,map_ofNat] using congrArg GaussianInt.toComplex h

private lemma power_complex (x : ℂ) (n : ℕ) : power cOps x n = x^n := by
  induction n with
  | zero => simp [power,cOps]
  | succ n ih =>
    change power cOps x n*x = x^(n+1)
    rw [ih,pow_succ]

private noncomputable def hatY (p : Code) (q : ℕ) : List J :=
  (((presentRows p).map fun i => (q : ℂ)*((coreA i + bZ (p i) : G) : ℂ)) ++
   ((absentCols p).map fun j => (q : ℂ)*((base q + coreB j : G) : ℂ)+(slope q : ℂ))).map
     fun y => (y,1)

private noncomputable def hatD (p : Code) (q : ℕ) : List J :=
  rows.map fun i => if starAt p i then
    (κ q + (cBar : ℂ)*(((coreA i - base q : G) : ℂ)*(q : ℂ) + -(slope q : ℂ)),1)
    else (κ q,0)

private lemma y_scale (p : Code) (q : ℕ) (hq : (q : ℂ) ≠ 0) :
    hatY p q =
      (((Y p (tilt q)).map fun y => (y,(1 : ℂ))).map
        fun h => ((q : ℂ)*h.1,(q : ℂ)*(q : ℂ)⁻¹*h.2)) := by
  simp only [hatY,Y,List.map_append,List.map_map,Function.comp_def,mul_inv_cancel₀ hq,one_mul,
    A₄,B₅,coreB,map_add]
  congr 1
  apply List.map_congr_left
  intro i _
  congr 1
  unfold tilt
  field_simp
  ring

private lemma d_scale (p : Code) (q : ℕ) (hq : (q : ℂ) ≠ 0) :
    hatD p q = (rows.map (H p (repeatedSum q) (tilt q))).map
        (fun h => (κ q*h.1,κ q*(κ q)⁻¹*h.2)) := by
  have hk : κ q ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hq hq)
  simp only [hatD,List.map_map,Function.comp_def,mul_inv_cancel₀ hk,one_mul]
  apply List.map_congr_left
  intro i _
  by_cases hi : starAt p i
  · simp only [H,hi,ite_true,map_sub, A₄]
    congr 1
    have hh : (cBar : ℂ) = 1130/(c₀ : ℂ) := (eq_div_iff c0_ne).mpr conjugate_product
    rw [hh]
    dsimp only [κ,repeatedSum,tilt]
    field_simp [hq,c0_ne]
    ring
  · simp [H,hi]

private lemma y_calc (p : Code) (hp : valid p = true) (q : ℕ) (hq : (q : ℂ) ≠ 0) :
    jet cOps (hatY p q) =
      ((q : ℂ)^4 * (Yjet p (tilt q)).1,(q : ℂ)^3 * (Yjet p (tilt q)).2) := by
  rw [y_scale p q hq,jet_scale]
  have hlen : (Y p (tilt q)).length = 4 := by
    simp only [Y,List.length_append,List.length_map,presentRows,absentCols,y_length p hp]
  simp only [List.length_map,hlen,Yjet]
  congr 1
  field_simp

private lemma d_calc (p : Code) (q : ℕ) (hq : (q : ℂ) ≠ 0) :
    jet cOps (hatD p q) =
      ((κ q)^4 * (Djet p (repeatedSum q) (tilt q)).1,
        (κ q)^3 * (Djet p (repeatedSum q) (tilt q)).2) := by
  rw [d_scale p q hq,jet_scale]
  have hk : κ q ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hq hq)
  have hlen : rows.length = 4 := rfl
  simp only [List.length_map,hlen,Djet]
  congr 1
  field_simp

/-- Every term of the reflected expression is the same term as in the
normalized spectral coefficient, up to its common positive denominator. -/
theorem clear_model (p : Code) (hp : valid p = true) (q : ℕ) (hq : 0 < q) :
    clear cOps p (q : ℂ) (base q) (slope q) =
      ((1130 : ℂ)^4*(q : ℂ)^13) *
        ((-309144007 : ℂ) - (eta : ℂ)*model p q (repeatedSum q) (tilt q)) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  let y := jet cOps (hatY p q)
  let d := jet cOps (hatD p q)
  unfold clear
  dsimp only [cOps]
  simp only [map_one,map_zero,map_ofNat]
  change (((-309144007 : G)*1130^4 : G) : ℂ)*power cOps (q : ℂ) 13 +
    -((eta : ℂ)*((((q : ℂ) + -((countStar p : G) : ℂ))*y.1 +
      (c₀ : ℂ)*(((q : ℂ)*(q : ℂ))*y.2))*d.1 + ((κ q)*y.1)*d.2)) = _
  dsimp only [y,d]
  rw [y_calc p hp q hq',d_calc p q hq',power_complex]
  simp only [map_mul,map_pow,map_neg,map_ofNat,map_natCast,model]
  dsimp only [κ]
  field_simp [hq']
  ring

theorem model_upper (p : Code) (hp : valid p = true) (q : ℕ) (hq : 0 < q)
    (ht : countStar p ≤ q) :
    ((eta : ℂ)*model p q (repeatedSum q) (tilt q)).re ≤ -309144007 := by
  have hh := clearing_nonneg p hp q hq ht
  rw [clear_model p hp q hq] at hh
  have ha : (0 : ℝ) < 1130^4*(q : ℝ)^13 := by positivity
  have hb : 0 ≤ ((1130 : ℝ)^4*(q : ℝ)^13) *
      (-309144007-((eta : ℂ)*model p q (repeatedSum q) (tilt q)).re) := by
    have hf : ((1130 : ℂ)^4*(q : ℂ)^13) = ((((1130 : ℝ)^4*(q : ℝ)^13) : ℝ) : ℂ) := by
      push_cast
      rfl
    have hr (a : ℝ) (w : ℂ) : ((a : ℂ)*w).re = a*w.re := by simp
    rw [hf,hr] at hh
    have hz : (-(309144007 : ℂ)).re = -(309144007 : ℝ) := by norm_num
    simpa only [Complex.sub_re,hz] using hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hb ha)

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders
