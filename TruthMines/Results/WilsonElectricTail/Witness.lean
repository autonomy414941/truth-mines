module

public import TruthMines.Results.WilsonElectricTail.Half
public import TruthMines.Results.WilsonElectricTail.Allocation

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

def alpha (b : ℝ) (m : ℕ) := wilsonCharacterCoeff m b / ((m : ℝ)+1)

theorem alpha_eval {b : ℝ} (hb : 0 < b) (m : ℕ) :
    alpha b m = wilsonCharacterCoeff 0 b * normalizedRatio m b := by
  rw [← wilsonNormalizedCoeff_eq_normalizedRatio m hb.le, wilsonNormalizedCoeff, alpha]
  have h0 := wilsonCharacterCoeff_pos 0 hb
  push_cast
  field_simp

theorem leaf (b : ℝ) (m : ℕ) (x : G) :
    (∫ s, W b (x*s⁻¹) * χ m s ∂dg) = alpha b m * χ m x := by
  rw [← integral_mul_right_eq_self _ x]
  simp_rw [W_symm b x, mul_inv_cancel_right]
  exact central_spin _ (cW b) (W_swap b) m x

def witness (m : Fin 4 → ℕ) (s : Space) := ∏ i, χ (m i) (s i)

def probe (b : ℝ) (n : ℕ) (s : Space) : ℝ :=
  ∫ x, χ n x * fan b s x ∂dg

theorem probe_cont (b : ℝ) (n : ℕ) : Continuous (probe b n) := by
  apply cAv
  unfold Function.uncurry fan
  fun_prop

theorem witness_unit (m : Fin 4 → ℕ) : (∫ s, (witness m s)^2 ∂ds) = 1 := by
  unfold witness
  simp_rw [sq, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x => χ (m i) x * χ (m i) x)]
  simp only [χ, integral_spinCharacter_mul, ite_true, Finset.prod_const_one]

theorem witness_coeff (b : ℝ) (n : ℕ) (m : Fin 4 → ℕ) (hm : (∑ i, m i) = n) :
    (∫ s, probe b n s * witness m s ∂ds) = ∏ i, alpha b (m i) := by
  have h (x : G) : (∫ s, fan b s x * witness m s ∂ds) =
      (∏ i, alpha b (m i)) * (∏ i, χ (m i) x) := by
    unfold fan witness
    simp_rw [← Finset.prod_mul_distrib]
    rw [integral_fintype_prod_eq_prod (fun i s => W b (x*s⁻¹) * χ (m i) s)]
    simp_rw [leaf]
  unfold probe
  simp_rw [← integral_mul_const, mul_assoc]
  rw [cSwap (by unfold Function.uncurry fan witness; fun_prop)]
  simp_rw [integral_const_mul, h]
  have e := (Leading.tensor Finset.univ m).coeff n hm.le
  rw [ite_eq_left hm.symm] at e
  simp_rw [mul_left_comm (χ n _) (∏ i, alpha b (m i)), mul_comm (χ n _) (∏ i, χ (m i) _)]
  rw [integral_const_mul, e, mul_one]

theorem witness_le (b : ℝ) (n : ℕ) (m : Fin 4 → ℕ) (hm : (∑ i, m i) = n) :
    (∏ i, alpha b (m i))^2 ≤ ∫ s, probe b n s ^ 2 ∂ds := by
  let z := ∏ i, alpha b (m i)
  have hp := probe_cont b n
  have hw : Continuous (witness m) := by unfold witness; fun_prop
  have h : 0 ≤ ∫ s, (probe b n s - z * witness m s)^2 ∂ds :=
    integral_nonneg fun _ => sq_nonneg _
  have e (s) : (probe b n s - z * witness m s)^2 =
      probe b n s ^ 2 - 2*z * (probe b n s * witness m s) + z^2 * witness m s ^ 2 := by ring
  simp_rw [e] at h
  rw [integral_add (cInt (by fun_prop)) (cInt (by fun_prop)),
    integral_sub (cInt (by fun_prop)) (cInt (by fun_prop)), integral_const_mul,
    integral_const_mul, witness_coeff b n m hm, witness_unit] at h
  dsimp only [z] at h
  linarith

end TruthMines.Results.WilsonElectricTail
