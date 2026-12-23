module

public import TruthMines.ThermalPressure.Doubling
public import TruthMines.ThermalPressure.Cost

/-!
# A pressure estimate at the activation exponent
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

/-- The pressure test at the *same* exponent as the candidate bulk gap.
The loss t+2 is harmless for exponential rates. -/
def LowerTail (β a : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (L t : ℕ) [NeZero L] [NeZero t], N ≤ L → N ≤ t →
    c * (L:ℝ)^3 * Real.exp (-(t:ℝ) * a) ≤ (t+2:ℝ) * doublingLog β L t

theorem lowerTail_of_band {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (h : ∃ q δ : ℝ, 0 < q ∧ q < 1 ∧ 0 < δ ∧ ∃ N : ℕ,
      ∀ (L : ℕ) [NeZero L] (m : ℕ), N ≤ L → N ≤ m →
        δ * L^3 ≤ magneticMass L hβ.le (2*m) (Real.exp (-a)) q) :
    LowerTail β a := by
  obtain ⟨q,δ,hq,h1,hd,N,hw⟩ := h
  obtain ⟨C,hC,p₀,hb⟩ := band_pressure hβ hq h1 (show 0 < δ/2 by positivity)
  let r := Real.exp (-a)
  have hr : 0 < r := Real.exp_pos _
  refine ⟨r^2 * (δ/2)/C, by positivity, max (2*N) p₀, ?_⟩
  intro L t iL it hL ht
  let m := t/2+1
  have hm : t < 2*m := by unfold m; omega
  have hm' : 2*m ≤ t+2 := by unfold m; omega
  have ht' := NeZero.pos t
  have h0 := hb L t m ht' hm (by omega) r hr.le
  have h2 := hw L m (by omega) (by omega)
  have h3 : r^(t+2) ≤ r^(2*m) :=
    pow_le_pow_of_le_one hr.le (Real.exp_le_one_iff.mpr (by linarith)) hm'
  rw [doublingLog_eq hβ.le,
    show Real.exp (-(t : ℝ) * a) = r ^ t by unfold r; rw [← Real.exp_nat_mul]; ring_nf]
  apply le_of_mul_le_mul_left _ hC
  refine le_trans ?_ (h0.trans (mul_le_mul_of_nonneg_left (short_cost _ ht' hm hm') hC.le))
  rw [show C * (r^2*(δ/2)/C * (L:ℝ)^3 * r^t) =
      r^(t+2) * (δ/2 * (L:ℝ)^3) by rw [pow_add]; field_simp]
  exact mul_le_mul h3 (by change δ * (L:ℝ)^3 ≤ magneticMass L hβ.le (2*m) r q at h2; linarith)
    (by positivity) (by positivity)

/-- Absorb the linear factor into the rate for the simpler conclusion. -/
theorem extensive_of_tail {β a : ℝ} (ha : 0 < a) (h : LowerTail β a) :
    Extensive β (2*a) := by
  obtain ⟨c,hc,N,h₀⟩ := h
  refine ⟨by positivity,c*a/(1+2*a),by positivity,N,?_⟩
  intro L t iL it hL ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (t:ℝ)+2 by positivity)
  refine le_trans ?_ (h₀ L t hL ht)
  have h₁ : ((t:ℝ)+2)*a ≤ (1+2*a) * Real.exp (t*a) := by
    have he := Real.add_one_le_exp ((t:ℝ)*a)
    have hg : 1 ≤ Real.exp ((t:ℝ)*a) := Real.one_le_exp_iff.mpr (by positivity)
    nlinarith
  have he : Real.exp (-(t:ℝ)*a) = Real.exp ((t:ℝ)*a) * Real.exp (-(t:ℝ)*(2*a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  field_simp
  linarith [mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ (L:ℝ)^3 by positivity)]

theorem extensive_exists {β : ℝ} (hβ : 0 < β) : ∃ E : ℝ, Extensive β E := by
  obtain ⟨r,q,hr,hrq,hq,hw⟩ := magnetic_floor hβ
  have hr1 := hrq.trans_lt hq
  have ha := neg_pos.mpr (Real.log_neg hr hr1)
  refine ⟨_, extensive_of_tail ha (lowerTail_of_band hβ ha ?_)⟩
  have hd := fluctuation_pos β
  refine ⟨q,3*(fluctuation β/8),hr.trans_le hrq,hq,by positivity,2, ?_⟩
  intro L inst m hL hm
  rw [neg_neg, Real.exp_log hr]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun f _ => hw L hL (2*m) (by omega) f)
  rw [Finset.sum_const, Finset.card_univ, face_count, nsmul_eq_mul] at hh
  push_cast at hh
  exact le_trans (le_of_eq (by ring)) hh

end TruthMines.ThermalPressure
