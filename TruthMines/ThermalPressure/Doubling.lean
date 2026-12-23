module

public import TruthMines.ThermalPressure.Pressure
public import TruthMines.ThermalPressure.PairTime

/-!
# Lower bounds for partition function ratios at fixed coupling
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

/-- The logarithm of the partition function doubling test. Its spatial
size is fixed during the doubling. Both factors have the original coupling. -/
def doublingLog (β : ℝ) (L t : ℕ) [NeZero L] [NeZero t] : ℝ :=
  Real.log (partitionFunction 2 (slabShape t L) β ^ 2 / partitionFunction 2 (slabShape (2*t) L) β)

theorem doublingLog_eq {β : ℝ} (hβ : 0 ≤ β) (L t : ℕ) [NeZero L] [NeZero t] :
    doublingLog β L t = thermalCost (transfer 2 (cube L) hβ) t (2*t) := by
  let T := transfer 2 (cube L) hβ
  have ht : 0 < t := NeZero.pos _
  have h1 := T.pos _ ht
  have h2 := T.pos (2*t) (by omega)
  unfold doublingLog slabShape
  rw [← Z_eq 2 (cube L) hβ t, ← Z_eq 2 (cube L) hβ (2*t),
    Real.log_div (pow_pos h1 _).ne' h2.ne', Real.log_pow, thermalCost]
  push_cast
  rw [show 2*(t:ℝ) - t = t by ring]
  field_simp
  ring

/-- An extensive lower bound at arbitrarily low temperatures. The
period and spatial threshold can depend on the coupling. -/
def Extensive (β E : ℝ) : Prop :=
  0 < E ∧ ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, ∀ (L t : ℕ) [NeZero L] [NeZero t], n ≤ L → n ≤ t →
    c * (L:ℝ)^3 * Real.exp (-(t : ℝ) * E) ≤ doublingLog β L t

theorem extensive_of_band {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (h : ∃ q δ : ℝ, 0 < q ∧ q < 1 ∧ 0 < δ ∧ ∃ N : ℕ,
      ∀ (L : ℕ) [NeZero L] (m : ℕ), N ≤ L → N ≤ m →
        δ * L^3 ≤ magneticMass L hβ.le (2*m) (Real.exp (-a)) q) :
    Extensive β (2*a) := by
  obtain ⟨q,δ,hq,h1,hd,N,hw⟩ := h
  obtain ⟨C,hC,p₀,hb⟩ := band_pressure hβ hq h1 (show 0 < δ/2 by positivity)
  refine ⟨by positivity, δ/2/C, by positivity, max N p₀, ?_⟩
  intro L t iL it hL ht
  have ht' := NeZero.pos t
  have h0 := hb L t t ht' (by omega) (by omega) _ (Real.exp_pos (-a)).le
  have h2 := hw L t (by omega) (by omega)
  have he : Real.exp (-(t : ℝ) * (2*a)) = Real.exp (-a) ^ (2*t) := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [doublingLog_eq hβ.le, he]
  apply le_of_mul_le_mul_left _ hC
  apply le_trans _ h0
  rw [show C * (δ/2/C * (L:ℝ)^3 * Real.exp (-a)^(2*t)) =
      Real.exp (-a)^(2*t) * (δ/2 * (L:ℝ)^3) by field_simp]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem extensive_exists {β : ℝ} (hβ : 0 < β) : ∃ E : ℝ, Extensive β E := by
  obtain ⟨r,q,hr,hrq,hq,hw⟩ := magnetic_floor hβ
  have hr1 := hrq.trans_lt hq
  refine ⟨_, extensive_of_band hβ (neg_pos.mpr (Real.log_neg hr hr1)) ?_⟩
  have hd := fluctuation_pos β
  refine ⟨q,3*(fluctuation β/8),hr.trans_le hrq,hq,by positivity,2, ?_⟩
  intro L inst m hL hm
  rw [neg_neg, Real.exp_log hr]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun f _ => hw L hL (2*m) (by omega) f)
  rw [Finset.sum_const, Finset.card_univ, face_count, nsmul_eq_mul] at hh
  push_cast at hh
  exact le_trans (le_of_eq (by ring)) hh

end TruthMines.ThermalPressure
