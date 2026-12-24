module

public import TruthMines.ThermalPressure.Pressure
public import TruthMines.ThermalPressure.Anchor
public import TruthMines.ThermalPressure.Data
public import TruthMines.ThermalPressure.Compactness
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.TransferMeasure

/-!
# A thermal pressure criterion for the plaquette spectrum

The hypothesis in `pressure_gap` is a test involving only the undeformed
partition functions. The conclusion concerns the OS spectral measure of
one observable in an even-time periodic limit, and permits a stationary atom.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

/-!
## Lower bounds for partition function ratios at fixed coupling
-/

section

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

end

/-!
## A pressure estimate at the activation exponent
-/

section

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

end

/-!
## A bulk pressure criterion for the OS spectrum of a plaquette
-/

section

open TruthMines.YangMills4DPlaquetteCorrelationLength
open Mesoscopic Filter Topology

variable {β a : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig 2)}

theorem split_correlator (hβ : 0 ≤ β) (hμ : IsEvenTimePeriodicLimit 2 β μ)
    (n : ℕ) :
    plaquetteAxialCorrelator β μ n = decaying (plaquetteMeasure hμ hβ) n +
      (plaquetteMeasure hμ hβ).real {1} :=
  (plaquette_moment hμ hβ n).symm.trans (split_moment _ n)

/-- A pressure criterion with no loss in the exponent. If no uniform
lower tail holds at energy a, there exists a periodic limit in which
the ordinary plaquette sees no transfer spectrum in (exp(-a),1).
The possible stationary atom is left intact. -/
theorem pressure_gap (hβ : 0 < β) (ha : 0 < a) (h : ¬ LowerTail β a) :
    ∃ (μ : ProbabilityMeasure (InfiniteGaugeConfig 2)) (hμ : IsEvenTimePeriodicLimit 2 β μ),
      ∀ᵐ t ∂(plaquetteMeasure hμ hβ.le).restrict moving, t.val ≤ Real.exp (-a) := by
  obtain ⟨μ,hμ,hf⟩ := fast_limit hβ.le (Real.exp_pos (-a)).le
    (fun h' => h (lowerTail_of_band hβ ha h'))
  let ν := plaquetteMeasure hμ hβ.le
  refine ⟨μ,hμ,support_of_power (B := β^2) (Real.exp_pos _) _ ?_⟩
  intro n
  have ht : Tendsto (fun k : ℕ => n+1+k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k (n+1)) tendsto_id
  have hl := ((tending_to_zero ν).comp ht).const_sub (decaying ν (n+1))
  rw [sub_zero] at hl
  apply le_of_tendsto hl
  refine Eventually.of_forall fun k => ?_
  have hd := hf n k
  rw [split_correlator hβ.le hμ, split_correlator hβ.le hμ, add_sub_add_right_eq_sub] at hd
  exact hd

/-- This yields a multiplicative estimate even across small time steps,
with no prefactor and with the stationary part removed. -/
theorem delay_contraction (hβ : 0 ≤ β) (hμ : IsEvenTimePeriodicLimit 2 β μ)
    (h : ∀ᵐ t ∂(plaquetteMeasure hμ hβ).restrict moving, t.val ≤ Real.exp (-a))
    (n k : ℕ) :
    plaquetteAxialCorrelator β μ (n+k) - (plaquetteMeasure hμ hβ).real {1} ≤
      Real.exp (-a)^k *
        (plaquetteAxialCorrelator β μ n - (plaquetteMeasure hμ hβ).real {1}) := by
  rw [split_correlator hβ hμ, split_correlator hβ hμ, add_sub_cancel_right, add_sub_cancel_right]
  let ν := (plaquetteMeasure hμ hβ).restrict moving
  have hi (m : ℕ) : Integrable (fun t : unitInterval => t.val^m) ν :=
    (continuous_subtype_val.pow m).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold decaying
  rw [← integral_const_mul]
  refine integral_mono_ae (hi _) ((hi n).const_mul _) ?_
  filter_upwards [h] with t ht
  rw [pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t.property.1 ht k)
    (pow_nonneg t.property.1 _)

end

end TruthMines.ThermalPressure
