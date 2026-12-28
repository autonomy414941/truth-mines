module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Lehmann
public import TruthMines.Results.WilsonWeakCoupling.Slice
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.SliceObs
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Transfer
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Top
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Period

/-!
# The Wilson thermal band and its entropy cost

Use the pair (i,j) with source i and target j throughout. In the physical
application we sum over all spatial translates of the three orientations of
an elementary magnetic plaquette. The energy band represented by r ≤ λⱼ/λᵢ ≤ q
can carry a fixed mass per unit volume even if it contains no isolated level.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

/-!
## Local creation weights at finite temperature

For an ordered pair (source, target) the transfer ratio is the target
value divided by the source value. Zero columns carry no thermal weight. We count all transitions
above a ratio threshold and charge the whole mass for the reverse insertion.
The operators need not be self-adjoint.
-/

section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H)

/-- Thermal weight carried by matrix entries above the given ratio threshold. -/
def band (p : ℕ) (r : ℝ) (A : H →L[ℂ] H) : ℝ :=
  ∑' ij : T.Index × T.Index, if r * T.value ij.1 ≤ T.value ij.2 then
    T.weight p 0 0 A ij else 0

/-- Reverse transition mass, with no restriction on the energy. -/
def reverseMass (p : ℕ) (A : H →L[ℂ] H) : ℝ :=
  (T.pair p 0 0 (star A)).re

/-- Rényi entropy of order `t/p` of the normalized transfer power at period `p`. -/
def thermalCost (T : ThermalTransfer H) (t p : ℕ) : ℝ :=
  (p * Real.log (T.Z t) - t * Real.log (T.Z p)) / ((p : ℝ) - t)

theorem band_summable {p : ℕ} (hp : 0 < p) (r : ℝ) (A : H →L[ℂ] H) :
    Summable (fun ij : T.Index × T.Index => if r * T.value ij.1 ≤ T.value ij.2 then
      T.weight p 0 0 A ij else 0) := by
  refine Summable.of_nonneg_of_le (fun ij => ?_) (fun ij => ?_)
    (T.lehmann (p := p) (w := 0) (n := 0) (by simpa using hp) A).1.summable
  · split
    · exact T.weight_nonneg hp 0 0 A ij
    · exact le_rfl
  · split
    · exact le_rfl
    · exact T.weight_nonneg hp 0 0 A ij

end

/-!
## Physical plaquette weights in a compact interval of positive energies
-/

section

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open WilsonTransfer WilsonThermal SU2WilsonBessel WilsonWeakCoupling
open scoped InnerProductSpace

variable {L : ℕ} [NeZero L]

/-- The unrenormalized half trace on one spatial face. -/
def loop (f : Face L) : SliceObs (cube L) 2 := by
  refine ⟨⟨fun V => (halfTrace (plaquetteHolonomy (sliceLift V) f.1) : ℂ), ?_⟩, ?_⟩
  · exact Complex.continuous_ofReal.comp (continuous_halfTrace.comp
      ((continuous_plaquetteHolonomy f.1).comp continuous_sliceLift))
  · intro g V
    have he (e : Link4D (sliceLengths (cube L))) (hne : e.2 ≠ 0) :
        sliceLift (sliceGauge g V) e = gaugeTransform g (sliceLift V) e := by
      simp only [sliceLift, dite_eq_left hne]
      rfl
    have hp : plaquetteHolonomy (sliceLift (sliceGauge g V)) f.1 =
        plaquetteHolonomy (gaugeTransform g (sliceLift V)) f.1 := by
      obtain ⟨⟨⟨x,i,j⟩,hij⟩,hi⟩ := f
      change i ≠ 0 at hi
      have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) hij).ne'
      unfold plaquetteHolonomy
      rw [he (x,i) hi, he (shiftSite x i,j) hj, he (shiftSite x j,i) hi, he (x,j) hj]
    simp only [ContinuousMap.coe_mk, hp, halfTrace, trace_plaquetteHolonomy_gaugeTransform]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The ordered pair is (source, target). -/
def intervalMass (T : ThermalTransfer H) (p : ℕ) (r q : ℝ) (A : H →L[ℂ] H) : ℝ :=
  ∑' ij : T.Index × T.Index, if r * T.value ij.1 ≤ T.value ij.2 ∧
    T.value ij.2 ≤ q * T.value ij.1 then T.weight p 0 0 A ij else 0

/-- Total spectral mass of spatial plaquettes, summed over the three orientations
and all sites of the periodic spatial cube. -/
def magneticMass (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (p : ℕ) (r q : ℝ) : ℝ :=
  ∑ f : Face L, intervalMass (transfer 2 (cube L) hβ) p r q (loop f).M

end

/-!
## Charging a signed sum to separated subfamilies
-/

section

variable {α : Type*} [DecidableEq α]

/-- Greedy packing with signed weights. A neighborhood may include the
selected site, and may contain more than the sites in actual conflict. -/
theorem packing (w : α → ℝ) {D : ℕ} {C : ℝ}
    (near : α → Finset α) (hn : ∀ x, (near x).card ≤ D)
    (hs : ∀ x, x ∈ near x) {R : α → α → Prop} (hr : ∀ x y, y ∉ near x → R x y ∧ R y x)
    (s : Finset α) (hc : ∀ u ⊆ s, ∀ (_ : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → R i j),
      ∑ i ∈ u, w i ≤ C) : ∑ i ∈ s, w i ≤ (D:ℝ) * C := by
  induction s using Finset.strongInductionOn generalizing C with
  | _ s ih =>
    have h0 : 0 ≤ C := by simpa using hc ∅ (Finset.empty_subset s) (by simp)
    by_cases h : ∀ i ∈ s, w i ≤ 0
    · exact (Finset.sum_nonpos h).trans (by positivity)
    push Not at h
    obtain ⟨z,hz,hp⟩ := h
    obtain ⟨x,hx,hm⟩ := Finset.exists_max_image s w ⟨z,hz⟩
    have hxp := hp.trans_le (hm z hz)
    let t := s \ near x
    have ht : t ⊂ s := by
      refine ⟨Finset.sdiff_subset, fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (h hx)).2 (hs x)
    have hh : ∑ i ∈ t, w i ≤ (D:ℝ) * (C - w x) := by
      refine ih t ht ?_
      intro u hu hR
      have hdis (i : α) (hi : i ∈ u) := (Finset.mem_sdiff.mp (hu hi)).2
      have hxu : x ∉ u := fun h => hdis _ h (hs x)
      have h' := hc (insert x u) (Finset.insert_subset hx (hu.trans ht.subset))
      rw [Finset.sum_insert hxu] at h'
      rw [le_sub_iff_add_le, add_comm]
      apply h'
      intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl|hi' <;> rcases Finset.mem_insert.mp hj with rfl|hj'
      · contradiction
      · exact (hr _ _ (hdis _ hj')).1
      · exact (hr _ _ (hdis _ hi')).2
      exact hR _ hi' _ hj' hij
    have hb : ∑ i ∈ s \ t, w i ≤ (D:ℝ) * w x := by
      have hu : s \ t ⊆ near x := by
        intro i hi
        obtain ⟨hi,hi'⟩ := Finset.mem_sdiff.mp hi
        exact Classical.byContradiction fun hh => hi' (Finset.mem_sdiff.mpr ⟨hi,hh⟩)
      have hd := (Finset.card_le_card hu).trans (hn x)
      refine (Finset.sum_le_sum (fun i hi => hm i (Finset.sdiff_subset hi))).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hxp.le
    rw [← Finset.sum_sdiff ht.subset]
    linarith

end

/-!
## Changing the thermal period without losing an exponential rate
-/

section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p t : ℕ}

private theorem vacuum_cost (ht : 0 < t) {i : T.Index} (hi : 0 < T.value i)
    (hm : ∀ j, T.value j ≤ T.value i) :
    0 ≤ Real.log (T.Z t) - t * Real.log (T.value i) ∧
      Real.log (T.Z t) - t * Real.log (T.value i) ≤ thermalCost T t (2*t) := by
  have ht' : (0:ℝ) < t := by positivity
  have h1 := T.pos _ ht
  have h2 := T.pos (2*t) (by omega)
  have h3 := T.excess_le_defect hi hm ht
  rw [ThermalTransfer.excess, ThermalTransfer.defect, sub_le_sub_iff_right] at h3
  have h4 := Real.log_le_log (div_pos h1 (pow_pos hi t)) h3
  rw [Real.log_div h1.ne' (pow_pos hi _).ne', Real.log_pow, Real.log_div (pow_pos h1 _).ne' h2.ne',
    Real.log_pow] at h4
  have h5 := T.excess_nonneg hi ht
  rw [ThermalTransfer.excess, sub_nonneg] at h5
  have h6 := Real.log_nonneg h5
  rw [Real.log_div h1.ne' (pow_pos hi _).ne', Real.log_pow] at h6
  refine ⟨h6, h4.trans_eq ?_⟩
  unfold thermalCost
  push_cast
  rw [show 2*(t:ℝ) - t = t by ring]
  field_simp

/-- Keep the full exponential rate by using the first even period
strictly above t. The price for the change of period is only linear. -/
theorem short_cost (ht : 0 < t) (hp : t < p) (h : p ≤ t + 2) :
    thermalCost T t p ≤ ((t:ℝ)+2) * thermalCost T t (2*t) := by
  obtain ⟨i,hi,hm⟩ := T.exists_top
  obtain ⟨h0,h1⟩ := vacuum_cost T ht hi hm
  have h2 : T.value i ^ p ≤ T.Z p :=
    le_hasSum (T.powers p (by omega)) i (fun j _ => pow_nonneg (T.nonneg j) _)
  have h3 := Real.log_le_log (pow_pos hi p) h2
  rw [Real.log_pow] at h3
  have h4 : (t:ℝ)+1 ≤ p := by exact_mod_cast hp
  have h5 : (p:ℝ) ≤ t+2 := by exact_mod_cast h
  refine le_trans ?_ (mul_le_mul h5 h1 h0 (by positivity))
  unfold thermalCost
  rw [div_le_iff₀ (by linarith : (0:ℝ) < (p:ℝ)-t)]
  refine le_trans ?_ (le_mul_of_one_le_right
    (mul_nonneg (Nat.cast_nonneg p) h0) (by linarith))
  linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg t)]

end

end TruthMines.ThermalPressure
