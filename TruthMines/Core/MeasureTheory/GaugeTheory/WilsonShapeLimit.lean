module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeCovariance
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Gap

/-!
# The physical spectral consequence of one Wilson certificate per cutoff

No separate large-volume pressure estimate is assumed. The bound on
the physically scaled certificate length determines the mass. The
existence, representation and density of limiting states are independent
hypotheses. Growth of the laboratory test functions is permitted.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo

open WilsonTransfer WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open Filter
open scoped Topology NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

variable {I J : Type*} {l : Filter I}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m : ℝ} {a : I → ℝ} {p : I → ℕ}

/-- The growth hypothesis follows in particular from a uniform
bound on each family of test functions. -/
theorem bounded_growth (hm : 0 < m) (hP : Tendsto (fun i => a i * p i) l atTop)
    {C : I → ℝ} {B : ℝ} (hb : ∀ᶠ i in l, 0 ≤ C i ∧ C i ≤ B) :
    Tendsto (fun i => Real.exp (-m * (a i * p i)) * (2*C i)^4) l (𝓝 0) := by
  have hv : Tendsto (fun i => Real.exp (-m * (a i * p i))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hP.const_mul_atTop_of_neg (neg_lt_zero.mpr hm))
  have ht := hv.mul_const ((2*B)^4)
  rw [zero_mul] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [hb] with i hi
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (by norm_num) hi.1) (mul_le_mul_of_nonneg_left hi.2 (by norm_num)) _)
    (Real.exp_pos _).le

variable [l.NeBot]

/-- For example, if the physical certificate times are at most M,
one can take m = 0.0158/M. The signs of the auxiliary transfer
operators play no role in this theorem. -/
theorem physical
    (U : ℝ≥0 → H →L[ℂ] H) (hU₀ : U 0 = 1)
    (hadd : ∀ s t, U (s + t) = U s * U t) (hpos : ∀ t, (U t).IsPositive)
    (Ω : H) (hunit : ‖Ω‖ = 1) (hinv : ∀ t, U t Ω = Ω)
    (q : J → H) (hq : DenseRange q)
    (N : ℕ) (L t : I → ℕ) [∀ i, NeZero (L i)] [∀ i, NeZero (t i)]
    {β : I → ℝ} (hβ : ∀ i, 0 ≤ β i) [∀ i, NeZero (p i)]
    (w : I → J → ℕ)
    (X : ∀ i j, SpatialTest (axes (L i) (L i) (L i)) N (w i j))
    (ha : ∀ i, 0 < a i) (ha₀ : Tendsto a l (𝓝 0))
    (hP : Tendsto (fun i => a i * p i) l atTop)
    (hw : ∀ j, ∃ B : ℝ, ∀ᶠ i in l, a i * w i j ≤ B)
    (hm : 0 < m)
    (hs : ∀ᶠ i in l, seam N (β i) (t i) ≤ 0.03 ∧ m*(a i*t i) ≤ 0.0158 ∧
      2*t i ≤ L i ∧ L i ≤ p i)
    (hg : ∀ j, Tendsto
      (fun i => Real.exp (-m * (a i * p i)) * (2*(X i j).cap)^4) l (𝓝 0))
    (hconv : ∀ j (u : ℝ≥0),
      Tendsto (fun i => (X i j).connectedMoment (β i) (p i) ⌊(u : ℝ) / a i⌋₊)
        l (𝓝 (connected U Ω (q j) u)))
    (u : ℝ≥0) :
    spectrum ℝ (vacuumRestriction (U u) Ω) ⊆ Set.Icc 0 (Real.exp (-m * (u : ℝ))) := by
  have hd : ∀ᶠ i in l, ratio N (β i) (p i) (L i) (L i) (L i) - 1 ≤
      Real.exp (-m * (a i * p i)) := by
    filter_upwards [hs] with i hi
    obtain ⟨h,ht,hl,hp⟩ := hi
    rw [← mul_assoc] at ht
    have he := (spectrum_and_trace (hβ i) h (mul_pos hm (ha i)) ht hl hp).2.2
    simpa only [neg_mul,mul_assoc] using he
  refine physical_gap_of_periodic_wilson_purity U hU₀ hadd hpos Ω hunit hinv q hq N
    (fun i => axes (L i) (L i) (L i)) hβ p w X ha ha₀ hP hw hm hd ?_ hconv u
  intro j
  have ht : Tendsto (fun i => a i * ((0 : ℕ) : ℝ)) l (𝓝 0) := by simp
  have hf := ThermalTransfer.eventual_room ha hP (hw j) ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg j)
  · refine Eventually.of_forall fun i => mul_nonneg ?_ (norm_nonneg _)
    have hu := (transfer N (axes (L i) (L i) (L i)) (hβ i)).defect_nonneg (NeZero.pos (p i))
    rw [to_ratio] at hu
    exact hu
  filter_upwards [hd,hf] with i hi hfi
  exact mul_le_mul hi ((X i j).fourth_bound (β i) hfi.1) (norm_nonneg _) (Real.exp_pos _).le

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo
