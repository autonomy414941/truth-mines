module

public import TruthMines.Results.WilsonElectricTail.Peeling

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {K : X → X → ℝ} {F : Frame X} {b : ℝ}

def base (K : X → X → ℝ) := ∫ p : X × X, K p.1 p.2 ∂μ.prod μ

theorem base_pos (h : RP K) (hp : ∀ l r, 0 < K l r) : 0 < base μ K := by
  apply (integral_pos_iff_support_of_nonneg
    (f := fun p : X × X => K p.1 p.2) (fun p => (hp _ _).le) (cInt h.cont)).mpr
  have he : Function.support (fun p : X × X => K p.1 p.2) = Set.univ :=
    Set.eq_univ_of_forall fun p => (hp _ _).ne'
  rw [he, measure_univ]
  exact zero_lt_one

theorem assemble_low (h : RP K) (hp : ∀ l r, 0 < K l r)
    {H : X → X → Star → ℝ} (hc : Continuous (fun p : (X × X) × Star => H p.1.1 p.1.2 p.2))
    {a : ℝ} (ha : ∀ l r, a ≤ ∫ u, H l r u ∂du) :
    a * base μ K ≤ assemble μ K H := by
  unfold base assemble
  rw [mul_comm, ← integral_mul_const]
  apply integral_mono (cInt (by exact h.cont.mul continuous_const))
    (cInt (by exact h.cont.mul (cAv (μ := du) (f := fun (p : X × X) u => H p.1 p.2 u) hc)))
  exact fun p => mul_le_mul_of_nonneg_left (ha _ _) (hp _ _).le

theorem assemble_high (h : RP K) (hp : ∀ l r, 0 < K l r)
    {H : X → X → Star → ℝ} (hc : Continuous (fun p : (X × X) × Star => H p.1.1 p.1.2 p.2))
    {a : ℝ} (ha : ∀ l r, (∫ u, H l r u ∂du) ≤ a) :
    assemble μ K H ≤ a * base μ K := by
  unfold base assemble
  rw [mul_comm, ← integral_mul_const]
  apply integral_mono
    (cInt (by exact h.cont.mul (cAv (μ := du) (f := fun (p : X × X) u => H p.1 p.2 u) hc)))
    (cInt (by exact h.cont.mul continuous_const))
  exact fun p => mul_le_mul_of_nonneg_left (ha _ _) (hp _ _).le

theorem normal_comparison (hb : 0 ≤ b) (h : RP K) (hp : ∀ l r, 0 < K l r) (hf : Regular F) :
    Real.exp (-72*b) * base μ K ≤ assemble μ K (ordinary b F) ∧
      assemble μ K (ordinary b F) ≤ base μ K := by
  constructor
  · apply assemble_low μ h hp (hf.normal b)
    intro l r
    apply mean_floor (by unfold ordinary outer sides fan; fun_prop)
    intro u
    rw [show -72*b = -2*b*(36 : ℕ) by push_cast; ring]
    exact (Envelope.normal hb F l r u).low
  · apply le_trans (assemble_high μ h hp (hf.normal b) (a := 1) ?_) (one_mul _).le
    intro l r
    apply (le_abs_self _).trans
    apply abs_av
    intro u
    have ht := Envelope.normal hb F l r u
    exact (abs_of_pos ht.pos).le.trans ht.high

end TruthMines.Results.WilsonElectricTail
