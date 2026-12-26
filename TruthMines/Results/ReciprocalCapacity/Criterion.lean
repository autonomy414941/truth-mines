module

public import TruthMines.Results.ReciprocalCapacity.Packing

/-!
# Critical potential criterion

When the potential is supported in a region of finite volume, almost
everywhere finiteness is equivalent to the closed-set test. No bound
on the potential or on the cost is required uniformly as the exceptional
volume goes to zero.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace TruthMines.ReciprocalCapacity

private theorem trim {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {f : X → ℝ≥0∞} (hf : Measurable f) (hvol : σ (Function.support f) < ∞)
    (hfin : ∀ᵐ x ∂σ, f x < ∞) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ E : Set X, MeasurableSet E ∧ σ Eᶜ < δ ∧ (∫⁻ x in E, f x ∂σ) < ∞ := by
  let S (n : ℕ) := {x | (n : ℝ≥0∞) < f x}
  have hs : ∀ n, MeasurableSet (S n) := fun _ => measurableSet_lt measurable_const hf
  have ha : Antitone S :=
    fun n m h x hx => lt_of_le_of_lt (show (n : ℝ≥0∞) ≤ m from Nat.cast_le.mpr h)
      (show (m : ℝ≥0∞) < f x from hx)
  have hz : σ (⋂ n, S n) = 0 := by
    refine measure_mono_null (t := {x | ¬ f x < ∞}) ?_ (ae_iff.mp hfin)
    intro x hx h
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h.ne
    exact hn.not_ge (le_of_lt (show (n : ℝ≥0∞) < f x from mem_iInter.mp hx n))
  have hs0 : σ (S 0) < ∞ :=
    lt_of_le_of_lt (measure_mono fun x hx => by
      exact (show (0 : ℝ≥0∞) < f x by simpa [S] using hx).ne') hvol
  have ht := tendsto_measure_iInter_atTop
    (μ := σ) (fun n => (hs n).nullMeasurableSet) ha ⟨0,hs0.ne⟩
  rw [hz] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hδ).exists
  refine ⟨(S n)ᶜ, (hs n).compl, by rw [compl_compl]; exact hn, ?_⟩
  have hsup : MeasurableSet (Function.support f) := hf (measurableSet_singleton 0).compl
  calc
    _ ≤ ∫⁻ x in (S n)ᶜ, (Function.support f).indicator
        (fun _ => (n : ℝ≥0∞)) x ∂σ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hs n).compl] with x hx
      by_cases hx' : f x = 0
      · simp [hx']
      rw [indicator_of_mem (show x ∈ Function.support f from hx')]
      exact le_of_not_gt hx
    _ ≤ ∫⁻ x, (Function.support f).indicator (fun _ => (n : ℝ≥0∞)) x ∂σ :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ < ∞ := by
      rw [lintegral_indicator hsup, setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top n).lt_top hvol

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ σ : Measure X} [SFinite μ] [SFinite σ]
  {d : ℕ} {c C : ℝ≥0∞}

theorem finite_of_capacity (h : Regular d σ c C) (hc : Capacity μ σ) :
    ∀ᵐ x ∂σ, potential d μ x < ∞ := by
  rw [ae_iff]
  by_contra hn
  obtain ⟨F, hF, hs, hcost⟩ := hc _ (pos_iff_ne_zero.mpr hn)
  have he := ae_lt_top (measurable_potential μ d)
    ((integral_le_cost h μ F).trans_lt (ENNReal.mul_lt_top h.finite hcost)).ne
  apply hs.not_ge
  refine measure_mono_ae ?_
  filter_upwards [(ae_restrict_iff' hF.measurableSet).mp he] with x hx
  exact fun hbad hmem => hbad (hx hmem)

theorem capacity_of_finite (h : Regular d σ c C)
    (hvol : σ (Function.support (potential d μ)) < ∞)
    (hfin : ∀ᵐ x ∂σ, potential d μ x < ∞) : Capacity μ σ := by
  intro ε hε
  have hδ : 0 < (c * ε) / (C + 1) :=
    ENNReal.div_pos (ENNReal.mul_pos h.pos.ne' hε.ne').ne'
      (ENNReal.add_lt_top.mpr ⟨h.finite, ENNReal.one_lt_top⟩).ne
  obtain ⟨E, hE, hsmall, hi⟩ := trim (measurable_potential μ d) hvol hfin hδ
  obtain ⟨F, hF, hs, hf⟩ := cost_le_integral h hE
  refine ⟨F, hF, ?_, ENNReal.lt_top_of_mul_ne_top_right ((hf μ).trans_lt hi).ne h.pos.ne'⟩
  have ht := (ENNReal.lt_div_iff_mul_lt (Or.inl (by simp))
    (Or.inl (ENNReal.add_lt_top.mpr ⟨h.finite, ENNReal.one_lt_top⟩).ne)).mp hsmall
  by_contra! hle
  apply ht.not_ge
  exact (mul_le_mul_right hle c).trans <| hs.trans <| by
    rw [mul_comm (σ Eᶜ)]
    exact mul_le_mul_left le_self_add _

theorem finite_iff_capacity (h : Regular d σ c C)
    (hvol : σ (Function.support (potential d μ)) < ∞) :
    (∀ᵐ x ∂σ, potential d μ x < ∞) ↔ Capacity μ σ :=
  ⟨capacity_of_finite h hvol, finite_of_capacity h⟩

end TruthMines.ReciprocalCapacity
