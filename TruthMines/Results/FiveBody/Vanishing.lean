module

public import TruthMines.Results.FiveBody.NewtonOccupation

/-!
# Vanishing occupation costs for pointwise eventual tests

Different initial states may need different scale cutoffs before the
test succeeds. Only the phase functions need to be measurable.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

lemma null_by_tails {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (P : ℕ → α → Prop) {s : Set α} (hs : ∀ x ∈ s, ∀ᶠ n in atTop, P n x)
    {F : ℕ → ENNReal} (hf : Tendsto F atTop (𝓝 0))
    (h : ∀ n, μ {x | P n x} ≤ F n) : μ s = 0 := by
  let S (N : ℕ) := {x | ∀ n ≥ N, P n x}
  have he : s ⊆ ⋃ N, S N := fun x hx => mem_iUnion.mpr (eventually_atTop.1 (hs x hx))
  apply measure_mono_null he
  apply measure_iUnion_null
  intro N
  apply nonpos_iff_eq_zero.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hf
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (measure_mono (fun x hx => hx n hn : S N ⊆ {x | P n x})).trans (h n)

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {T : ℝ} {s : Set (FullPhase ι)}

def Pays (m : ι → ℝ) (T : ℝ) (G : FullPhase ι → ENNReal) (z : FullPhase ι) : Prop :=
  ∃ (τ : ℝ) (q u : ℝ → Config ι), τ ∈ Icc 0 T ∧ (q 0,u 0) = z ∧
    Regular m q u (Icc 0 τ) ∧ 1 ≤ ∫⁻ t in Icc 0 τ, G (q t,u t)

theorem null_by_occupation (hm : ∀ i, 0 < m i) (G : ℕ → FullPhase ι → ENNReal)
    (hg : ∀ n, Measurable (G n)) {F : ℕ → ENNReal}
    (hf : Tendsto F atTop (𝓝 0)) (hb : ∀ n, (∫⁻ z, G n z) ≤ F n)
    (hs : ∀ z ∈ s, ∀ᶠ n in atTop, Pays m T (G n) z) :
    volume s = 0 := by
  have hh : Tendsto (fun n => ENNReal.ofReal T * F n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal T) hf
      (Or.inr ENNReal.ofReal_ne_top)
  apply null_by_tails (fun n => Pays m T (G n)) hs hh
  intro n
  have hu := newton_occupation hm (hg n) (c := 1) (T := T)
    (s := {z | Pays m T (G n) z}) (fun _ hz => hz)
  rw [one_mul,mul_comm] at hu
  exact hu.trans (mul_le_mul_right (hb n) _)

end TruthMines.FiveBody
