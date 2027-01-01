module

public import TruthMines.Results.DigitIndependence.Blocks
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue.Basic
public import TruthMines.Results.IndependentBases.Reduction

/-!
# Uniform continuity of block coordinates

The Subspace Theorem estimate for projections of a multiplication
table gives a threshold for each requested precision. The threshold
is independent of the number and heights of the shifts.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

variable [Sampling] {I : Type} [Fintype I] {x : I → Limit}
  {R : Subalgebra ℚ Limit} {S : Submonoid (ℕ → ℚ)}

theorem Generated.moderate (h : Generated R S) {u : ℕ → ℚ} (hu : u ∈ coeffOn S) :
    Moderate u :=
  coeff_moderate (Submodule.span_mono (R := ℚ) (show (S : Set (ℕ → ℚ)) ⊆ shifts ℚ from h.le) hu)

theorem coordinates (hS : Generated R S) (hx : ∀ i, x i ∈ blocks)
    (hi : IndependentOver R x) (r : ℝ) :
    ∃ s : ℝ, ∀ b : I → Limit, (∀ i, b i ∈ R) →
      Small s (∑ i, x i * b i) → ∀ i, Small r (b i) := by
  choose a ha he using fun i => mem_blocks.mp (hx i)
  have he' {b : I → ℕ → ℚ} (hb : ∀ i, b i ∈ coeffOn S) :
      value (∑ i, a i * b i) = ∑ i, x i * value (b i) := by
    rw [value_sum (fun i => (ha i).mul (hS.moderate (hb i)))]
    exact Finset.sum_congr rfl fun i _ => by rw [value_mul (ha i) (hS.moderate (hb i)),he]
  have hf : FreeOn S a := by
    intro b hb h i
    rw [← value_eq_zero (Moderate.sum fun j => (ha j).mul (hS.moderate (hb j))), he' hb] at h
    exact (value_eq_zero (hS.moderate (hb i))).mp
      (hi _ (fun j => hS.mem.mpr ⟨_,hb j,rfl⟩) h i)
  obtain ⟨s,hs⟩ := extract_on hS.le realPlace ha hf r
  refine ⟨s,fun u hu h i => ?_⟩
  choose b hb hb' using fun j => hS.mem.mp (hu j)
  have hv := he' hb
  simp only [hb'] at hv
  rw [← hv,value_small (Moderate.sum fun j => (ha j).mul (hS.moderate (hb j)))] at h
  rw [← hb',value_small (hS.moderate (hb i))]
  exact hs b hb h i

theorem limit_coordinates (hS : Generated R S) (hx : ∀ i, x i ∈ blocks)
    (hi : IndependentOver R x) (r : ℝ) :
    ∃ s : ℝ, ∀ b : I → Limit, (∀ i, b i ∈ limits R) →
      Small s (∑ i, x i * b i) → ∀ i, Small r (b i) := by
  obtain ⟨s,hs⟩ := coordinates hS hx hi r
  refine ⟨s,fun b hb h i => ?_⟩
  choose u hu hc using fun j => (show ∃ u, (∀ k, u k ∈ R) ∧ Converges u (b j) from hb j)
  have ht := Converges.sum (s := Finset.univ) fun j _ => (Converges.const (x j)).mul (hc j)
  obtain ⟨k,hk,hk'⟩ := ((ht s).and (hc i r)).exists
  have hd := hs (fun j => u j k) (fun j => hu j k) (by simpa using hk.add h) i
  simpa using hd.sub hk'

theorem IndependentOver.limits (hi : IndependentOver R x) (hS : Generated R S)
    (hx : ∀ i, x i ∈ blocks) : IndependentOver (limits R) x := by
  intro b hb h i
  apply Small.vanish
  intro r
  obtain ⟨s,hs⟩ := limit_coordinates hS hx hi r
  exact hs b hb (by rw [h]; exact Small.zero _) i

theorem convergent_coordinates (hS : Generated R S) (hx : ∀ i, x i ∈ blocks)
    (hi : IndependentOver R x) {b : I → ℕ → Limit} (hb : ∀ i j, b i j ∈ R)
    {t : Limit} (h : Converges (fun j => ∑ i, x i * b i j) t) :
    ∃ u : I → Limit, (∀ i, u i ∈ limits R) ∧ ∑ i, x i * u i = t := by
  have hc (i : I) : ∃ v, Converges (b i) v := by
    apply complete
    intro r
    obtain ⟨s,hs⟩ := coordinates hS hx hi r
    filter_upwards [h.cauchy s] with j hj
    filter_upwards [hj] with k hk
    exact hs (fun l => b l j - b l k) (fun l => R.sub_mem (hb l j) (hb l k))
      (by simp only [mul_sub]; erw [Finset.sum_sub_distrib]; exact hk) i
  choose u hu using hc
  refine ⟨u,fun i => ⟨_,hb i,hu i⟩,?_⟩
  exact (Converges.sum (s := Finset.univ) fun i _ =>
    (Converges.const (x i)).mul (hu i)).unique h

end TruthMines.DigitIndependence
