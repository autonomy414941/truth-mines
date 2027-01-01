module

public import TruthMines.Results.DigitIndependence.Written
public import TruthMines.Results.DigitIndependence.Mixtures

/-!
# Approximation and repetition models over a table

The denominator and the loss of support in a basis change are fixed
before choosing any pair of repeated positions.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

variable [Sampling] {A I : Type} [Fintype A] [Fintype I] {w : Place ℚ} {c : ℝ}
  {x : A → Limit} {z : I → Limit} {v u : Limit} {C : ℝ}

structure Model (w : Place ℚ) (c : ℝ) (x : A → Limit) (u : Limit) : Prop where
  blocks : ∀ i, x i ∈ TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue.blocks
  approx : ∀ r, ∃ y, Written w (line c) x y ∧ Small r (u-y)

/-- Repetition with arbitrarily deep cancellation after the second
prefix is scaled by the corresponding positive power of the base. -/
def Repeats (w : Place ℚ) (c : ℝ) (x : A → Limit) (u : Limit) :=
  ∀ r : ℝ, ∃ (t s : ℕ → ℚ) (y : Limit), t ∈ alongLine w c ∧ s ∈ alongLine w c ∧
    0 ≤ rate realPlace s ∧ rate realPlace s ≤ rate realPlace t ∧ value t ≠ value s ∧
    Written w (above c 0) x y ∧ Small r ((value t - value s)*u-y)

structure Reduction (w : Place ℚ) (c : ℝ) (x : A → Limit) (z : I → Limit)
    (v : Limit) (C : ℝ) : Prop where
  blocks : ∀ i, z i ∈ TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue.blocks
  independent : IndependentOver (sums w c) z
  mem : v ∈ sums w c
  ne : v ≠ 0
  nonneg : 0 ≤ C
  transform : ∀ i, Written w (above c C) z (v * x i)

private theorem truncate (hx : u ∈ sums w c) : ∃ k, InBand w (above c k) u := by
  obtain ⟨s,hs⟩ := (mem_sums.mp hx).finite_lines (c+1)
  obtain ⟨k,hk⟩ := s.bddAbove
  refine ⟨k,hs.mono fun a b p => ⟨p.1,?_⟩⟩
  have he := p.1
  unfold line at he
  rw [show -a = b-(c+1)*a by rw [he]; ring]
  exact hk p.2

theorem reduction (w : Place ℚ) (c : ℝ) (hx : ∀ i, x i ∈ blocks) :
    ∃ (I : Type) (_ : Fintype I) (z : I → Limit) (v : Limit) (C : ℝ), Reduction w c x z v C := by
  obtain ⟨I,hI,z,v,m,hz,hi,hv,hv',hm,he⟩ := independent_table (sums w c) x
  choose k hk using fun i j => truncate (hm i j)
  obtain ⟨K,hK⟩ := (Set.finite_range (fun t : A × I => k t.1 t.2)).bddAbove
  refine ⟨I,hI,z,v,max 0 K,fun j => ?_,hi,hv,hv',le_max_left ..,fun i => ?_⟩
  · obtain ⟨a,ha⟩ := hz j
    rw [← ha]
    exact hx a
  refine ⟨m i,fun j => (hk i j).mono (fun a b p => ⟨p.1,p.2.trans ?_⟩), (he i).symm⟩
  exact (hK (Set.mem_range_self (f := fun t : A × I => k t.1 t.2) (i,j))).trans (le_max_right ..)

theorem Reduction.expand (h : Reduction w c x z v C) (hm : Model w c x u) :
    ∃ b : I → Limit, (∀ i, b i ∈ limits (sums w c)) ∧ ∑ i, z i * b i = v * u := by
  choose y hy he using fun j : ℕ => hm.approx (-(j:ℝ))
  have hc : Converges y u := by
    intro r
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-r))] with j hj
    simpa only [neg_sub] using (he j).neg.mono (by linarith : -(j:ℝ) ≤ r)
  have hc' (j : ℕ) : Written w (line c) z (v*y j) :=
    (hy j).transform h.transform (fun a b u t p q => line_add _ _ _ _ _ p.1 q)
  choose b hb hb' using hc'
  exact convergent_coordinates (generated_line w c) h.blocks h.independent
    (b := fun i j => b j i) (fun i j => mem_sums.mpr (hb j i))
    (((Converges.const v).mul hc).congr fun j => (hb' j).symm)

end TruthMines.DigitIndependence
