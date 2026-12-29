module

public import TruthMines.Results.LacunarySeries.Representatives

/-!
# Simultaneously avoiding the supports

The filter quantifies over *all* late logarithmic cutoffs with sufficiently
large fixed clearance. For finitely many Hadamard supports there are always
such cutoffs, even with a separate logarithmic rate for each support.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter
open scoped Classical Topology

variable {ι : Type} {z : ι → ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ}

/-- Increasing the required distance from each support and moving the
lower bound on the cutoff to infinity. -/
def cutFilter (z : ι → ℂ) (u : ι → ℕ → ℕ) (I : Finset ι) : Filter ℝ where
  sets := {s | ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in (atTop : Filter ℝ),
    (∀ i ∈ I, ∀ k, D ≤ |(u i k : ℝ) - t / logRate (z i)|) → t ∈ s}
  univ_sets := ⟨0,le_rfl,.of_forall fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro a b ⟨D,hD,h⟩ hab
    exact ⟨D,hD,h.mono fun _ ht hc => hab (ht hc)⟩
  inter_sets := by
    rintro a b ⟨D,hD,h⟩ ⟨E,_,h'⟩
    refine ⟨max D E, hD.trans (le_max_left _ _), ?_⟩
    filter_upwards [h,h'] with t ht ht' hc
    exact ⟨ht fun i hi k => le_trans (le_max_left ..) (hc i hi k),
      ht' fun i hi k => le_trans (le_max_right ..) (hc i hi k)⟩

theorem cutFilter_le (z : ι → ℂ) (u : ι → ℕ → ℕ) (I : Finset ι) :
    cutFilter z u I ≤ atTop := by
  intro s hs
  exact ⟨0, le_rfl, (eventually_mem_set.mpr hs).mono fun _ ht _ => ht⟩

theorem avoids_cutFilter (z : ι → ℂ) (u : ι → ℕ → ℕ) {I : Finset ι} {i : ι}
    (hi : i ∈ I) : Avoids (cutFilter z u I) (z i) (u i) :=
  fun D => ⟨max D 0, le_max_right .., .of_forall fun _ hc k =>
    le_trans (le_max_left ..) (hc i hi k)⟩

theorem cutFilter_neBot (hz : ∀ i, z i ∈ points) (hu : ∀ i, Hadamard (u i) (ρ i))
    (I : Finset ι) : NeBot (cutFilter z u I) := by
  apply forall_mem_nonempty_iff_neBot.mp
  rintro s ⟨D,hD,hs⟩
  obtain ⟨L,_,h⟩ := scaled_clear_cuts (fun i : I => hu i)
    (fun i => logRate (z i)) (fun i => logRate_pos (hz i).2.1 (hz i).2.2) hD
  obtain ⟨T,hT⟩ := eventually_atTop.mp hs
  obtain ⟨_,ht,a,⟨ha,_⟩,hc⟩ := ((eventually_ge_atTop T).and h).exists
  exact ⟨a, hT a (ht.trans ha) fun i hi => hc ⟨i,hi⟩⟩

end TruthMines.LacunarySeries
