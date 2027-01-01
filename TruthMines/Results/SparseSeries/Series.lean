module

public import TruthMines.Results.SparseSeries.Statement
public import TruthMines.Results.SparseSeries.Prefix
public import TruthMines.Results.SparseSeries.Interval
public import TruthMines.Results.SparseSeries.Extension
public import TruthMines.Results.SparseSeries.Sampling

/-!
# Expansions of sparse algebraic series

Cut the series at degree An. For any requested precision a further
cut at Wn makes the tail negligible. Between the two cuts we only
need a bounded list of shifts along the selected scales.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along along_le)
open scoped Classical Topology

open TruthMines.LacunarySeries (Small Geometric)

variable {K I : Type} [Field K] [NumberField K] [Fintype I] {σ : K →ₐ[ℚ] ℂ}
    {α : I → K} {u : ℕ → I → ℕ} {c : ℕ → K}

theorem expands [Sampling] {T : ℕ → ℕ} {M b : ℝ} (hd : Sparse (degrees u))
    (hc : Small (degrees u) c) (hz : Geometric (degrees u) (fun k => σ (entry α u c k)) b)
    (hw : Window (fun t => hd.pre (2^t)) (fun k => degrees u k + 1) T M) :
    Expands σ α (value σ α u c) := by
  intro A hA
  obtain ⟨g,hg,he⟩ := prefix_generated σ α hd hc hw hA
  refine ⟨Unit, inferInstance,g,fun _ => tick σ 1,hg,fun _ => tick_generated σ 1, fun w => ?_⟩
  obtain ⟨W,C,hW,hC,ht⟩ := hd.tail hz A w
  obtain ⟨m,f,hf,hs⟩ := interval hd hw hA hW
  refine ⟨Fin m, inferInstance,fun n j => c (f n j),fun n j => u (f n j),fun _ => (),
    light hc hA hf,⟨W,hf⟩,C,hC,?_⟩
  filter_upwards [he,hs,ht.filter_mono along_le] with n hn hs ht
  simp only [Pi.sub_apply, Pi.add_apply, hn, Finset.sum_apply, Pi.mul_apply, tick, one_pow, map_one,
    one_mul, term, map_sum]
  rw [← hs (fun k => σ (entry α u c k))] at ht
  exact ht

/-- An absolutely convergent sparse algebraic series can be sampled
together with any finite collection of other admissible values. -/
theorem admits (hd : Sparse (degrees u)) (hc : Small (degrees u) c)
    (hα : ∀ i, ‖σ (α i)‖ < 1) : Admits (value σ α u c) := by
  obtain ⟨b,hb⟩ := geometric hd hc hα
  obtain ⟨R,hR,ht⟩ := hd.count
  refine ⟨fun t => hd.pre (2^t),fun k => degrees u k + 1,R,hR,?_,?_⟩
  · filter_upwards [ht] with t h
    rwa [Set.ncard_eq_toFinset_card _ (hd.finite_lt _)] at h
  · intro s T M hw
    exact ((expands hd hc hb hw).action hα).mem

end TruthMines.SparseSeries
