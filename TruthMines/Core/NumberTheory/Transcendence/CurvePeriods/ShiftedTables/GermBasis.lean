module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Sequences
import TruthMines.Core.Analysis.PolynomialGrowth

/-!
# Bases of germs of products of shifts

At some multiplicity the rank of the products at most doubles upon
increasing every exponent bound by one. Choosing bases *among* the
products retains the S-unit property of their entries.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open Filter Module TruthMines.Core.Analysis
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)
open scoped Classical

variable {K R : Type} [Field K] [Sampling]

def space (v : R → ℕ → K) := Submodule.span K (Set.range (atScale ∘ v))

structure Trim (v : R → ℕ → K) where
  I : Type
  finite : Fintype I
  idx : I → R
  inj : Function.Injective idx
  span : space (v ∘ idx) = space v
  li : LinearIndependent K (atScale ∘ (v ∘ idx))

attribute [instance] Trim.finite

variable {v : R → ℕ → K}

theorem can_trim [Fintype R] (v : R → ℕ → K) : Nonempty (Trim v) := by
  obtain ⟨I,idx,hin,hsp,hli⟩ := exists_linearIndependent' K (atScale ∘ v)
  exact ⟨I,Fintype.ofInjective idx hin,idx,hin,hsp,hli⟩

theorem Trim.card (T : Trim v) : Fintype.card T.I = finrank K (space v) := by
  rw [← T.span]
  exact (finrank_span_eq_card T.li).symm

theorem Trim.write (T : Trim v) {p : ℕ → K} (hp : atScale p ∈ space v) :
    ∃ c : T.I → K, ∀ᶠ n in along, (∑ i, c i * v (T.idx i) n) = p n := by
  rw [← T.span] at hp
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hp
  have he : atScale (∑ i, c i • v (T.idx i)) = atScale p := by
    simpa only [map_sum, atScale_smul, Function.comp_apply] using hc
  refine ⟨c,?_⟩
  filter_upwards [atScale_eq.mp he] with n hn
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hn

theorem rank_pos [Fintype R] (h : ∃ i, v i = 1) : 0 < finrank K (space v) := by
  have : Module.Finite K (space v) := Module.Finite.span_of_finite _ (Set.finite_range _)
  obtain ⟨i,hi⟩ := h
  have hm : atScale (v i) ∈ space v := Submodule.subset_span (Set.mem_range_self i)
  rw [hi, map_one] at hm
  exact (finrank_pos_iff_exists_ne_zero (M := space v)).mpr
    ⟨⟨1,hm⟩,fun h => one_ne_zero (congrArg Subtype.val h)⟩

variable [Fintype R]

abbrev Powers (R : Type) (m : ℕ) := R → Fin (m + 1)

def powerProduct (s : R → ℕ → K) (m : ℕ) (e : Powers R m) : ℕ → K :=
  ∏ r, s r ^ (e r).val

omit [Sampling] in
@[simp] theorem powerProduct_zero (s : R → ℕ → K) (m : ℕ) :
    powerProduct s m 0 = 1 := by simp [powerProduct]

omit [Sampling] in
theorem powerProduct_mem {S : Submonoid (ℕ → K)} {s : R → ℕ → K} (hs : ∀ i, s i ∈ S)
    (m : ℕ) (e : Powers R m) : powerProduct s m e ∈ S :=
  Submonoid.prod_mem _ fun i _ => S.pow_mem (hs i) _

omit [Sampling] in
theorem advance (s : R → ℕ → K) (m : ℕ) (e : Powers R m) (r : R) :
    ∃ e', s r * powerProduct s m e = powerProduct s (m + 1) e' := by
  let f (i : R) := if i = r then 1 else 0
  let e' : Powers R (m + 1) := fun i =>
    ⟨f i + (e i).val, by unfold f; have := (e i).isLt; split <;> omega⟩
  refine ⟨e',?_⟩
  simp only [powerProduct, e', pow_add, Finset.prod_mul_distrib]
  simp [f]

theorem stable_rank (s : R → ℕ → K) :
    ∃ m, finrank K (space (powerProduct s (m+1))) ≤ 2 * finrank K (space (powerProduct s m)) := by
  refine slow_growth (fun m => finrank K (space (powerProduct s m)))
    (C := 1) (d := Fintype.card R) (rank_pos ⟨0,powerProduct_zero ..⟩) (fun m => ?_) 1
  refine (finrank_range_le_card (R := K) (atScale ∘ powerProduct s m)).trans ?_
  simp [Powers]

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
