module

public import TruthMines.Results.Martin.Mixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # A branching map carrying a binary signal down one position -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin

variable {k : ℕ} {x : X}

def faulty (k : ℕ) (U : Set X) : ℕ → Set X
  | 0 => U
  | n+1 => U ∪ crowded (child k) (faulty k U n)

theorem faulty_mono (k : ℕ) (U : Set X) : Monotone (faulty k U) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact subset_union_left
  | succ n ih => exact union_subset_union (Subset.refl _) (crowded_mono _ ih)

theorem faulty_bound (hk : k = 4096) {U : Set X} (hu : MeasurableSet U)
    (hs : fair.real U ≤ 1/32) (n : ℕ) :
    MeasurableSet (faulty k U n) ∧ fair.real (faulty k U n) ≤ 2*fair.real U := by
  induction n with
  | zero => exact ⟨hu, by rw [faulty]; linarith [measureReal_nonneg (μ:=fair) (s:=U)]⟩
  | succ n ih =>
    rw [faulty]
    exact ⟨hu.union (measurable_crowded (fun s => (child_law _ s).measurable) ih.1),
      (measureReal_union_le _ _).trans (by
        linarith [measureReal_nonneg (μ:=fair) (s:=U),ih.2,child_expansion hk ih.1 (by linarith [ih.2])])⟩

def safe (k : ℕ) (U : Set X) := (⋃ n, faulty k U n)ᶜ

theorem safe_bound (hk : k = 4096) {U : Set X} (hu : MeasurableSet U)
    (hs : fair.real U ≤ 1/32) :
    MeasurableSet (safe k U) ∧ fair.real (safe k U)ᶜ ≤ 2*fair.real U := by
  refine ⟨(MeasurableSet.iUnion fun n => (faulty_bound hk hu hs n).1).compl,?_⟩
  rw [safe,compl_compl,Measure.real]
  have hnn : 0 ≤ 2*fair.real U := mul_nonneg (by norm_num) measureReal_nonneg
  apply ENNReal.toReal_le_of_le_ofReal hnn
  rw [(faulty_mono k U).measure_iUnion]
  exact iSup_le fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hnn).mpr
    (faulty_bound hk hu hs n).2

theorem safe_start {U : Set X} (h : x ∈ safe k U) : x ∉ U :=
  fun hx => h (mem_iUnion.mpr ⟨0,hx⟩)

theorem safe_children {U : Set X} (h : x ∈ safe k U) :
    4 * (Finset.univ.filter fun s => child k s x ∉ safe k U).card < Fintype.card (Path k) := by
  have hh : ∀ᶠ n in atTop, ∀ s, child k s x ∉ safe k U → child k s x ∈ faulty k U n := by
    apply eventually_all.mpr
    intro s
    by_cases hz : child k s x ∈ safe k U
    · exact Eventually.of_forall fun _ h => False.elim (h hz)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (not_not.mp hz)
    exact (eventually_ge_atTop i).mono fun n hn _ => faulty_mono k U hn hi
  obtain ⟨n,hn⟩ := hh.exists
  by_contra! hne
  apply h
  refine mem_iUnion.mpr ⟨n+1,Or.inr (le_trans hne ?_)⟩
  apply Nat.mul_le_mul_left
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun i _ => hn i)

end TruthMines.Results.Martin
