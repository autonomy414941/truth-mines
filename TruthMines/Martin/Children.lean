module

public import TruthMines.Martin.Mixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # A branching map carrying a binary signal down one position -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


def dropBit (x : Stream) : Stream := fun k => x (k+1)
def dropCol (x : X) : X := fun i => dropBit (x i)

theorem drop_law : MeasurePreserving dropCol fair fair := by
  apply affine_law
  · exact Measurable.of_eval fun i => Measurable.of_eval fun n =>
      (measurable_pi_apply (n+1)).comp (measurable_pi_apply i)
  · intro y
    exact ⟨fun i n => y i (n-1),fun _ => rfl⟩

def child (k : ℕ) (s : Path k) := dropCol ∘ walk act k s

theorem child_law (k : ℕ) (s : Path k) : MeasurePreserving (child k s) fair fair :=
  drop_law.comp (walk_law k s)

def Signal (x y : X) (u : Stream) :=
  x none + y none = u ∧ ∀ b, x (some b) = y (some b)

variable {x y : X} {u : Stream} {k : ℕ}

theorem Signal.act (h : Signal x y u) (s : Step) :
    Signal (act s x) (act s y) u := by
  rcases s with _|(_|⟨i,b,r⟩)
  · exact h
  · have hh (v : Stream) : v + v = 0 := by ext; simp [CharTwo.add_self_eq_zero]
    constructor
    · simp only [Martin.act,gen,rowOp,port,ite_true,h.2]
      rw [add_add_add_comm,h.1,hh,add_zero]
    · intro b
      simpa [Martin.act,gen,rowOp] using h.2 b
  · exact ⟨h.1,fun b' => by simp [Martin.act,gen,rowOp,h.2]⟩

theorem Signal.walk (h : Signal x y u) (s : Path k) :
    Signal (walk Martin.act k s x) (walk Martin.act k s y) u := by
  induction k generalizing x y with
  | zero => exact h
  | succ k ih => exact ih (h.act (s 0)) (Fin.tail s)

theorem Signal.child (h : Signal x y u) (s : Path k) :
    Signal (child k s x) (child k s y) (dropBit u) := by
  have hh := h.walk s
  exact ⟨congrArg dropBit hh.1,fun b => congrArg dropBit (hh.2 b)⟩

theorem signal_gen (x : X) :
    Signal x (gen none port true 0 x) (x port) := by
  constructor
  · ext n
    simp [gen,rowOp,shift,source,← add_assoc,CharTwo.add_self_eq_zero]
  · intro b
    simp [gen,rowOp]

theorem child_expansion (hk : ratio ^ k ≤ 1/256)
    {A : Set X} (hm : MeasurableSet A) (ha : fair.real A ≤ 1/16) :
    fair.real (crowded (child k) A) ≤ fair.real A / 4 := by
  rw [← drop_law.measureReal_preimage hm.nullMeasurableSet] at ha
  have ht := walk_expansion hk (drop_law.measurable hm) ha
  rw [drop_law.measureReal_preimage hm.nullMeasurableSet] at ht
  exact ht

def faulty (k : ℕ) (U : Set X) : ℕ → Set X
  | 0 => U
  | n+1 => U ∪ crowded (child k) (faulty k U n)

theorem faulty_mono (k : ℕ) (U : Set X) : Monotone (faulty k U) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact subset_union_left
  | succ n ih => exact union_subset_union (Subset.refl _) (crowded_mono _ ih)

theorem faulty_bound (hk : ratio ^ k ≤ 1/256) {U : Set X} (hu : MeasurableSet U)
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

theorem safe_bound (hk : ratio ^ k ≤ 1/256) {U : Set X} (hu : MeasurableSet U)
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

end TruthMines.Martin
