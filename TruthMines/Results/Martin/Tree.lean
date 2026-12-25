module

public import TruthMines.Results.Martin.Law
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # The positive free shifts and the longest-word packing -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


abbrev Alphabet := ℕ ⊕ Row
abbrev Γ := FreeGroup Alphabet
abbrev Coord := Row × ℕ
abbrev Freq := Finset Coord
abbrev Path (k : ℕ) := Fin k

instance : Countable Γ := FreeGroup.toWord_injective.countable
instance : Infinite Γ := Infinite.of_injective FreeGroup.of FreeGroup.of_injective

def idx : ℕ ≃ Γ :=
  let _d := Classical.choice (nonempty_denumerable Γ)
  let e := (Denumerable.eqv Γ).symm
  e.trans (Equiv.swap (e 0) 1)

@[simp] theorem idx_zero : idx 0 = 1 := by simp [idx]

def left (g : Γ) : ℕ ≃ ℕ := idx.trans ((Equiv.mulLeft g).trans idx.symm)
@[simp] theorem idx_left (g : Γ) (n : ℕ) : idx (left g n) = g * idx n := by simp [left]

def relabel (e : Row → ℕ ≃ ℕ) (x : X) : X := fun r n => x r (e r n)

theorem relabel_law (e : Row → ℕ ≃ ℕ) : MeasurePreserving (relabel e) fair fair := by
  apply affine_law (Measurable.of_eval fun i => Measurable.of_eval fun n =>
    (measurable_pi_apply _).comp (measurable_pi_apply _))
  intro b
  refine ⟨relabel (fun r => (e r).symm) b,?_⟩
  intro x
  funext i n
  simp [relabel]
  exact congrArg (b i) ((e i).symm_apply_apply n)

def letter (s : ℕ) : Γ := FreeGroup.of (Sum.inl s)
def child (k : ℕ) (s : Path k) := relabel (fun _ => left (letter s))
theorem child_law (k : ℕ) (s : Path k) : MeasurePreserving (child k s) fair fair :=
  relabel_law _

def perm (s : ℕ) : Coord ≃ Coord := Equiv.prodCongr (Equiv.refl _) (left (letter s))
def push (s : ℕ) (d : Freq) := d.map (perm s).toEmbedding
def level (c : Coord) := (idx c.2).toWord.length
def growing (s : ℕ) (c : Coord) :=
  (idx c.2).toWord.head? ≠ some (Sum.inl s,false)

theorem longer {s : ℕ} {c : Coord} (h : growing s c) :
    level (perm s c) = level c + 1 ∧
    (idx (perm s c).2).toWord.head? = some (Sum.inl s,true) := by
  have he : (letter s * idx c.2).toWord = (Sum.inl s,true) :: (idx c.2).toWord := by
    exact (FreeGroup.toWord_mk_mul_eq (Sum.inl s) true (idx c.2)).trans (ite_eq_right h)
  simp [level,perm,he]

theorem shorter {s : ℕ} {c : Coord} (h : ¬ growing s c) :
    level (perm s c) ≤ level c := by
  have he : (letter s * idx c.2).toWord = (idx c.2).toWord.tail :=
    (FreeGroup.toWord_mk_mul_eq (Sum.inl s) true (idx c.2)).trans (ite_eq_left (not_not.mp h))
  simp [level,perm,he]

def topWord (d : Freq) : Coord :=
  if h : d.Nonempty then (d.exists_max_image level h).choose else (none,0)

theorem top_spec {d : Freq} (h : d.Nonempty) :
    topWord d ∈ d ∧ ∀ c ∈ d, level c ≤ level (topWord d) := by
  rw [topWord,dite_eq_left h]
  exact (d.exists_max_image level h).choose_spec

theorem leading {d : Freq} (hd : d.Nonempty) {s : ℕ} (h : growing s (topWord d)) :
    (idx (topWord (push s d)).2).toWord.head? = some (Sum.inl s,true) := by
  have ht := top_spec hd
  have hm : perm s (topWord d) ∈ push s d := Finset.mem_map_of_mem _ ht.1
  obtain ⟨hc,hl⟩ := top_spec (show (push s d).Nonempty from ⟨_,hm⟩)
  have he := hl _ hm
  obtain ⟨c,hc,hc'⟩ := Finset.mem_map.mp hc
  change perm s c = _ at hc'
  rw [← hc'] at he ⊢
  by_cases hg : growing s c
  · exact (longer hg).2
  · exact False.elim (by have := (shorter hg).trans (ht.2 c hc); rw [(longer h).1] at he; omega)

theorem push_inj (s : ℕ) : Function.Injective (push s) :=
  Finset.map_injective _

end TruthMines.Results.Martin
