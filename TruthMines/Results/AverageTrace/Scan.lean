module

public import TruthMines.Results.AverageTrace.Crossing

/-!
# First acceptable location and stability under arbitrary continuation
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real

namespace Marker

variable {p : Parameter} (b : Marker p) {k : ℕ}

open scoped Classical

def first (k : ℕ) (x y : Bits) : ℕ :=
  if h : ∃ i, b.passes k x (y.drop i) then Nat.find h else 0

def fits (k : ℕ) (y : Bits) := ∀ j < k, b.position j + b.w ≤ y.length

def locked (k : ℕ) (x y : Bits) :=
  (∃ i ≤ y.length, b.fits k (y.drop i) ∧ b.passes k x (y.drop i)) ∧
  ∀ i, i+2*(k*b.C) < y.length → ¬ b.passes k x (y.drop i)

lemma first_pass {x y : Bits} {i : ℕ} (h : b.passes k x (y.drop i)) :
    b.first k x y ≤ i ∧ b.passes k x (y.drop (b.first k x y)) := by
  have he : ∃ j, b.passes k x (y.drop j) := ⟨i,h⟩
  rw [first,dite_eq_left he]
  exact ⟨Nat.find_min' he h, Nat.find_spec he⟩

lemma stable {x y : Bits} (h : b.locked k x y) (z : Bits) :
    b.first k x (y ++ z) = b.first k x y ∧
    b.first k x y ≤ y.length ∧ y.length ≤ b.first k x y + 2*(k*b.C) := by
  obtain ⟨⟨i,hi,hf,hp⟩,hn⟩ := h
  have he (j : ℕ) (hj : j ≤ i) :
      b.passes k x ((y ++ z).drop j) ↔ b.passes k x (y.drop j) := by
    have hh : b.fits k (y.drop j) := by
      intro r hr
      have := hf r hr
      simp only [List.length_drop] at this ⊢
      omega
    unfold passes
    rw [List.drop_append_of_le_length (hj.trans hi), b.extend_read hh]
  obtain ⟨hs,ht⟩ := b.first_pass hp
  obtain ⟨hs',ht'⟩ := b.first_pass ((he _ hs).mpr ht)
  exact ⟨le_antisymm hs' (b.first_pass ((he _ (hs'.trans hs)).mp ht')).1,hs.trans hi,
    le_of_not_gt (fun hl => hn _ hl ht)⟩

def offset (k : ℕ) (x y : Bits) := min (b.first k x y) y.length + 2*(k*b.C) - y.length

lemma offset_le (k : ℕ) (x y : Bits) : b.offset k x y ≤ 2*(k*b.C) := by
  unfold offset
  omega

/-- After a successful lock the observation is an advance of the suffix read.
The advance depends only on the prefix read. -/
lemma observe {x y : Bits} (h : b.locked k x y) (z : Bits) (i : ℕ) :
    (y ++ z).drop (b.first k x (y ++ z) + 2*(k*b.C) + i) =
      z.drop (i + b.offset k x y) := by
  obtain ⟨he,h₁,h₂⟩ := b.stable h z
  rw [he,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append]
  congr 1
  unfold offset
  omega

lemma locked_of_match {x y z : Bits} (hz : z.length ≤ k*b.C)
    (hf : b.fits k z) (hp : b.passes k x z)
    (hn : ∀ i ≤ y.length, ¬ b.passes k x (y.drop i)) :
    b.locked k x (y ++ z) := by
  constructor
  · exact ⟨y.length,by simp,by simpa,by simpa⟩
  intro i hi
  rw [List.length_append] at hi
  have h : i + k*b.C ≤ y.length := by omega
  have hs : b.fits k (y.drop i) := by
    intro j hj
    rw [List.length_drop]
    exact (b.end_le hj).trans (by omega)
  unfold passes
  rw [List.drop_append_of_le_length (show i ≤ y.length by omega), b.extend_read hs]
  exact hn i (by omega)

end Marker

end

end TruthMines.Results.AverageTrace
