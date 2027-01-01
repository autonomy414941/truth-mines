module

public import TruthMines.Results.AverageTrace.Reconstruction
public import Mathlib.Data.List.Rotate

/-!
# Distinct rotations and the complexity of short contexts
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t δ ε E H B L K M A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}

/-- Retain just the distinct linear representatives of a circular word. -/
def orbit (x : Bits) : Finset Bits := (range x.length).image x.rotate

lemma mem_orbit_iff (hx : 0 < x.length) : u ∈ orbit x ↔ List.IsRotated x u := by
  constructor
  · intro hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact ⟨i,rfl⟩
  rintro ⟨i,rfl⟩
  exact mem_image.mpr ⟨i % x.length,mem_range.mpr (Nat.mod_lt i hx),List.rotate_mod x i⟩

lemma orbit_card (x : Bits) : (orbit x).card ≤ x.length := card_image_le.trans_eq (card_range _)

lemma split_shift (h : splitAt x y d) (hx : d < x.length) (hy : d < y.length)
    (hj : j ≤ d) : splitAt (x.rotate (d-j)) (y.rotate (d-j)) j := by
  have ht (w : Bits) (hw : d < w.length) (l : ℕ) (hl : l ≤ j+1) :
      (w.rotate (d-j)).take l = (w.take (d-j+l)).drop (d-j) := by
    rw [List.rotate_eq_drop_append_take (by omega),List.take_append_of_le_length
      (by rw [List.length_drop]; omega),List.take_drop]
  rw [splitAt,ht x hx _ (by omega),ht y hy _ (by omega),ht x hx _ le_rfl,ht y hy _ le_rfl,
    Nat.sub_add_cancel hj,show d-j+(j+1) = d+1 by omega,h.1]
  refine ⟨rfl,fun he => h.2 ?_⟩
  have hh := h.common (Nat.sub_le d j)
  rw [← List.take_append_drop (d-j) (x.take (d+1)),
    ← List.take_append_drop (d-j) (y.take (d+1)),he,List.take_take,List.take_take,
    Nat.min_eq_left (by omega),hh]

def contexts (T : Finset Bits) (k : ℕ) := T.image (List.take k)

variable {T : Finset Bits}

lemma more_contexts (hx : x ∈ T) (hy : y ∈ T) (h : splitAt x y j) :
    (contexts T j).card < (contexts T (j+1)).card := by
  have he : (contexts T (j+1)).image (List.take j) = contexts T j := by
    simp [contexts,image_image,Function.comp_def,List.take_take]
  have hi : ¬ Set.InjOn (List.take j) (↑(contexts T (j+1)) : Set Bits) := by
    intro hn
    apply h.2
    exact hn (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (by simpa [List.take_take] using h.1)
  rw [← he]
  exact lt_of_le_of_ne card_image_le (mt card_image_iff.mp hi)

/-- Either length-m contexts identify each word uniquely or there
are at least m distinct contexts. Shift a first discrepancy until
it enters the context at any desired position below m. -/
lemma context_dichotomy (hT : ∀ u ∈ T, (u : Bits).length = n)
    (hs : ∀ u ∈ T, ∀ i, (u : Bits).rotate i ∈ T) (m : ℕ) :
    Set.InjOn (List.take m) (↑T : Set Bits) ∨ m ≤ (contexts T m).card := by
  classical
  by_cases hh : Set.InjOn (List.take m) (↑T : Set Bits)
  · exact .inl hh
  right
  unfold Set.InjOn at hh
  push Not at hh
  obtain ⟨u,hu,v,hv,he,hne⟩ := hh
  obtain ⟨d,hd,h⟩ := split_exists (hT u hu) (hT v hv) hne
  have hmd : m ≤ d := by
    by_contra! hlt
    have hg := congrArg (List.take (d+1)) he
    rw [List.take_take,List.take_take,Nat.min_eq_left hlt] at hg
    exact h.2 hg
  have hi (j : ℕ) (hj : j ≤ m) : j ≤ (contexts T j).card := by
    induction j with
    | zero => omega
    | succ j ih =>
      have hh := split_shift (j := j) h (by rw [hT u hu]; exact hd)
        (by rw [hT v hv]; exact hd) (by omega)
      exact (ih (by omega)).trans_lt (more_contexts (hs u hu _) (hs v hv _) hh)
  exact hi m le_rfl

end

end TruthMines.Results.CircularTrace
