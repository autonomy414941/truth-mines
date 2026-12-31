module

public import TruthMines.Results.AverageTrace.Local

/-!
# Tests shared by every continuation of two candidate blocks
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

namespace Scale

variable {p : Parameter} (s : Scale p) {u a d : Bits}

/-- One test works simultaneously for every two continuations. -/
def separates (u a d : Bits) (f : Test) :=
  bounded f ∧ ∀ x y : Bits, gap s.m / 2 <
    |(trace p (u ++ (a ++ x))).E f - (trace p (u ++ (d ++ y))).E f|

lemma robust {A B C D : ℝ} (h : gap s.m < |A-B|) (h₁ : |C-A| ≤ 4*s.eta)
    (h₂ : |D-B| ≤ 4*s.eta) : gap s.m / 2 < |C-D| := by
  unfold eta at h₁ h₂
  rw [abs_le] at h₁ h₂
  have := gap_pos s.m
  rcases lt_abs.mp h with h | h
  · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

lemma compare_scan (hu : s.b.miss s.k u ≤ s.eta) (ha : s.B ≤ a.length)
    {f : Test} (hf : bounded f) {i : ℕ} (hi : i ≤ s.m*s.L+s.m*(2*(s.k*s.b.C))) (x : Bits) :
    |(trace p (u ++ (a ++ x))).E (s.b.scanTest s.k u i (cut s.W f)) -
      advance (s.b.shiftLaw s.k u) (probe p a (cut s.W f)) i| ≤ 4*s.eta := by
  have h₁ := s.b.align s.k u (a ++ x) i (cut_bounded hf s.W)
  have h₂ := s.shifted_localize ha u hi hf x
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

lemma late (h : ¬ s.exceptional) (hu : ∀ z ≤ s.D, s.b.miss s.k (u ++ a.take z) ≤ s.eta)
    (ha : a.length = s.D+s.B) (hd : d.length = s.D+s.B) (hs : splitAt a d s.D) :
    ∃ f, s.separates u a d f := by
  obtain ⟨z,hz,f,hf,hg⟩ := s.separated h ha hd hs
  have hr : 0 < 2*(s.k*s.b.C) := Nat.mul_pos (by decide) (Nat.mul_pos s.hk s.b.C_pos)
  have hl : s.m*s.L ≤ s.B := by have := s.room; have := s.buffer; omega
  have h₁ : s.B ≤ (a.drop z).length := by rw [List.length_drop]; omega
  have h₂ : s.B ≤ (d.drop z).length := by rw [List.length_drop]; omega
  have he : a.take z = d.take z := by
    simpa only [List.take_take,Nat.min_eq_left hz] using congrArg (List.take z) hs.1
  let v := u ++ a.take z
  obtain ⟨i,_,hi,ht⟩ := remove_shift p (s.b.shiftLaw s.k v) hr s.smooth
    (s.b.shift_spread _ _) (cut_bounded hf _) (hl.trans h₁) (hl.trans h₂) le_rfl hg
  refine ⟨s.b.scanTest s.k v i (cut s.W f),fun _ => hf _,fun x y => ?_⟩
  have hh := s.robust ht (s.compare_scan (hu z hz) h₁ hf hi x)
    (s.compare_scan (hu z hz) h₂ hf hi y)
  have hx : v ++ (a.drop z ++ x) = u ++ (a ++ x) := by
    simp [v,← List.append_assoc, show (u ++ a.take z) ++ a.drop z = u ++ a by simp]
  have hy : v ++ (d.drop z ++ y) = u ++ (d ++ y) := by
    simp [v,he,← List.append_assoc,show (u ++ d.take z) ++ d.drop z = u ++ d by simp]
  rw [← hx,← hy]
  exact hh

open scoped Classical

def witness (u a d : Bits) : Test :=
  if h : ∃ f, s.separates u a d f then h.choose else fun _ => 0

lemma witness_ok (h : ∃ f, s.separates u a d f) :
    s.separates u a d (s.witness u a d) := by
  rw [witness,dite_eq_left h]
  exact h.choose_spec

lemma witness_bound (u a d : Bits) : bounded (s.witness u a d) := by
  by_cases h : ∃ f, s.separates u a d f
  · exact (s.witness_ok h).1
  simp [bounded,witness,h]

end Scale

end

end TruthMines.Results.AverageTrace
