module

public import TruthMines.Results.SubcubicSynchronization.Separation
public import TruthMines.Results.SubcubicSynchronization.Tests
public import TruthMines.Results.TransitiveReset.Letters

/-!
# From approximate mass preservation to exact cardinality

An input of length at most n changing the cardinality of a preimage
is guaranteed by linear span. Compare the original test with this
new preimage, using the remaining time on inverse permutation words.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Results.TransitiveReset

namespace TruthMines.Results.SubcubicSynchronization

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {A : Automaton Q α}
    {F : Finset Q} {q r C : ℕ} {p : Q → ℝ} {z : ℝ}

omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
lemma strong (h : Transitive A) : A.IsStronglyConnected := by
  intro x y
  obtain ⟨w,hw⟩ := h x y
  exact ⟨w.map Subtype.val,by rwa [forward_eval]⟩

omit [Nonempty Q] in
lemma pullback (A : Automaton Q α) (F : Finset Q) (v : List (Letter A)) (u : List α) :
    A.preimage F (v.reverse.map Subtype.val ++ u) =
      (backward A).image (A.preimage F u) v := by
  ext x
  rw [Automaton.mem_preimage,Automaton.eval_append,Automaton.mem_image]
  constructor
  · intro hx
    refine ⟨_,A.mem_preimage.mpr hx,forward_perm A v.reverse ?_⟩
    exact (by simpa only [forward_eval] using undo A v (A.eval x (v.reverse.map Subtype.val)))
  rintro ⟨y,hy,rfl⟩
  rw [undo]
  exact A.mem_preimage.mp hy

def Stable (A : Automaton Q α) (F : Finset Q) (p : Q → ℝ) (z : ℝ) (r q : ℕ) :=
  ∀ v, v.length ≤ Fintype.card Q + Fintype.card Q^2/q →
    (scale r:ℝ)*z-1 ≤ scale r * (∑ x ∈ A.preimage F v, p x) ∧
    (scale r:ℝ) * (∑ x ∈ A.preimage F v, p x) ≤ scale r*z+1

omit [Nonempty Q] in
lemma Stable.bound (H : Stable A F p z r q) (h : Transitive A)
    (hp : ∀ x, 0 ≤ p x) (hF : F.Nonempty) (x : Q) : p x ≤ z+1 := by
  obtain ⟨y,hy⟩ := hF
  obtain ⟨v,hv,he⟩ := A.exists_word_le_pred_card (strong h) x y
  have hx : x ∈ A.preimage F v := A.mem_preimage.mpr (he.symm ▸ hy)
  have hl := single_le_sum (f := p) (fun i _ => hp i) hx
  have hs : (1:ℝ) ≤ scale r := by exact_mod_cast scale_pos r
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale r from by linarith)
  have hh := (H v (hv.trans ((Nat.sub_le ..).trans (Nat.le_add_right ..)))).2
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (scale r)),hs,hh]

lemma Stable.exact_card (H : Stable A F p z r q)
    (h : Transitive A) (hq : 0 < q) (hC : 0 < C)
    (hn : cut r (scale r*C) q ≤ Fintype.card Q) (hp : ∀ x, 0 ≤ p x)
    (hb : ∀ x, p x ≤ C) (hz : 1/2 < z) (hF : #F < r)
    (u : List α) (hu : u.length ≤ Fintype.card Q) :
    #(A.preimage F u) = #F := by
  have hr : 0 < r := by omega
  have hh (t : List α) (ht : t.length ≤ Fintype.card Q)
      (v : List (Letter A)) (hv : q*v.length ≤ Fintype.card Q^2) :
      (scale r:ℝ)*z-1 ≤ scale r * (∑ x ∈ (backward A).image (A.preimage F t) v, p x) ∧
      (scale r:ℝ) * (∑ x ∈ (backward A).image (A.preimage F t) v, p x) ≤ scale r*z+1 := by
    have hl := (Nat.le_div_iff_mul_le hq).mpr (by rwa [mul_comm] : v.length*q ≤ Fintype.card Q^2)
    rw [← pullback]
    exact H _ (by rw [List.length_append,List.length_map,List.length_reverse]; omega)
  have ht := hh [] (Nat.zero_le _)
  rw [show A.preimage F [] = F from by ext; simp] at ht
  rcases lt_trichotomy #(A.preimage F u) #F with he|he|he
  · exact (separation (backward_perm A) h.backwards hq hr hC hn hp hb hz
      (he.trans hF) he (fun v hv => (hh u hu v hv).1) (fun v hv => (ht v hv).2)).elim
  · exact he
  exact (separation (backward_perm A) h.backwards hq hr hC hn hp hb hz
    hF he (fun v hv => (ht v hv).1) (fun v hv => (hh u hu v hv).2)).elim

lemma Stable.impossible (H : Stable A F p z r q)
    (h : Transitive A) (hs : A.IsSynchronizing) (hq : 0 < q) (hC : 0 < C)
    (hn : cut r (scale r*C) q ≤ Fintype.card Q) (hp : ∀ x, 0 ≤ p x)
    (hb : z+1 ≤ C) (hz : 1/2 < z) (hF : #F < r) (hr : r ≤ Fintype.card Q) : False := by
  have hne : F.Nonempty := by
    by_contra he
    have hh := (H [] (Nat.zero_le _)).1
    have hl : (4:ℝ) ≤ scale r := by
      have hh : 4 ≤ scale r := by
        unfold scale errorSize
        exact (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*r+1)).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      exact_mod_cast hh
    rw [show A.preimage F [] = ∅ by ext; simp [not_nonempty_iff_eq_empty.mp he],
      sum_empty,mul_zero] at hh
    linarith only [hh,hl,mul_lt_mul_of_pos_left hz (by linarith : (0:ℝ) < scale r)]
  have he : ∃ y, y ∉ F := by
    by_contra! h
    have he := eq_univ_of_forall h
    rw [he,card_univ] at hF
    omega
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy⟩ := he
  obtain ⟨u,hu,hu'⟩ := short_preimage (strong h) hs F hx hy
  exact hu' (H.exact_card h hq hC hn hp
    (fun t => (H.bound h hp ⟨x,hx⟩ t).trans hb) hz hF u hu)

end TruthMines.Results.SubcubicSynchronization
