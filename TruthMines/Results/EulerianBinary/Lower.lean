module

public import TruthMines.Results.EulerianBinary.Timing

/-!
# Lower bound for every word

Read a word from right to left starting with a singleton output.
A shrink is harmless because the arrival times are increasing. We
stop tracking positions once the bound is paid in full.
-/

@[expose] public section

open TruthMines.Core.Automata

namespace TruthMines.Results.EulerianBinary

variable {n : ℕ} {d k l : ℤ} {z : ZMod n} {w : List Bool}

private def Account (z : ZMod n) (w : List Bool) : Prop :=
  (∃ i d, d ≤ 1 ∧ Fiber z w i d) ∨
  (∃ d k : ℤ, 2 ≤ d ∧ d < n ∧ onPath n d k ∧ Fiber z w (pos d k) d ∧
    arrival n d + 2*travelTime d k ≤ 2*(w.length:ℤ)) ∨
  (n:ℤ)^2-5 ≤ 2*(w.length:ℤ)

private lemma restart (h : Order n) (hd : d ≤ n) (H : Fiber z w (pos d 0) d)
    (ht : arrival n d ≤ 2*(w.length:ℤ)) : Account z w := by
  by_cases hs : d ≤ 1
  · exact .inl ⟨_,_,hs,H⟩
  rcases hd.eq_or_lt with he|hl
  · rw [he,arrival_full h] at ht
    exact .inr (.inr ht)
  have he : travelTime d 0 = 0 := by unfold travelTime; split <;> decide
  exact .inr (.inl ⟨d,0,by omega,hl,zero_path (by omega) hl,H,by omega⟩)

private lemma empty_step (hd : d < 1) (H : Fiber z w l d) (b : Bool) :
    Fiber z (b::w) l d := by
  intro x
  rw [Automaton.eval_cons,H]
  have he (y : ZMod n) : ¬ arc n l d y := by rintro ⟨_,_,_,_⟩; omega
  exact iff_of_false (he _) (he _)

private lemma step (h : Order n) (H : Account z w) (b : Bool) : Account z (b::w) := by
  have hn := h.size
  rcases H with ⟨l,d,hd,H⟩|⟨d,k,hd,hd',hp,H,ht⟩|ht
  · rcases hd.eq_or_lt with rfl|hl
    · rcases one_step h H b with hs|⟨i,hi,hu⟩
      · exact .inl hs
      refine .inr (.inl ⟨2,i,le_rfl,by omega,?_,hu,?_⟩)
      · unfold onPath lo
        norm_num
        omega
      have hh : travelTime 2 i = 0 := by rcases hi with rfl|rfl <;> decide
      rw [arrival,ite_eq_left rfl,hh,List.length_cons]
      omega
    exact .inl ⟨_,_,hd,empty_step hl H b⟩
  · by_cases he : atEnd n d k
    · have hh := time_end h hd hd' he
      rcases (ends h hd hd' hp he H).2 b with hg|hs
      · refine restart h (by omega) hg ?_
        rw [arrival_step n hd,List.length_cons]
        omega
      by_cases hl : d-1 ≤ 1
      · exact .inl ⟨_,_,hl,hs⟩
      have ha := arrival_step n (show 2 ≤ d-1 by omega)
      rw [sub_add_cancel] at ha
      have := price_pos h (by omega : 2 ≤ d-1) (by omega)
      have := time_nonneg d k
      refine restart h (by omega) hs ?_
      rw [List.length_cons]
      omega
    obtain ⟨hp',H'⟩ := travel h hd hd' hp he H b
    refine .inr (.inl ⟨d,_,hd,hd',hp',H',?_⟩)
    have := time_step d k b
    rw [List.length_cons]
    omega
  right
  right
  rw [List.length_cons]
  omega

theorem lower (h : Order n) (hw : (machine n).IsResetWord w) :
    (n:ℤ)^2-5 ≤ 2*(w.length:ℤ) := by
  obtain ⟨z,hz⟩ := hw
  have ha (v : List Bool) : Account z v := by
    induction v with
    | nil =>
      obtain ⟨l,hl⟩ := start z
      exact .inl ⟨l,1,le_rfl,hl⟩
    | cons b v ih => exact step h ih b
  rcases ha w with ⟨_,_,hd,H⟩|⟨_,_,_,hd,_,H,_⟩|ht
  · have := h.size
    exact (not_full (hd.trans_lt (by omega)) (fun x => (H x).mp (hz x))).elim
  · exact (not_full hd (fun x => (H x).mp (hz x))).elim
  exact ht

end TruthMines.Results.EulerianBinary
