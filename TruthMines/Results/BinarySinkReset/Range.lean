module

public import TruthMines.Results.BinarySinkReset.Walk

@[expose] public section

/-!
# A narrow displacement range leaves a survivor

Measure a corridor point from the left when the sign is positive and
from the right otherwise. B leaves this coordinate unchanged, while A
changes it by the signed displacement increment. If the range is at
most m, a suitable starting point always stays in the corridor.
-/

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.BinarySinkReset

variable {m : ℕ}

private def coord (v : List Bool) (i : Fin (m+1)) : ℤ :=
  if orient v then (m:ℤ) - i.val else i.val

private lemma retains {v : List Bool} (i j : Fin (m+1)) (b : Bool)
    (hi : track i ∈ live m v) (he : (engine m).step (track i) b = track j) :
    track j ∈ live m (v++[b]) := by
  rw [live_step]
  exact mem_erase.mpr ⟨by simp [track],mem_image.mpr ⟨track i,hi,he⟩⟩

private lemma survives (m : ℕ) (x : ℤ) (w : List Bool)
    (hx : ∀ v, v <+: w → 0 ≤ x + disp v ∧ x + disp v ≤ m) :
    ∃ i : Fin (m+1), track i ∈ live m w ∧ coord w i = x + disp w := by
  induction w using List.reverseRecOn with
  | nil =>
    have h := hx [] List.nil_prefix
    simp only [disp_nil,add_zero] at h
    refine ⟨⟨x.toNat,by omega⟩,by simp [live,track],?_⟩
    simp [coord,h.1]
  | append_singleton w b ih =>
    obtain ⟨i,hi,he⟩ := ih (fun v hv => hx v (hv.trans (List.prefix_append ..)))
    have hh := hx _ (List.prefix_refl _)
    cases b
    · have hlt : i.val < m := by
        rw [disp_step] at hh
        unfold coord at he
        cases e : orient w <;> simp [e] at hh he <;> omega
      refine ⟨⟨i.val+1,by omega⟩,retains i _ false hi (track_shift i hlt),?_⟩
      unfold coord at he ⊢
      rw [orient_step,disp_step]
      cases e : orient w <;> simp [e] at he ⊢ <;> omega
    refine ⟨i.rev,retains i _ true hi (track_turn i),?_⟩
    unfold coord at he ⊢
    rw [orient_step,disp_step,Fin.val_rev]
    cases e : orient w <;> simp [e] at he ⊢ <;> omega

theorem corridor_bound {w : List Bool} (h : live m w = ∅) :
    5*m + 16 ≤ w.length := by
  by_contra! hlen
  obtain ⟨j,_,hj⟩ := exists_min_image (univ : Finset (Fin (w.length+1)))
    (fun j => disp (w.take j.val)) univ_nonempty
  have hh (v : List Bool) (hv : v <+: w) :
      0 ≤ -disp (w.take j.val) + disp v ∧ -disp (w.take j.val) + disp v ≤ m := by
    have hm := hj ⟨v.length,Nat.lt_succ_of_le hv.length_le⟩ (mem_univ _)
    change disp (w.take j.val) ≤ disp (w.take v.length) at hm
    rw [← List.prefix_iff_eq_take.mp hv] at hm
    have hp := pay_range h (List.take_prefix j.val w) hv
    omega
  obtain ⟨i,hi,_⟩ := survives m _ w hh
  simp [h] at hi

end TruthMines.Results.BinarySinkReset
